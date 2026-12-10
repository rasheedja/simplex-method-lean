{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- | Differential test of the Haskell solver against the *Lean spec's* notion of
-- soundness (docs/process/spec-review, round 1).
--
-- The repository's own property test (test/.../PropertySpec.hs) only generates
-- bounded domains with lo <= hi, nonzero coefficients, non-empty left-hand
-- sides and the dense ids 1..3. This driver deliberately generates what that
-- test leaves out: zero coefficients, empty left-hand sides, unbounded and
-- half-bounded domains, empty domains (lo > hi), domain entries for variables
-- the problem never mentions, sparse ids and the id 0.
--
-- The oracle is independent of the solver: exact Fourier-Motzkin elimination
-- over the rationals, applied to the feasible set exactly as `Feasible` in
-- Linear/Simplex/Spec.lean defines it (constraints, plus the domains of the
-- *mentioned* variables only).
--
-- Build: see docs/process/spec-review/scratch/haskell/README.md
module Main (main) where

import Prelude hiding (EQ)

import Control.Exception (SomeException, evaluate, try)
import Control.Monad (forM_, replicateM, unless, when)
import Control.Monad.Logger (runNoLoggingT)
import Data.Bits (shiftR, xor)
import Data.IORef (modifyIORef', newIORef, readIORef)
import qualified Data.Map as M
import qualified Data.Set as Set
import Data.Word (Word64)
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.Timeout (timeout)

import Linear.Simplex.Solver.TwoPhase (twoPhaseSimplex)
import Linear.Simplex.Types
  ( ObjectiveFunction (Max, Min)
  , ObjectiveResult (ObjectiveResult)
  , OptimisationOutcome (Optimal, Unbounded)
  , PolyConstraint (EQ, GEQ, LEQ)
  , SimplexResult (SimplexResult)
  , Var
  , VarDomain (Bounded)
  , VarDomainMap (VarDomainMap)
  )

-- Tiny deterministic generator (splitmix64), so the run needs no extra packages.

newtype Gen a = Gen {runGen :: Word64 -> (a, Word64)}

instance Functor Gen where
  fmap f (Gen g) = Gen $ \s -> let (a, s') = g s in (f a, s')

instance Applicative Gen where
  pure a = Gen (\s -> (a, s))
  Gen f <*> Gen g = Gen $ \s -> let (h, s1) = f s; (a, s2) = g s1 in (h a, s2)

instance Monad Gen where
  Gen g >>= k = Gen $ \s -> let (a, s1) = g s in runGen (k a) s1

nextWord :: Gen Word64
nextWord = Gen $ \s ->
  let s' = s + 0x9e3779b97f4a7c15
      z1 = (s' `xor` (s' `shiftR` 30)) * 0xbf58476d1ce4e5b9
      z2 = (z1 `xor` (z1 `shiftR` 27)) * 0x94d049bb133111eb
  in  (z2 `xor` (z2 `shiftR` 31), s')

range :: Int -> Int -> Gen Int
range lo hi = (\w -> lo + fromIntegral (w `mod` fromIntegral (hi - lo + 1))) <$> nextWord

pick :: [a] -> Gen a
pick xs = (xs !!) <$> range 0 (length xs - 1)

freq :: [(Int, Gen a)] -> Gen a
freq xs = range 1 (sum (map fst xs)) >>= go xs
  where
    go ((w, g) : rest) n
      | n <= w || null rest = g
      | otherwise = go rest (n - w)
    go [] _ = error "freq: empty"

chance :: Int -> Gen Bool
chance percent = (<= percent) <$> range 1 100

subsetOf :: Int -> [a] -> Gen [a]
subsetOf percent xs = map fst . filter snd . zip xs <$> mapM (const (chance percent)) xs

-- Problems -------------------------------------------------------------------

data Problem = Problem
  { pDomains :: M.Map Var VarDomain
  , pObjs :: [ObjectiveFunction]
  , pCons :: [PolyConstraint]
  }
  deriving (Show)

genRational :: Gen Rational
genRational = freq [(6, fromIntegral <$> range (-4) 4), (1, (/ 2) . fromIntegral <$> range (-5) 5)]

genCoeff :: Gen Rational
genCoeff = freq [(2, pure 0), (8, genRational)]

genDomain :: Gen VarDomain
genDomain =
  freq
    [ (4, pure (Bounded Nothing Nothing))
    , (8, pure (Bounded (Just 0) Nothing))
    , (5, (\l -> Bounded (Just l) Nothing) <$> genRational)
    , (4, (\u -> Bounded Nothing (Just u)) <$> genRational)
    , (5, (\l w -> Bounded (Just l) (Just (l + abs w))) <$> genRational <*> genRational)
    , (2, (\l -> Bounded (Just l) (Just l)) <$> genRational)
    , (1, (\l u -> Bounded (Just l) (Just u)) <$> genRational <*> genRational) -- may be empty
    ]

-- | A left-hand side over some of the given variables. One in five is a
-- "zero row": keys present, every coefficient 0. Those are the rows the solver
-- drops as constant, which is where the fresh-id collision bug lived.
genLhs :: [Var] -> Gen (M.Map Var Rational)
genLhs vars = do
  chosen <- subsetOf 60 vars
  zeroRow <- chance 20
  M.fromList <$> mapM (\v -> (,) v <$> (if zeroRow then pure 0 else genCoeff)) chosen

-- | Three constraints in four are built to hold at the witness point, so that
-- most generated problems are feasible; the rest have an arbitrary right-hand
-- side.
genConstraint :: M.Map Var Rational -> [Var] -> Gen PolyConstraint
genConstraint witness vars = do
  l <- genLhs vars
  r <- genRational
  consistent <- chance 75
  let at = evalAt witness l
  if consistent
    then pick [LEQ l (at + abs r), GEQ l (at - abs r), EQ l at, LEQ l at, GEQ l at]
    else pick [LEQ l r, GEQ l r, EQ l r]

-- | A value inside the domain when the domain is not empty.
genWitness :: Maybe VarDomain -> Gen Rational
genWitness dom = do
  r <- genRational
  pure $ case dom of
    Just (Bounded (Just l) (Just u)) -> max l (min u r)
    Just (Bounded (Just l) Nothing) -> max l r
    Just (Bounded Nothing (Just u)) -> min u r
    _ -> r

genObjective :: [Var] -> Gen ObjectiveFunction
genObjective vars = do
  l <- genLhs vars
  pick [Max l, Min l]

-- | A constraint with keys but only zero coefficients, usually a tautology.
-- The solver decides these up front and drops them.
genZeroConstraint :: [Var] -> Gen PolyConstraint
genZeroConstraint ghosts = do
  chosen <- subsetOf 70 ghosts
  let l = M.fromList [(g, 0) | g <- chosen]
  r <- genRational
  tautology <- chance 85
  if tautology
    then pick [LEQ l (abs r), GEQ l (negate (abs r)), EQ l 0]
    else pick [LEQ l r, GEQ l r, EQ l r]

-- | Ids come from a small pool, so that the ids the solver invents (fresh
-- variables for shifts and splits, slack, artificial and objective variables,
-- all allocated just above the largest id it has seen) often land on an id the
-- problem uses elsewhere. "Ghost" variables occur only with coefficient 0.
genProblem :: Profile -> Gen Problem
genProblem profile = do
  pool <- pick (pools profile)
  vars <- take (maxVars profile) <$> subsetOf 60 pool
  ghosts <- take 2 <$> subsetOf 30 pool
  domVars <- subsetOf 70 pool
  doms <- mapM (\v -> (,) v <$> genDomain) domVars
  let domMap = M.fromList doms
  witness <- M.fromList <$> mapM (\v -> (,) v <$> genWitness (M.lookup v domMap)) pool
  nC <- range 0 (maxCons profile)
  cons <- replicateM nC (genConstraint witness vars)
  nZ <- range 0 2
  zeroCons <- replicateM nZ (genZeroConstraint ghosts)
  zerosFirst <- chance 50
  nO <- range 0 3
  objs <- replicateM nO (genObjective vars)
  pure (Problem (M.fromList doms) objs (if zerosFirst then zeroCons ++ cons else cons ++ zeroCons))

-- | What to generate. @default@ is the main run. @large@ trades case count for
-- bigger systems. @negative@ uses ids below zero, which only make sense while
-- 'Var' is 'Int'; it does not compile once 'Var' is 'Natural'.
data Profile = Profile
  { pools :: [[Var]]
  , maxVars :: Int
  , maxCons :: Int
  }

profileNamed :: String -> Profile
profileNamed = \case
  "large" -> Profile [[1 .. 6], [0 .. 5], [1 .. 9], [2, 3, 5, 8, 13, 21]] 6 8
  "negative" -> Profile [[-3, -2, -1], [-2 .. 2], [-5, -1, 0, 4], [-8 .. -1]] 4 5
  _ -> Profile [[1, 2, 3], [0, 1, 2], [1 .. 4], [1 .. 5], [1 .. 6], [1 .. 8], [2, 5, 9], [0, 3, 4, 8], [1 .. 12]] 4 5

-- The spec's semantics -------------------------------------------------------

objMap :: ObjectiveFunction -> M.Map Var Rational
objMap = \case Max m -> m; Min m -> m

conLhs :: PolyConstraint -> M.Map Var Rational
conLhs = \case LEQ l _ -> l; GEQ l _ -> l; EQ l _ -> l

-- | `Mentions` of Spec.lean: keys of objectives and of left-hand sides.
mentioned :: Problem -> Set.Set Var
mentioned p = Set.unions (map (M.keysSet . objMap) (pObjs p) ++ map (M.keysSet . conLhs) (pCons p))

-- | `evalLinear` composed with `assignmentOf`: an absent variable is 0.
evalAt :: M.Map Var Rational -> M.Map Var Rational -> Rational
evalAt point coeffs = sum [c * M.findWithDefault 0 v point | (v, c) <- M.toList coeffs]

domainOf :: Problem -> Var -> VarDomain
domainOf p v = M.findWithDefault (Bounded Nothing Nothing) v (pDomains p)

-- | `Feasible` of Spec.lean at the point a result map stands for.
specFeasibleAt :: Problem -> M.Map Var Rational -> Bool
specFeasibleAt p point = all holds (pCons p) && all inDomain (Set.toList (mentioned p))
  where
    holds = \case
      LEQ l r -> evalAt point l <= r
      GEQ l r -> evalAt point l >= r
      EQ l r -> evalAt point l == r
    inDomain v =
      let Bounded lo hi = domainOf p v
          x = M.findWithDefault 0 v point
      in  maybe True (<= x) lo && maybe True (x <=) hi

-- Oracle: Fourier-Motzkin ----------------------------------------------------

-- | sum (a_i * x_i) <= b, with zero coefficients removed and scaled so that
-- the first coefficient has absolute value 1.
type Ineq = (M.Map Integer Rational, Rational)

mkIneq :: M.Map Integer Rational -> Rational -> Ineq
mkIneq m0 b =
  let m = M.filter (/= 0) m0
  in  case M.elems m of
        [] -> (m, if b >= 0 then 0 else -1)
        (a : _) -> let s = abs a in (M.map (/ s) m, b / s)

eliminate :: Integer -> [Ineq] -> [Ineq]
eliminate v ineqs = M.toList (M.fromListWith min (zeros ++ [combine p n | p <- pos, n <- neg]))
  where
    coef (m, _) = M.findWithDefault 0 v m
    pos = filter ((> 0) . coef) ineqs
    neg = filter ((< 0) . coef) ineqs
    zeros = filter ((== 0) . coef) ineqs
    combine p@(mp, bp) n@(mn, bn) =
      let cp = coef p
          cn = negate (coef n)
      in  mkIneq (M.unionWith (+) (M.map (/ cp) mp) (M.map (/ cn) mn)) (bp / cp + bn / cn)

key :: Var -> Integer
key = fromIntegral

keyed :: M.Map Var Rational -> M.Map Integer Rational
keyed = M.mapKeys key

-- | The feasible set of Spec.lean as inequalities over the mentioned variables.
system :: Problem -> [Ineq]
system p = concatMap fromConstraint (pCons p) ++ concatMap fromDomain (Set.toList (mentioned p))
  where
    fromConstraint = \case
      LEQ l r -> [mkIneq (keyed l) r]
      GEQ l r -> [mkIneq (M.map negate (keyed l)) (negate r)]
      EQ l r -> [mkIneq (keyed l) r, mkIneq (M.map negate (keyed l)) (negate r)]
    fromDomain v =
      let Bounded lo hi = domainOf p v
      in  maybe [] (\l -> [mkIneq (M.singleton (key v) (-1)) (negate l)]) lo
            ++ maybe [] (\u -> [mkIneq (M.singleton (key v) 1) u]) hi

data Truth = TInfeasible | TUnbounded | TOptimal Rational
  deriving (Eq, Show)

oracleFeasible :: Problem -> Bool
oracleFeasible p = all ok (foldr eliminate (system p) (map key (Set.toList (mentioned p))))
  where
    ok (m, b) = not (M.null m) || b >= 0

-- | Project the feasible set onto z = objective and read off the bounds on z.
oracle :: Problem -> ObjectiveFunction -> Truth
oracle p obj
  | not (oracleFeasible p) = TInfeasible
  | otherwise = case obj of
      Max _ -> if null uppers then TUnbounded else TOptimal (minimum uppers)
      Min _ -> if null lowers then TUnbounded else TOptimal (maximum lowers)
  where
    z = -1000 :: Integer -- not a problem variable in any profile
    c = keyed (objMap obj)
    withZ =
      system p
        ++ [ mkIneq (M.insert z (-1) c) 0
           , mkIneq (M.insert z 1 (M.map negate c)) 0
           ]
    projected = foldr eliminate withZ (map key (Set.toList (mentioned p)))
    uppers = [b | (m, b) <- projected, M.lookup z m == Just 1]
    lowers = [negate b | (m, b) <- projected, M.lookup z m == Just (-1)]

-- Comparison -----------------------------------------------------------------

-- | Every way the solver's answer departs from `Sound` of Spec.lean (plus the
-- proposed key condition, reported under its own tag).
check :: Problem -> SimplexResult -> [(String, String)]
check p (SimplexResult mFeasibleSystem results) = case mFeasibleSystem of
  Nothing ->
    [("infeasible-but-feasible", "solver says infeasible, oracle says feasible") | oracleFeasible p]
      ++ [("infeasible-with-results", show results) | not (null results)]
  Just _ ->
    [("feasible-but-infeasible", "solver says feasible, oracle says infeasible") | not (oracleFeasible p)]
      ++ [("objectives-mismatch", show results) | [o | ObjectiveResult o _ <- results] /= pObjs p]
      ++ concat (zipWith checkOne (pObjs p) results)
  where
    checkOne obj (ObjectiveResult _ outcome) = case (outcome, oracle p obj) of
      (Unbounded, TUnbounded) -> []
      (Unbounded, t) -> [("unbounded-wrong", show obj ++ ": solver says unbounded, oracle says " ++ show t)]
      (Optimal point, t) ->
        [ ("keys-not-mentioned", show obj ++ ": result has keys " ++ show (M.keys point))
        | not (M.keysSet point `Set.isSubsetOf` mentioned p)
        ]
          ++ [ ("optimal-point-infeasible", show obj ++ ": reported point " ++ show point)
             | not (specFeasibleAt p point)
             ]
          ++ [ ( "optimal-value-wrong"
               , show obj ++ ": reported " ++ show (evalAt point (objMap obj)) ++ " at " ++ show point ++ ", oracle says " ++ show t
               )
             | t /= TOptimal (evalAt point (objMap obj))
             ]

classify :: SimplexResult -> [String]
classify (SimplexResult Nothing _) = ["infeasible"]
classify (SimplexResult (Just _) rs) =
  "feasible" : [case o of Optimal _ -> "optimal"; Unbounded -> "unbounded" | ObjectiveResult _ o <- rs]

main :: IO ()
main = do
  args <- getArgs
  let (seed, count, start, profileName) = case args of
        [s, n] -> (read s, read n, 0, "default")
        [s, n, k] -> (read s, read n, read k, "default")
        [s, n, k, name] -> (read s, read n, read k, name)
        _ -> (1 :: Word64, 20000 :: Int, 0 :: Int, "default")
      profile = profileNamed profileName
  tally <- newIORef (M.empty :: M.Map String Int)
  shown <- newIORef (M.empty :: M.Map String Int)
  let bump k = modifyIORef' tally (M.insertWith (+) k 1)
  forM_ [start .. start + count - 1] $ \i -> do
    let p = fst (runGen (genProblem profile) (seed * 1000003 + fromIntegral i))
    outcome <-
      timeout 5000000 . try $ do
        r <- runNoLoggingT (twoPhaseSimplex (VarDomainMap (pDomains p)) (pObjs p) (pCons p))
        _ <- evaluate (length (show r))
        pure r
    problems <- case outcome of
      Nothing -> pure [("timeout", "no answer within 5s")]
      Just (Left (e :: SomeException)) -> pure [("crash", show e)]
      Just (Right r) -> do
        mapM_ (bump . ("answer:" ++)) (classify r)
        let found = [(tag, msg ++ "\n    result: " ++ show r) | (tag, msg) <- check p r]
        checked <- timeout 20000000 (evaluate (length (show found)))
        pure (maybe [("oracle-timeout", "the Fourier-Motzkin oracle did not finish in 20s")] (const found) checked)
    forM_ problems $ \(tag, msg) -> do
      bump ("FAIL:" ++ tag)
      seen <- M.findWithDefault 0 tag <$> readIORef shown
      when (seen < (3 :: Int)) $ do
        modifyIORef' shown (M.insertWith (+) tag 1)
        putStrLn ("[" ++ tag ++ "] case " ++ show i)
        putStrLn ("    domains: " ++ show (pDomains p))
        putStrLn ("    objectives: " ++ show (pObjs p))
        putStrLn ("    constraints: " ++ show (pCons p))
        putStrLn ("    " ++ msg)
  final <- readIORef tally
  putStrLn ("cases: " ++ show count ++ ", seed: " ++ show seed ++ ", profile: " ++ profileName)
  forM_ (M.toList final) $ \(k, n) -> putStrLn ("  " ++ k ++ ": " ++ show n)
  unless (null [k | k <- M.keys final, take 5 k == "FAIL:"]) exitFailure
