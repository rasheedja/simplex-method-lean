-- | Hand-written inputs quoted in review-round1.md, with the answer the Haskell
-- solver gives for each. Build and run: see README.md in this directory.
module Main (main) where

import Prelude hiding (EQ)

import Control.Monad (forM_)
import Control.Monad.Logger (runNoLoggingT)
import qualified Data.Map as M

import Linear.Simplex.Solver.TwoPhase (twoPhaseSimplex)
import Linear.Simplex.Types
  ( ObjectiveFunction (Max, Min)
  , ObjectiveResult (ObjectiveResult)
  , OptimisationOutcome (Optimal, Unbounded)
  , PolyConstraint (EQ, GEQ, LEQ)
  , SimplexNum
  , SimplexResult (SimplexResult)
  , Var
  , VarDomain
  , VarDomainMap (VarDomainMap)
  , boundedRange
  , lowerBoundOnly
  , nonNegative
  )

type Case = (String, [(Var, VarDomain)], [ObjectiveFunction], [PolyConstraint])

m :: [(Var, SimplexNum)] -> M.Map Var SimplexNum
m = M.fromList

cases :: [Case]
cases =
  [ ( "A1. empty domain on a variable nobody mentions is ignored"
    , [(7, boundedRange 1 0)]
    , []
    , []
    )
  , ( "A2. the same domain map, but an objective now mentions variable 7 (coefficient 0)"
    , [(7, boundedRange 1 0)]
    , [Max (m [(7, 0)])]
    , []
    )
  , ( "A3. two objectives; the second one alone brings in variable 7 and its empty domain"
    , [(1, boundedRange 0 5), (7, boundedRange 1 0)]
    , [Max (m [(1, 1)]), Max (m [(7, 1)])]
    , []
    )
  , ( "A4. variable 9 is never mentioned, so it gets no value, although its domain excludes 0"
    , [(1, nonNegative), (9, lowerBoundOnly 3)]
    , [Max (m [(1, 1)])]
    , [LEQ (m [(1, 1)]) 3]
    )
  , ( "B1. a non-basic variable is absent from the result map (x2 = 0)"
    , [(1, nonNegative), (2, nonNegative)]
    , [Max (m [(1, 1), (2, -1)])]
    , [LEQ (m [(1, 1)]) 3]
    )
  , ( "B2. a variable mentioned only with coefficient 0 still gets a value inside its domain"
    , [(1, nonNegative), (2, lowerBoundOnly 4)]
    , [Max (m [(1, 1)])]
    , [LEQ (m [(1, 1), (2, 0)]) 3]
    )
  , ( "B3. a variable missing from the domain map is unbounded"
    , []
    , [Min (m [(1, 1)])]
    , []
    )
  , ( "B4. a domain bound on a variable that only an objective mentions is enforced"
    , [(1, boundedRange 0 5)]
    , [Max (m [(1, 1)])]
    , []
    )
  , ( "C1. constant contradiction: 0 <= -1"
    , []
    , [Max (m [])]
    , [LEQ (m []) (-1)]
    )
  , ( "C2. constant tautology with a key: 0 * x1 <= 1"
    , [(1, nonNegative)]
    , [Max (m [])]
    , [LEQ (m [(1, 0)]) 1]
    )
  , ( "D1. the fixed id collision: variable 4 only occurs in a dropped constant constraint"
    , [(1, nonNegative), (4, nonNegative)]
    , [Max (m [(1, -1)])]
    , [GEQ (m [(1, 1)]) 2, LEQ (m [(4, 0)]) 1]
    )
  , ( "E1. no objectives: phase one only"
    , [(1, nonNegative)]
    , []
    , [EQ (m [(1, 2)]) 3]
    )
  ]

render :: SimplexResult -> String
render (SimplexResult Nothing results) = "infeasible, " ++ show (length results) ++ " objective results"
render (SimplexResult (Just _) results) =
  "feasible; " ++ show [outcome o | ObjectiveResult _ o <- results]
  where
    outcome (Optimal point) = "optimal at " ++ show (M.toList point)
    outcome Unbounded = "unbounded"

main :: IO ()
main = forM_ cases $ \(name, doms, objs, cons) -> do
  result <- runNoLoggingT (twoPhaseSimplex (VarDomainMap (M.fromList doms)) objs cons)
  putStrLn name
  putStrLn ("    domains:     " ++ show doms)
  putStrLn ("    objectives:  " ++ show objs)
  putStrLn ("    constraints: " ++ show cons)
  putStrLn ("    answer:      " ++ render result)
