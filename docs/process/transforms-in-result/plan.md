# Plan: change 4, the transforms and the original variables in `SimplexResult`

Planner's plan for `planner-brief.md`, revised after plan review round 1
(`plan-review-round1.md`; `plan-response-round1.md` says what changed, point by
point; `orchestrator-decisions.md` holds the decisions it follows), with one
addition made afterwards: how a caller declares a variable for a later
objective (the last section of `plan-response-round1.md`), and the two small points of plan review round 2
(`plan-review-round2.md`, N1 and N2). Findings
and the points for the owner are in `planner-report.md`.

The change was made and built in scratch copies of both code bases before it
was written down. The Haskell copy is the landed change 3 (`bb587b1`, the head
of `fix/reject-clashing-objective`) with the edits below; its suite, the
formatter, haddock and `cabal check` were run. The Lean copy is the head of
`mirror/reject-clashing-objective` (`24cdc5d`) with the edits below; the
library and the tests were built at each of the two commits planned, with
every recorded result regenerated from the changed Haskell. The six main theorems
keep their statements (`solve_sound`, `solve_correct`,
`twoPhaseSimplexTotal_sound`, `twoPhaseSimplexTotal_agrees`,
`exists_fuel_twoPhaseSimplex_eq_ok`, `twoPhaseSimplex_error`), and
`Proofs/Termination.lean` and `Solver/Total.lean` are not edited.

**Two specification-side files have to be edited, and the edit is the owner's
to approve:** `SpecSanity.lean` and `SpecTerminationSanity.lean` build
`SimplexResult` values, so each of those values gains the two fields. The
exact lines are under "Lean" below. `Spec.lean` and `SpecTermination.lean` are
not edited.

The diffs, the Lean statements and the listings in this file are copied from
the scratch work by `scratch/make_plan.py` (from `scratch/plan.template.md`);
none is typed here. The README and changelog texts are in the diffs: they were
applied in scratch, and the README's code was type-checked and run as printed.
The scratch work is:

- Lean and notes: `_orchestration/change4/scratch/` (`NOTES.md` lists it;
  "scratch" below means this directory, which is not in either repository).
  `rebuild.sh` rebuilds `lean/l3` (the archive of `24cdc5d`), `lean/l4a` (the
  first commit) and `lean/l4` (the second) and writes the diffs, build logs,
  inventories and check output that this plan cites. `scripts/lean_c4.py` is
  the Lean edit as exact text replacements, in four stages;
  `new/FurtherObjective.lean` is the new proofs file.
- Haskell: `/Users/junaid/Documents/personal/git/simplex-method/.local-reviews/followups/change4/`
  (`notes.md` lists it). `scripts/hs_c4.py` is the Haskell edit as exact text
  replacements; `scripts/verify.sh` rebuilds `h4` from `h3` (the archive of
  `bb587b1`) and runs every check; `scripts/mutants.sh` runs the reviewer's
  eight wrong implementations against the suite.

## Branches and order

| | Haskell | Lean |
|---|---|---|
| Branch | `feat/transforms-in-result`, on `fix/reject-clashing-objective` (`bb587b1`) | `mirror/transforms-in-result`, on `mirror/reject-clashing-objective` (`24cdc5d`) |
| Commits | one | the orchestrator's commit of the records, then two: the mirror, and the theorems about a further objective |

The Haskell branch is committed first. The Lean branch then records the
Haskell output at that commit and cites the commit in its README. Below,
`<H4>` stands for the short hash of the head of the Haskell branch, which does
not exist yet. It is never written into a file: `lean_c4.py docs1` takes the
hash as an argument and fails without it, and the first Lean commit message
needs the same substitution by hand.

The records of this change are committed in the Lean repository under
`docs/process/transforms-in-result/`, by the orchestrator. The ones that exist
already (this plan, the planner's report, the orchestrator's decisions, the
plan reviews and the response) are committed on the Lean branch **before the
mirror commit**, so that the directory the first commit's README names is
there when that commit is made. The implementation reports and reviews follow
as they are written. Two files of that directory are part of the second Lean
commit, because the README cites them: `AxiomsFurther.lean` and its output
`axioms-further.out`.

## Rules

As for the earlier follow-ups (`lean-followups/docs/process/followups/plan.md`,
"Rules"), with these differences.

Haskell:

- One commit, with the message given below. No co-author trailer, no mention
  of any tool.
- `nix develop -c cabal test` passes with **378 examples, 0 failures**, and the
  build prints no warning. `nix develop -c make format-check`,
  `cabal haddock all --disable-documentation` and `cabal check` are clean.
- Edited: `src/Linear/Simplex/Types.hs`,
  `src/Linear/Simplex/Solver/TwoPhase.hs`, the three test modules,
  `README.md`, `ChangeLog.md`. No other file.

Lean:

- Lean 4.36.0, core and `Std` only. No `sorry`, `axiom`, `native_decide`,
  `unsafe` or `partial`. Standard axioms only. No warnings. `autoImplicit
  false`. Every declaration has a doc comment. New lines keep to 100 columns,
  string literals excepted.
- The mirror is function for function: the Lean edit is the Haskell edit.
- No statement of a main theorem changes.
- **Edited in this branch, though earlier branches left them alone:**
  `Types.lean` (the owner's decision), `SpecSanity.lean` and
  `SpecTerminationSanity.lean` (the constructions listed below and nothing
  else), `Test/Support.lean` (the order of one list), `Test/Total.lean`
  (regenerated).
- Not edited: `Spec.lean`, `SpecTermination.lean`, `Util.lean`,
  `Proofs/Termination.lean`, `Solver/Total.lean`, `Test/Util.lean`, the six
  `.ghci` scripts, and every existing file of `Proofs/` except `Sound.lean`.
- Expected values of the tests are never edited by hand. `Test/TwoPhase.lean`
  is written by `gen_tests.py` from the `.out` files, the `.out` files are what
  the `.ghci` scripts print on the Haskell branch, and `Test/Total.lean` is
  written by `gen_total_tests.py` from `Test/TwoPhase.lean`.
- Two commits, with the messages given below; each builds clean on its own.
  No co-author trailer, no mention of any tool. No git writes by an
  implementor unless its brief says so.

---

## What was worked out

### The field names

`transforms :: [VarTransform]` and `originalVars :: Set Var`, in that order,
after the two existing fields.

- They are the names the code already has for the two values: the local
  bindings of `twoPhaseSimplex`, the parameters of `postprocess` and of
  `optimizeAllObjectives`, and (for `transforms`) the result of `preprocess`.
  A reader who goes from `postprocess originalVars transforms` to the fields
  finds the same words.
- `originalVars` follows `slackVars` and `artificialVars` of `FeasibleSystem`.
- The local bindings of the same names now shadow the field selectors. The
  build has no warning: GHC does not report the shadowing of a record field
  when `NamedFieldPuns` or `RecordWildCards` is on, and the package turns both
  on. The suite and the library were built with `-Wall` to check. A caller's
  package without those extensions gets the warning for a local binding of
  either name, and an error for a top-level one where it is used; the
  changelog says so.
- The order is the order of the brief: the list, then the set. With four
  fields of four different types a positional construction cannot mix them up.

### Does the recipe reproduce `twoPhaseSimplex`?

The recipe, for a result `SimplexResult mFeasibleSystem _ transforms
originalVars` and a further objective, is three steps: `foldr
applyTransformToObjective objective transforms`, then `optimizeFeasibleSystem`
over the feasible system, then `postprocess originalVars transforms`. The
figures of this section are for the three steps alone. The README's function
puts a check in front of them (below).

**For an objective whose variables are all in `originalVars`: yes, exactly,
and it is never rejected.** By enumeration
(`scripts/Recipe.hs`, `recipe-h4.out` in the Haskell scratch, part A): 52,224
small problems over `x1`, `x2` with each of eight kinds of domain for each
variable (so every kind of transform and every pair of kinds), four choices of
first objectives and 204 constraint systems, each with 14 further objectives.
Of the 658,944 cases in which every variable of the further objective is in
`originalVars`:

| | cases |
|---|---|
| infeasible, the recipe gives `Nothing` and `twoPhaseSimplex` with both objectives is infeasible | 255,200 |
| feasible, the recipe gives exactly the outcome `twoPhaseSimplex` gives for the objective in a call with both | 403,744 |
| feasible, another outcome | 0 |
| `optimizeFeasibleSystem` called `error` | 0 |
| the two calls returned different feasible systems | 0 |

Why it is exact. The further objective brings no new variable, so
`collectAllVars` gives the same set, `preprocess` the same transforms and the
same transformed constraints. The set of reserved ids gains the keys of the
transformed further objective. Each is the transformed key of an original
variable, which is a key of a given objective (then it was reserved already)
or of a constraint (then it is a key of a transformed constraint), and phase
one takes its fresh ids above the reserved ids and above every variable of the
constraints as given. So phase one sees the same largest id and returns the
same feasible system, and the two calls of `optimizeFeasibleSystem` are the
same call. For the same reason the check of change 3 cannot reject such an
objective: no key of it is an id phase one allocated.

And by proof, in the Lean mirror: when the recipe answers, the answer is true
of the problem that was solved (`twoPhaseSimplex_further_optimal`,
`twoPhaseSimplex_further_unbounded`, under "Lean" below). That the recipe
answers, and that the answer is the same map as in a call with both
objectives, is tested and not proved.

**For an objective with a variable that is not in `originalVars`: three
things can happen, and one of them is a wrong answer that nothing reports.**
Such a variable has no transform. The reference here is `twoPhaseSimplex` with
both objectives and the new variable declared non-negative
(`recipe-h4.out`, parts C to E; 2,193,408 cases with a new id from 3 to 9):

| The id of the new variable | feasible cases | exactly the reference | same value, another point | another answer | `error` |
|---|---|---|---|---|---|
| is the fresh variable of a shift or split, with a nonzero coefficient | 217,792 | 181,190 | 1,260 | **35,342** | 0 |
| is such an id, with coefficient 0 | 108,896 | 108,896 | 0 | 0 | 0 |
| is no such id | 1,017,984 | 661,960 | 0 | 0 | **356,024** |

1. *Used for nothing else*: the variable is a non-negative variable in no
   constraint, whatever the domain map says of it, and it is left out of the
   reported map. This is the caveat the owner wrote.
2. *The id of a slack, artificial or objective variable, with a nonzero
   coefficient*: `optimizeFeasibleSystem` calls `error` (change 3, amended
   rule). With coefficient 0 it is accepted and harmless.
3. *The id of the fresh variable of a shifted or split variable*: no check
   sees it. `applyTransformToObjective` writes the coefficient of the original
   variable over the caller's term, or the caller's term is read as a term on
   the solver's variable. For `x1 >= 2` and `x1 <= 5` (the shifted `x1` has
   id 2), the further objective `Max x1 + x2` comes back optimal at `x1 = 5`;
   with a non-negative `x2` it is unbounded (`outside-h4.out`).

**A clash is likely in ordinary use.** `preprocess` and phase one number their
own variables from just above the largest id of the problem, which is where a
caller's next variable goes too. In the enumeration a third of the feasible
cases of the last row are rejected, and one in six of the first row are
answered wrongly. So the README does not present the "non-negative variable"
reading as something to rely on. Its function carries the check: it calls
`error` for an objective with a key outside `originalVars` (the orchestrator's
decision on point 9 of the review), and the text says what the three steps do
without it. The check is on keys, coefficient 0 included, which is the
hypothesis of the Lean theorems. The reviewer's 300,000 random cases inside
`originalVars` all pass it, and it is `False` for every objective of the table
above. A library function is not planned on this branch.

**How a caller gets a new variable accepted: by declaring it in the first
call.** A variable is in `originalVars` when any objective or constraint of the
first call mentions it, even with coefficient 0. So a first call whose
objective has the term `0·x2` makes `x2` a variable of the problem, with the
domain the domain map gives it, and a further objective may then have any
coefficient on it. This is the case of the first table (every variable of the
further objective in `originalVars`), and it was checked on its own
(`scripts/Declare.hs`, `declare-h4.out`): the first objectives mention `x2`
with coefficient 0 only, no constraint mentions `x2`, each variable has each
of the eight kinds of domain (a free `x2` and a split `x1` among the 64
pairs), and the README's function is run on further objectives with a nonzero
coefficient on `x2`.

```
left out, the further objective mentions x1 and the first call never had it (the check calls error): 8192
cases, every variable of the further objective declared in the first call: 326656
infeasible on both sides: 184320
feasible, the README's function gives exactly the outcome of the call with both, same feasible system: 142336
feasible, the same outcome over another feasible system: 0
another outcome: 0
error: 0
```

For `x1 >= 2`, `x1 <= 5`, the example of the wrong answer above: with a first
objective `Max x1 + 0·x2` and `0 <= x2 <= 4`, the shifted `x1` takes id 3
instead of 2, and `Max x1 + x2` gets `x1 = 5`, `x2 = 4` from the function and
from a call with both objectives (`cases-h4.out`, the last block). The README
says this in one paragraph, and one test pins it.

### Does the order of the transforms matter?

Not for a list that `preprocess` built. Every permutation of the list was
tried on the same enumeration (`recipe-h4.out`, part F): applied to the
objective, 2,846,742 permuted lists, none gives another objective; undone on
the outcome, 1,795,716 permuted lists, none gives another outcome. The reason
is that each variable has at most one transform that substitutes it, the
fresh ids of different transforms are distinct, and no fresh id is an original
variable, so the steps read and write different keys.

The Lean library does not prove this. It proves the list's own order correct
(`assignmentOf_unapplyTransformsToVarMap` and `value_decode_preprocess` in
`Proofs/Preprocess.lean`); the fact behind the independence is
`Block.decode_of_ne` ("a block changes the decoded assignment at its own
variable only"), and no theorem speaks of another order. For an arbitrary list
of transforms the order does matter. So the README says "in the order of the
list" and nothing about other orders.

---

## Haskell: `feat/transforms-in-result`

### The source edit

`src/Linear/Simplex/Types.hs` and `src/Linear/Simplex/Solver/TwoPhase.hs`
(`change4-src.diff` in the Haskell scratch):

```diff
diff -ru h3/src/Linear/Simplex/Solver/TwoPhase.hs h4/src/Linear/Simplex/Solver/TwoPhase.hs
--- h3/src/Linear/Simplex/Solver/TwoPhase.hs
+++ h4/src/Linear/Simplex/Solver/TwoPhase.hs
@@ -16,16 +16,17 @@
   , findFeasibleSolutionReserving
   , optimizeFeasibleSystem
   , twoPhaseSimplex
+  , collectAllVars
+  , computeObjective
+  -- For optimising a further objective over the feasible system of a result
+  , applyTransformToObjective
+  , postprocess
   -- Internal functions exported for testing
   , preprocess
-  , postprocess
-  , computeObjective
-  , collectAllVars
   , generateTransform
   , getTransform
   , applyTransforms
   , applyTransform
-  , applyTransformToObjective
   , applyTransformToConstraints
   , applyShiftToObjective
   , applyShiftToConstraint
@@ -451,6 +452,12 @@
 -- The returned SimplexResult contains:
 --   * The feasible system (Nothing if infeasible)
 --   * Results for each objective function (empty if infeasible)
+--   * The transforms that were applied, and the variables of the system as given.
+--     With these two, a further objective can be optimised over the feasible system:
+--     apply the transforms to it with 'applyTransformToObjective', call
+--     'optimizeFeasibleSystem', and map the outcome back with 'postprocess'.
+--     The further objective must mention only variables of 'originalVars':
+--     with any other variable the answer can be wrong. The README has the recipe.
 twoPhaseSimplex ::
   (MonadLogger m) => VarDomainMap -> [ObjectiveFunction] -> [PolyConstraint] -> m SimplexResult
 twoPhaseSimplex domainMap objFunctions constraints = do
@@ -464,7 +471,8 @@
     "twoPhaseSimplex: Solving system with domain map " <> showT domainMap
   -- Collect original variables before any transformations. They are needed both
   -- to generate the transforms and to filter the results afterwards, so they are
-  -- collected once here and handed to 'preprocess'.
+  -- collected once here and handed to 'preprocess'. They are returned in the
+  -- result with the transforms, for a caller who optimises a further objective.
   let originalVars = collectAllVars objFunctions constraints
   let (transformedObjs, transformedConstraints, transforms) = preprocess originalVars objFunctions domainMap constraints
   logMsg LevelInfo $
@@ -488,7 +496,7 @@
   case mFeasibleSystem of
     Nothing -> do
       logMsg LevelInfo "twoPhaseSimplex: No feasible solution found in phase 1"
-      pure $ SimplexResult Nothing []
+      pure $ SimplexResult Nothing [] transforms originalVars
     Just feasibleSystem -> do
       logMsg LevelInfo "twoPhaseSimplex: Feasible system found for transformed system"
       logMsg LevelDebug $
@@ -496,7 +504,7 @@
           <> Text.pack (prettyShowDict feasibleSystem.dict)
       objResults <- optimizeAllObjectives originalVars transforms feasibleSystem (zip objFunctions transformedObjs)
       logMsg LevelDebug $ "twoPhaseSimplex: All objective results: " <> showT objResults
-      pure $ SimplexResult (Just feasibleSystem) objResults
+      pure $ SimplexResult (Just feasibleSystem) objResults transforms originalVars
 
 -- | Optimize all objective functions over the given feasible system.
 -- Returns a list of ObjectiveResult, one for each objective function.
diff -ru h3/src/Linear/Simplex/Types.hs h4/src/Linear/Simplex/Types.hs
--- h3/src/Linear/Simplex/Types.hs
+++ h4/src/Linear/Simplex/Types.hs
@@ -8,6 +8,7 @@
 module Linear.Simplex.Types where
 
 import qualified Data.Map as M
+import Data.Set (Set)
 import GHC.Generics (Generic)
 import Numeric.Natural (Natural)
 
@@ -45,12 +46,22 @@
   deriving (Show, Read, Eq, Generic)
 
 -- | Complete result of the two-phase simplex method.
--- Contains
+-- Contains feasibility information and results for all requested objectives,
+-- and the two values that relate the feasible system to the problem as given.
 data SimplexResult = SimplexResult
   { feasibleSystem :: Maybe FeasibleSystem
-  -- ^ The feasible system (Nothing if infeasible)
+  -- ^ The feasible system (Nothing if infeasible).
+  -- It is in the transformed variables, see 'transforms'.
   , objectiveResults :: [ObjectiveResult]
   -- ^ Results for each objective (empty if infeasible)
+  , transforms :: [VarTransform]
+  -- ^ The variable transforms applied before solving, as
+  -- 'Linear.Simplex.Solver.TwoPhase.preprocess' returns them.
+  -- Present whether or not the problem is feasible.
+  , originalVars :: Set Var
+  -- ^ The variables of the problem as given:
+  -- 'Linear.Simplex.Solver.TwoPhase.collectAllVars' of the objectives and the constraints.
+  -- Present whether or not the problem is feasible.
   }
   deriving (Show, Read, Eq, Generic)
 
```

The doc comment of `twoPhaseSimplex`, which is the text on Hackage, gives the
three steps together with their condition. In the export list the four
functions that the README tells callers to use (`collectAllVars`,
`computeObjective`, `applyTransformToObjective`, `postprocess`) leave the
group "Internal functions exported for testing"; nothing is added to or taken
from the exports.

The haddock links to `preprocess` and `collectAllVars` are written with the
module name because `Types.hs` cannot import the solver. Haddock prints the
same output as before the change but for one line number, with no new "could
not find link destinations" (`c3a-haddock.log`, `h4-haddock.log`).

Nothing else in `src/` builds or matches a `SimplexResult`.

### The tests

**Refactoring.** Every positional pattern on `SimplexResult` gains two
wildcards: 15 in `TwoPhaseSpec.hs`, 4 in `SpecSupport.hs`, 6 in
`PropertySpec.hs`. The four comparisons with `SimplexResult Nothing []` become
comparisons of the two fields they were about,
``(result.feasibleSystem, result.objectiveResults) `shouldBe` (Nothing, [])``:
the whole result now also holds the transforms and the variables, which differ
from one of those four tests to the next. With the source edit and this
refactoring alone the suite passes with the count of change 3, **358 examples,
0 failures** (`h4-refactor-test.log`).

**New tests**, 20 examples, expected values from runs (`cases-h4.out`,
`outside-h4.out`):

- `TwoPhaseSpec.hs`, a new `describe "the transforms and original variables of
  a SimplexResult"` at the end of the file:
  - the fields are what `preprocess` and `collectAllVars` give, on a problem
    with every kind of transform, and are pinned as literals;
  - they are filled in when phase one finds the problem infeasible, on a
    problem with a variable that only the objective mentions, and when a fixed
    value contradicts a constraint (the whole result is compared);
  - twelve problems, one per kind of transform and per edge (no transform; an
    upper bound; shifts; a shift with an upper bound; splits; a split with an
    upper bound; a fixed variable; every kind at once; an unbounded further
    objective; a first call with no objective; coefficient 0 on a shifted
    variable; an infeasible problem): the README's function gives the pinned
    outcome, and `twoPhaseSimplex` with both objectives gives the same
    outcomes as the first call followed by it;
  - four tests for a further objective with a variable the problem never
    had. One is of the check: the README's function answers two objectives
    over `x1` and calls `error` for four with another key, whatever the id is
    used for and with coefficient 0 too. One is of declaring the variable: a
    first call whose objective mentions `x2` with coefficient 0, with `x2` in
    no constraint and in `[0, 4]`, and `x1` shifted; the function then gives
    `Max x1 + x2` the outcome that `twoPhaseSimplex` gives it in a call with
    both objectives. Two are of what the three steps do without the check: a
    non-negative variable in no constraint when the id is used for nothing
    else, and phase two's `error` when it is the slack or the objective
    variable's. No test asserts an answer the README calls wrong.
- `PropertySpec.hs`, a new property over the existing generator of systems
  with two objectives (300 cases, every variable bounded, so shifts, fixed
  variables and upper bounds): the three steps for the second objective over
  the result for the first give exactly the second outcome of a call with
  both.

The helper `optimizeFurther` of the tests is the README's function, check
included; `withoutCheck` is its three steps.

The new tests cannot be run on the parent commit: they do not compile without
the fields.

```diff
diff -ru h3/test/Linear/Simplex/Solver/PropertySpec.hs h4/test/Linear/Simplex/Solver/PropertySpec.hs
--- h3/test/Linear/Simplex/Solver/PropertySpec.hs
+++ h4/test/Linear/Simplex/Solver/PropertySpec.hs
@@ -14,9 +14,12 @@
 --
 --   * the reported optimum is attained at a feasible point,
 --   * its objective value equals the brute-force optimum computed from the
---     vertices of the feasible polytope (and feasibility agrees), and
+--     vertices of the feasible polytope (and feasibility agrees),
 --   * the result for one objective does not depend on the other objectives
---     requested alongside it.
+--     requested alongside it, and
+--   * a further objective optimised over the returned feasible system, with the
+--     returned transforms and original variables, gets the outcome it gets when
+--     it is requested in the same call.
 --
 -- Every generated variable has a finite domain, so every generated LP is
 -- bounded and the ideal answer is always @Optimal@.
@@ -27,6 +30,7 @@
 import Control.Monad.Logger (runNoLoggingT)
 import Data.List (nub, sortOn)
 import qualified Data.Map as M
+import Data.Maybe (listToMaybe)
 import Data.Ratio ((%))
 import qualified Data.Set as Set
 import Test.Hspec (Spec, describe, it, shouldBe)
@@ -48,7 +52,13 @@
   , vectorOf
   )
 
-import Linear.Simplex.Solver.TwoPhase (computeObjective, twoPhaseSimplex)
+import Linear.Simplex.Solver.TwoPhase
+  ( applyTransformToObjective
+  , computeObjective
+  , optimizeFeasibleSystem
+  , postprocess
+  , twoPhaseSimplex
+  )
 import Linear.Simplex.Types
   ( ObjectiveFunction (..)
   , ObjectiveResult (..)
@@ -119,6 +129,12 @@
         property $
           \(kase :: IndependenceCase) -> propObjectiveIndependence kase
 
+  describe "a further objective over the returned feasible system" $
+    modifyMaxSuccess (const 300) $
+      it "gets the outcome it gets when it is requested in the same call" $
+        property $
+          \(kase :: IndependenceCase) -> propFurtherObjective kase
+
 -- Properties -----------------------------------------------------------------
 
 -- | Every reported optimal point satisfies the constraints and the domains.
@@ -128,8 +144,8 @@
   pure $
     counterexample (renderLP lp result) $
       case result of
-        SimplexResult Nothing _ -> property True
-        SimplexResult (Just _) results -> conjoin (map checkResult results)
+        SimplexResult Nothing _ _ _ -> property True
+        SimplexResult (Just _) results _ _ -> conjoin (map checkResult results)
   where
     checkResult (ObjectiveResult obj outcome) = case outcome of
       Unbounded ->
@@ -150,7 +166,7 @@
   pure $
     counterexample (renderLP lp result) $
       case result of
-        SimplexResult Nothing results ->
+        SimplexResult Nothing results _ _ ->
           conjoin
             [ counterexample
                 ("solver says infeasible, but the brute force found the feasible points " ++ show vertices)
@@ -159,7 +175,7 @@
                 ("solver says infeasible, but it still returned objective results " ++ show results)
                 (property (null results))
             ]
-        SimplexResult (Just _) results ->
+        SimplexResult (Just _) results _ _ ->
           conjoin
             [ counterexample
                 "solver says feasible, but the brute force found no feasible vertex"
@@ -221,14 +237,47 @@
       )
       (property (outcomeValueOf o2 withBoth == outcomeValueOf o2 withOne))
 
+-- | Optimising a further objective over the feasible system of a result, with
+-- the result's transforms and original variables, gives exactly the outcome
+-- that 'twoPhaseSimplex' gives for that objective in a call with both.
+propFurtherObjective :: IndependenceCase -> Property
+propFurtherObjective (IndependenceCase (lp, o1, o2)) = ioProperty $ do
+  -- Restate the domains again without o2, so that o2 mentions no variable that
+  -- the first call does not have.
+  let padded = padConstraints lp {lpObjectives = [o1]}
+  withOne <- solveLP padded
+  withBoth <- solveLP padded {lpObjectives = [o1, o2]}
+  further <-
+    runNoLoggingT $
+      traverse
+        ( \feasibleSystem -> do
+            let transformedObjective = foldr applyTransformToObjective o2 withOne.transforms
+            outcome <- optimizeFeasibleSystem transformedObjective feasibleSystem
+            pure $ postprocess withOne.originalVars withOne.transforms outcome
+        )
+        withOne.feasibleSystem
+  pure $
+    counterexample
+      ( unlines
+          [ "constraints: " ++ show padded.lpConstraints
+          , "domains: " ++ show (lpDomainMap padded)
+          , "objective 1: " ++ show o1
+          , "objective 2: " ++ show o2
+          , "solving [o1] gave " ++ show withOne
+          , "optimising o2 over its feasible system gave " ++ show further
+          , "solving [o1, o2] gave " ++ show withBoth
+          ]
+      )
+      (property (further == fmap (.outcome) (listToMaybe (drop 1 withBoth.objectiveResults))))
+
 -- | The comparison key for one objective's result: whether the system was
 -- infeasible, whether the objective was unbounded, or the optimal value.
 data OutcomeValue = Infeasible | NoResult | UnboundedValue | OptimalValue SimplexNum
   deriving (Eq, Show)
 
 outcomeValueOf :: ObjectiveFunction -> SimplexResult -> OutcomeValue
-outcomeValueOf _ (SimplexResult Nothing _) = Infeasible
-outcomeValueOf obj (SimplexResult (Just _) results) =
+outcomeValueOf _ (SimplexResult Nothing _ _ _) = Infeasible
+outcomeValueOf obj (SimplexResult (Just _) results _ _) =
   case [valueOf r | r@(ObjectiveResult o _) <- results, o == obj] of
     (value : _) -> value
     [] -> NoResult
diff -ru h3/test/Linear/Simplex/Solver/SpecSupport.hs h4/test/Linear/Simplex/Solver/SpecSupport.hs
--- h3/test/Linear/Simplex/Solver/SpecSupport.hs
+++ h4/test/Linear/Simplex/Solver/SpecSupport.hs
@@ -51,26 +51,26 @@
 expectOptimalValues :: SimplexResult -> (VarLitMap -> Expectation) -> Expectation
 expectOptimalValues result check =
   case result of
-    SimplexResult (Just _) [ObjectiveResult _ (Optimal values)] -> check values
+    SimplexResult (Just _) [ObjectiveResult _ (Optimal values)] _ _ -> check values
     _ -> expectationFailure $ "Expected a single optimal objective result, got " ++ show result
 
 -- | Assert the single objective came back unbounded.
 expectUnbounded :: SimplexResult -> Expectation
 expectUnbounded result =
   case result of
-    SimplexResult (Just _) [ObjectiveResult _ Unbounded] -> pure ()
+    SimplexResult (Just _) [ObjectiveResult _ Unbounded] _ _ -> pure ()
     _ -> expectationFailure $ "Expected a single unbounded objective result, got " ++ show result
 
 -- | Assert phase one found no feasible system.
 expectInfeasible :: SimplexResult -> Expectation
 expectInfeasible result =
   case result of
-    SimplexResult Nothing _ -> pure ()
+    SimplexResult Nothing _ _ _ -> pure ()
     _ -> expectationFailure $ "Expected an infeasible system, got " ++ show result
 
 -- | Assert a feasible system with one outcome per check, in objective order.
 expectOutcomes :: [OptimisationOutcome -> Expectation] -> SimplexResult -> Expectation
-expectOutcomes checks (SimplexResult (Just _) results)
+expectOutcomes checks (SimplexResult (Just _) results _ _)
   | length results == length checks =
       sequence_ $ zipWith (\objectiveResult check -> check objectiveResult.outcome) results checks
 expectOutcomes checks result =
diff -ru h3/test/Linear/Simplex/Solver/TwoPhaseSpec.hs h4/test/Linear/Simplex/Solver/TwoPhaseSpec.hs
--- h3/test/Linear/Simplex/Solver/TwoPhaseSpec.hs
+++ h4/test/Linear/Simplex/Solver/TwoPhaseSpec.hs
@@ -106,7 +106,7 @@
       actual <- withinTimeout $ runNoLoggingT $ twoPhaseSimplex domainMap objectives constraints
       case actual of
         Nothing -> expectationFailure "Solver timed out after five seconds on the bounded cycling LP"
-        Just (SimplexResult (Just _) results) -> do
+        Just (SimplexResult (Just _) results _ _) -> do
           map (.objectiveFunction) results `shouldBe` objectives
           -- The second constraint implies d >= b - 3a + 2c, hence
           -- z <= b - 30a - 42c <= 1. (a,b,c,d,z)=(0,1,0,1,1)
@@ -192,7 +192,7 @@
             ]
       actual <- withinTimeout $ runNoLoggingT $ twoPhaseSimplex domains objectives cornerConstraints
       case actual of
-        Just (SimplexResult (Just feasible) results) -> do
+        Just (SimplexResult (Just feasible) results _ _) -> do
           -- x1,x2 >= 1 and x1+x2 <= 2 force the unique point (1,1).
           -- A residual artificial basic must not relax either lower bound.
           map (.objectiveFunction) results `shouldBe` objectives
@@ -219,7 +219,7 @@
             ]
       actual <- withinTimeout $ runNoLoggingT $ twoPhaseSimplex domains objectives redundantEqualities
       case actual of
-        Just (SimplexResult (Just feasible) results) -> do
+        Just (SimplexResult (Just feasible) results _ _) -> do
           M.size (M.delete feasible.objectiveVar feasible.dict) `shouldBe` 1
           map (.objectiveFunction) results `shouldBe` objectives
           mapM_
@@ -270,10 +270,10 @@
       -- with logging switched off has to solve the problem identically.
       let result = runIdentity $ runNoLoggingT $ twoPhaseSimplex domainMap [obj] constraints
       case result of
-        SimplexResult (Just _) [ObjectiveResult _ (Optimal varMap)] -> do
+        SimplexResult (Just _) [ObjectiveResult _ (Optimal varMap)] _ _ -> do
           varMap `shouldBe` M.fromList [(1, 3), (2, 4)]
           computeObjective obj varMap `shouldBe` 29
-        SimplexResult Nothing _ -> expectationFailure "Expected optimal but got infeasible"
+        SimplexResult Nothing _ _ _ -> expectationFailure "Expected optimal but got infeasible"
         _ -> expectationFailure $ "Unexpected result from the pure solver run: " ++ show result
 
     it "logs one line per pivot at Info with no dictionary dumps" $ do
@@ -288,8 +288,8 @@
       -- mention the row type.
       infoLines `shouldSatisfy` all (not . Text.isInfixOf "DictValue")
       case result of
-        SimplexResult (Just _) [ObjectiveResult _ (Optimal varMap)] -> varMap `shouldBe` M.fromList [(1, 3), (2, 4)]
-        SimplexResult Nothing _ -> expectationFailure "Expected optimal but got infeasible"
+        SimplexResult (Just _) [ObjectiveResult _ (Optimal varMap)] _ _ -> varMap `shouldBe` M.fromList [(1, 3), (2, 4)]
+        SimplexResult Nothing _ _ _ -> expectationFailure "Expected optimal but got infeasible"
         _ -> expectationFailure $ "Unexpected result from the logged run: " ++ show result
 
   describe "twoPhaseSimplex" $ do
@@ -1078,7 +1078,7 @@
         ( \constraint ->
             it (show constraint ++ " is infeasible") $ do
               result <- runNoLoggingT $ twoPhaseSimplex (VarDomainMap M.empty) [] [constraint]
-              result `shouldBe` SimplexResult Nothing []
+              (result.feasibleSystem, result.objectiveResults) `shouldBe` (Nothing, [])
         )
         [LEQ M.empty (-1), GEQ M.empty 1, EQ M.empty 1, EQ M.empty (-1)]
 
@@ -1099,7 +1099,7 @@
     it "treats an explicit zero coefficient as a constant constraint" $ do
       let domainMap = VarDomainMap $ M.singleton 1 nonNegative
       result <- runNoLoggingT $ twoPhaseSimplex domainMap [] [LEQ (M.singleton 1 0) (-1)]
-      result `shouldBe` SimplexResult Nothing []
+      (result.feasibleSystem, result.objectiveResults) `shouldBe` (Nothing, [])
 
     it "finds a feasible system for a single constant tautology without throwing" $ do
       actual <- runNoLoggingT $ findFeasibleSolution [LEQ M.empty 1]
@@ -1297,8 +1297,8 @@
       actualResult2 <- solveWith domainMap2 [obj] constraints
       -- Both should produce the same optimal solution with x₁=3, x₂=4
       case (actualResult1, actualResult2) of
-        ( SimplexResult (Just _) [ObjectiveResult _ (Optimal varMap1)]
-          , SimplexResult (Just _) [ObjectiveResult _ (Optimal varMap2)]
+        ( SimplexResult (Just _) [ObjectiveResult _ (Optimal varMap1)] _ _
+          , SimplexResult (Just _) [ObjectiveResult _ (Optimal varMap2)] _ _
           ) -> do
             varMap1 `shouldBe` M.fromList [(1, 3), (2, 4)]
             varMap1 `shouldBe` varMap2
@@ -1398,12 +1398,12 @@
       actualResult <- solveWith domainMap [obj] constraints
       expectOptimal obj (M.fromList [(1, 4), (2, 1)]) 4 actualResult
       case actualResult of
-        SimplexResult (Just feasibleSystem) _ -> do
+        SimplexResult (Just feasibleSystem) _ _ _ -> do
           -- x₂ = 1 leaves x₁ <= 4 and x₁ <= 10, both bounded rows with no
           -- artificial variable, and no row mentions the fixed variable.
           feasibleSystem.artificialVars `shouldBe` []
           mapM_ (\row -> row.varMapSum `shouldSatisfy` M.notMember 2) (M.elems feasibleSystem.dict)
-        SimplexResult Nothing _ -> expectationFailure "Expected a feasible system"
+        SimplexResult Nothing _ _ _ -> expectationFailure "Expected a feasible system"
 
     it "reports infeasibility when a fixed value contradicts a constraint" $ do
       -- x₂ = 7 but x₂ <= 5 leaves the constant contradiction 0 <= -2.
@@ -1411,7 +1411,7 @@
           constraints = [LEQ (M.singleton 2 1) 5]
           domainMap = VarDomainMap $ M.singleton 2 (boundedRange 7 7)
       actualResult <- solveWith domainMap [obj] constraints
-      actualResult `shouldBe` SimplexResult Nothing []
+      (actualResult.feasibleSystem, actualResult.objectiveResults) `shouldBe` (Nothing, [])
 
     it "optimizes an objective that only mentions a fixed variable" $ do
       let obj = Max (M.singleton 2 1)
@@ -2427,7 +2427,7 @@
     it "give the same optima as before" $ do
       actualResult <- runNoLoggingT $ twoPhaseSimplex domainMap objectives constraints
       case actualResult of
-        SimplexResult _ [ObjectiveResult minObj (Optimal minVals), ObjectiveResult maxObj (Optimal maxVals)] -> do
+        SimplexResult _ [ObjectiveResult minObj (Optimal minVals), ObjectiveResult maxObj (Optimal maxVals)] _ _ -> do
           computeObjective minObj minVals `shouldBe` (3 % 10)
           computeObjective maxObj maxVals `shouldBe` (1 % 2)
         _ -> expectationFailure "Expected optimal results for both objectives"
@@ -2926,7 +2926,7 @@
             ]
       result <- solveNonNeg [obj1, obj2] constraints
       -- Infeasible, and no objective results
-      result `shouldBe` SimplexResult Nothing []
+      (result.feasibleSystem, result.objectiveResults) `shouldBe` (Nothing, [])
 
     it "optimizes Max and Min of same function over feasible region" $ do
       -- Feasible region: 0 ≤ x₁ ≤ 10
@@ -3056,13 +3056,13 @@
     it "reports an unbounded objective through twoPhaseSimplex" $ do
       actual <- runNoLoggingT $ twoPhaseSimplex bothNonNegative [unboundedObjective] [constraint]
       case actual of
-        SimplexResult (Just _) [ObjectiveResult _ Unbounded] -> pure ()
+        SimplexResult (Just _) [ObjectiveResult _ Unbounded] _ _ -> pure ()
         result -> expectationFailure $ "Expected a feasible system with an unbounded objective, got " ++ show result
 
     it "still returns the optimum when the objective only uses constrained variables" $ do
       actual <- runNoLoggingT $ twoPhaseSimplex bothNonNegative [Max (M.singleton 1 1)] [constraint]
       case actual of
-        SimplexResult (Just _) [ObjectiveResult _ (Optimal varVals)] ->
+        SimplexResult (Just _) [ObjectiveResult _ (Optimal varVals)] _ _ ->
           M.lookup 1 varVals `shouldBe` Just 1
         result -> expectationFailure $ "Expected the optimum x₁ = 1, got " ++ show result
 
@@ -3070,7 +3070,7 @@
       let objectives = [Max (M.singleton 1 1), unboundedObjective]
       actual <- runNoLoggingT $ twoPhaseSimplex bothNonNegative objectives [constraint]
       case actual of
-        SimplexResult (Just _) [ObjectiveResult _ firstOutcome, ObjectiveResult _ secondOutcome] -> do
+        SimplexResult (Just _) [ObjectiveResult _ firstOutcome, ObjectiveResult _ secondOutcome] _ _ -> do
           case firstOutcome of
             Optimal varVals -> M.findWithDefault 0 1 varVals `shouldBe` 1
             Unbounded -> expectationFailure "The constraint bounds the first objective"
@@ -3082,3 +3082,217 @@
       case mfs of
         Just feasible -> feasible.slackVars `shouldSatisfy` (\vars -> not (null vars) && all (> 5) vars)
         Nothing -> expectationFailure "A single constraint x₁ <= 1 is feasible"
+
+  describe "the transforms and original variables of a SimplexResult" $ do
+    let x1 = M.singleton 1 1
+        x2 = M.singleton 2 1
+        sumBoth = M.fromList [(1, 1), (2, 1)]
+        domains = VarDomainMap . M.fromList
+        -- The README's function: optimise a further objective over the feasible
+        -- system of a result, then map the outcome back to the original variables.
+        optimizeFurther :: SimplexResult -> ObjectiveFunction -> IO (Maybe OptimisationOutcome)
+        optimizeFurther result furtherObjective
+          | not (M.keysSet furtherObjective.objective `Set.isSubsetOf` result.originalVars) =
+              error "optimizeFurther: the objective mentions a variable the problem never had"
+          | otherwise = withoutCheck result furtherObjective
+        -- Its three steps without its check, to pin what the check is for.
+        withoutCheck :: SimplexResult -> ObjectiveFunction -> IO (Maybe OptimisationOutcome)
+        withoutCheck result furtherObjective =
+          runNoLoggingT $
+            traverse
+              ( \feasibleSystem -> do
+                  let transformedObjective = foldr applyTransformToObjective furtherObjective result.transforms
+                  outcome <- optimizeFeasibleSystem transformedObjective feasibleSystem
+                  pure $ postprocess result.originalVars result.transforms outcome
+              )
+              result.feasibleSystem
+        everyKindDomains = domains [(2, boundedRange 1 4), (3, boundedRange 2 2), (4, boundedRange 0 9), (5, nonNegative)]
+        everyKindObjectives = [Max sumBoth, Min (M.singleton 4 1)]
+        everyKindConstraints =
+          [ LEQ (M.fromList [(1, 1), (2, 1), (3, 1), (4, 1), (5, 1)]) 12
+          , GEQ (M.fromList [(1, 1), (5, -1)]) (-3)
+          ]
+
+    it "are what preprocess and collectAllVars give" $ do
+      -- x1 is unbounded, x2 is in [1, 4], x3 is fixed at 2, x4 is in [0, 9], x5 >= 0.
+      let vars = collectAllVars everyKindObjectives everyKindConstraints
+          (_, _, transforms) = preprocess vars everyKindObjectives everyKindDomains everyKindConstraints
+      result <- solveWith everyKindDomains everyKindObjectives everyKindConstraints
+      result.feasibleSystem `shouldSatisfy` isJust
+      result.originalVars `shouldBe` vars
+      result.transforms `shouldBe` transforms
+      result.originalVars `shouldBe` Set.fromList [1, 2, 3, 4, 5]
+      result.transforms `shouldBe` [Split 1 7 8, Shift 2 6 1, AddUpperBound 2 4, Fix 3 2, AddUpperBound 4 9]
+
+    it "are filled in when phase one finds the problem infeasible" $ do
+      -- x1 >= 2 and x1 <= 1. x2 is in the objective only.
+      result <- solveWith (domains [(1, lowerBoundOnly 2), (2, nonNegative)]) [Max sumBoth] [LEQ x1 1]
+      result `shouldBe` SimplexResult Nothing [] [Shift 1 3 2] (Set.fromList [1, 2])
+
+    it "are filled in when a fixed value contradicts a constraint" $ do
+      -- x2 = 7 and x2 <= 5.
+      result <- solveWith (domains [(2, boundedRange 7 7)]) [Max x2] [LEQ x2 5]
+      result `shouldBe` SimplexResult Nothing [] [Fix 2 7] (Set.singleton 2)
+
+    describe "optimising a further objective with them gives what twoPhaseSimplex gives for it" $ do
+      mapM_
+        ( \(name, domainMap, constraints, firstObjectives, furtherObjective, expected) ->
+            it name $ do
+              first <- solveWith domainMap firstObjectives constraints
+              both <- solveWith domainMap (firstObjectives ++ [furtherObjective]) constraints
+              further <- optimizeFurther first furtherObjective
+              further `shouldBe` expected
+              map (.outcome) both.objectiveResults
+                `shouldBe` map (.outcome) first.objectiveResults ++ maybe [] pure further
+        )
+        [
+          ( "with no transform"
+          , domains [(1, nonNegative), (2, nonNegative)]
+          , [LEQ sumBoth 4, LEQ x1 3]
+          , [Max x1]
+          , Max x2
+          , Just (Optimal (M.fromList [(2, 4)]))
+          )
+        ,
+          ( "with an upper bound"
+          , domains [(1, boundedRange 0 3), (2, nonNegative)]
+          , [LEQ sumBoth 4]
+          , [Max x1]
+          , Max (M.fromList [(1, 1), (2, 2)])
+          , Just (Optimal (M.fromList [(2, 4)]))
+          )
+        ,
+          ( "with shifted variables"
+          , domains [(1, lowerBoundOnly 1), (2, lowerBoundOnly (-2))]
+          , [LEQ sumBoth 4]
+          , [Max x1]
+          , Min (M.fromList [(1, 1), (2, 3)])
+          , Just (Optimal (M.fromList [(1, 1), (2, -2)]))
+          )
+        ,
+          ( "with a shifted variable that has an upper bound"
+          , domains [(1, boundedRange 1 3), (2, nonNegative)]
+          , [LEQ sumBoth 5]
+          , [Min x2]
+          , Max (M.fromList [(1, -1), (2, 1)])
+          , Just (Optimal (M.fromList [(1, 1), (2, 4)]))
+          )
+        ,
+          ( "with split variables"
+          , domains []
+          , [LEQ sumBoth 5, LEQ (M.fromList [(1, 1), (2, -1)]) 1]
+          , [Max x1]
+          , Max (M.fromList [(1, 2), (2, 1)])
+          , Just (Optimal (M.fromList [(1, 3), (2, 2)]))
+          )
+        ,
+          ( "with a split variable that has an upper bound"
+          , domains [(1, upperBoundOnly 3), (2, nonNegative)]
+          , [GEQ (M.fromList [(1, 1), (2, -1)]) (-4)]
+          , [Max x1]
+          , Max x2
+          , Just (Optimal (M.fromList [(1, 3), (2, 7)]))
+          )
+        ,
+          ( "with a fixed variable"
+          , domains [(1, nonNegative), (2, boundedRange 2 2)]
+          , [LEQ sumBoth 5]
+          , [Max x1]
+          , Max x2
+          , Just (Optimal (M.fromList [(2, 2)]))
+          )
+        ,
+          ( "with every kind of transform at once"
+          , everyKindDomains
+          , everyKindConstraints
+          , everyKindObjectives
+          , Min (M.fromList [(1, 1), (2, -1), (3, 5), (4, 0), (5, 2)])
+          , Just (Optimal (M.fromList [(1, -3), (2, 4), (3, 2)]))
+          )
+        ,
+          ( "when the further objective is unbounded"
+          , domains []
+          , [LEQ sumBoth 5, LEQ (M.fromList [(1, 1), (2, -1)]) 1]
+          , [Max x1]
+          , Min x1
+          , Just Unbounded
+          )
+        ,
+          ( "when the first call had no objective"
+          , domains [(1, lowerBoundOnly 2)]
+          , [LEQ x1 5]
+          , []
+          , Min x1
+          , Just (Optimal (M.fromList [(1, 2)]))
+          )
+        ,
+          ( "when the further objective has coefficient zero on a shifted variable"
+          , domains [(1, lowerBoundOnly 2), (2, lowerBoundOnly 1)]
+          , [LEQ sumBoth 6]
+          , [Max x1]
+          , Max (M.fromList [(1, 0), (2, 1)])
+          , Just (Optimal (M.fromList [(1, 2), (2, 4)]))
+          )
+        ,
+          ( "when the problem is infeasible"
+          , domains [(1, lowerBoundOnly 2)]
+          , [LEQ x1 1]
+          , [Max x1]
+          , Min x1
+          , Nothing
+          )
+        ]
+
+    describe "a further objective that mentions a variable the problem never had" $ do
+      -- x1 >= 2 and x1 <= 5. The shifted x1 takes id 2, the slack variable id 3
+      -- and the objective variable id 4.
+      let solveShifted = solveWith (domains [(1, lowerBoundOnly 2)]) [Max x1] [LEQ x1 5]
+          notOriginal = errorCall "optimizeFurther: the objective mentions a variable the problem never had"
+          rejection =
+            errorCall
+              "optimizeFeasibleSystem: The objective mentions a variable id that the feasible system uses for a slack, artificial or objective variable. Build the feasible system with findFeasibleSolutionReserving, reserving the objective's variables."
+
+      it "is caught by the check on the objective's variables, whatever its id" $ do
+        -- The check of the README's function. Id 2 is the shifted x1, 3 the slack
+        -- variable, 9 is used for nothing. A key with coefficient 0 counts.
+        first <- solveShifted
+        inside <- mapM (optimizeFurther first) [Min x1, Max (M.singleton 1 0)]
+        inside `shouldBe` [Just (Optimal (M.fromList [(1, 2)])), Just (Optimal (M.fromList [(1, 2)]))]
+        mapM_
+          (\furtherObjective -> optimizeFurther first furtherObjective `shouldThrow` notOriginal)
+          [ Max sumBoth
+          , Max (M.fromList [(1, 1), (2, 0)])
+          , Max (M.fromList [(1, 1), (3, -1)])
+          , Max (M.singleton 9 1)
+          ]
+
+      it "is a variable of the problem once the first call mentions it, even with coefficient 0" $ do
+        -- x2 is in no constraint. The first objective declares it with coefficient 0
+        -- and the domain map bounds it, so the shifted x1 takes id 3 and not 2.
+        let declaring = domains [(1, lowerBoundOnly 2), (2, boundedRange 0 4)]
+            firstObjective = Max (M.fromList [(1, 1), (2, 0)])
+        first <- solveWith declaring [firstObjective] [LEQ x1 5]
+        first.originalVars `shouldBe` Set.fromList [1, 2]
+        first.transforms `shouldBe` [Shift 1 3 2, AddUpperBound 2 4]
+        further <- optimizeFurther first (Max sumBoth)
+        further `shouldBe` Just (Optimal (M.fromList [(1, 5), (2, 4)]))
+        both <- solveWith declaring [firstObjective, Max sumBoth] [LEQ x1 5]
+        map (.outcome) both.objectiveResults
+          `shouldBe` map (.outcome) first.objectiveResults ++ maybe [] pure further
+
+      it "without the check, is a non-negative variable in no constraint when its id is used for nothing else" $ do
+        first <- solveShifted
+        first.transforms `shouldBe` [Shift 1 2 2]
+        fmap (\feasible -> (feasible.slackVars, feasible.objectiveVar)) first.feasibleSystem `shouldBe` Just ([3], 4)
+        bounded <- withoutCheck first (Max (M.fromList [(1, 1), (9, -1)]))
+        bounded `shouldBe` Just (Optimal (M.fromList [(1, 5)]))
+        unboundedAbove <- withoutCheck first (Max (M.singleton 9 1))
+        unboundedAbove `shouldBe` Just Unbounded
+        -- x9 is 0 at the optimum. It is no variable of the problem, so it is not reported.
+        atZero <- withoutCheck first (Min (M.singleton 9 1))
+        atZero `shouldBe` Just (Optimal (M.fromList [(1, 2)]))
+
+      it "without the check, is rejected by phase two when its id is the slack or the objective variable's" $ do
+        first <- solveShifted
+        withoutCheck first (Max (M.fromList [(1, 1), (3, -1)])) `shouldThrow` rejection
+        withoutCheck first (Max (M.fromList [(1, 1), (4, -1)])) `shouldThrow` rejection
```

Result: **378 examples, 0 failures**, no warning (`h4-test.log`);
`fourmolu -m check src test` passes (`h4-fourmolu.log`).

The reviewer's eight wrong implementations of the two changed lines of
`twoPhaseSimplex` (`scripts/mutants.py`, run by `scripts/mutants.sh`) each
fail the suite (`mutants.out`):

```
M1-infeasible-no-transforms: 378 examples, 2 failures
M2-infeasible-no-vars: 378 examples, 3 failures
M3-feasible-reversed-transforms: 378 examples, 2 failures
M4-feasible-vars-of-constraints-only: 378 examples, 2 failures
M5-feasible-vars-of-transformed-problem: 378 examples, 14 failures
M6-feasible-no-transforms: 378 examples, 14 failures
M7-feasible-no-upper-bound-transforms: 378 examples, 2 failures
M8-infeasible-vars-of-constraints-only: 378 examples, 1 failure
```

The last one passed the suite of the first version of this plan; the
infeasible problem with a variable in the objective only is what catches it.
The fourth was caught by the property alone; the test that declares `x2` in
the objective only now catches it too.

### README and changelog

The README's data declaration gains the two fields, with a paragraph that says
what they are; the sentence that the review of change 3 added on the
`feasibleSystem` of a `SimplexResult` now points to a new section, "Optimizing
A Further Objective"; the example at the end gains two wildcards in its
pattern. The changelog gets a new first bullet. No sentence says that a
hand-written postprocessor is not verified.

The new section holds a function, `optimizeFurther`, to copy: a check that the
objective mentions only variables of `originalVars`, which calls `error`
otherwise, then the three steps. It is README text, not a library function.
After it: the three steps one by one, what the result is, and what the three
steps do without the check, where the answer "can be wrong" (it is wrong in
35,342 of the 217,792 feasible cases of the first row of the table above, not
in all). A last paragraph says how to have a variable accepted: declare it in
the first call, with coefficient 0 in an objective if nothing else mentions
it, and give it its domain there.

The owner's four caveats are in the section: a variable missing from a value
map is 0 and the transforms are undone in the order of the list (step 3), the
result is restricted to the original variables (step 3), and the variable the
problem never had (the last paragraph, with the finding above).

The changelog bullet says what breaks, as the reviewer measured it: positional
uses need two more arguments or patterns; a record construction without the
two fields still compiles, with a warning, and leaves them undefined; and
`Linear.Simplex.Types` exports two new names, which can clash with a caller's
own.

`scripts/readme_check.py` copies the function and the example out of the
changed README into a module; ghci type-checks it and runs it
(`readme-h4.out`): the example prints what the README says, the function gives
`x1 = 2` for `Min x1` over `x1 >= 2`, `x1 <= 5`, and calls `error` for
`Max x1 + x2`.

````diff
--- h3/README.md
+++ h4/README.md
@@ -82,6 +82,8 @@
 data SimplexResult = SimplexResult
   { feasibleSystem :: Maybe FeasibleSystem
   , objectiveResults :: [ObjectiveResult]
+  , transforms :: [VarTransform]
+  , originalVars :: Set Var
   }
 
 data ObjectiveResult = ObjectiveResult
@@ -102,6 +104,12 @@
 non-negative problem, while each `Optimal.varValMap` is postprocessed back into
 the original variable space.
 
+The last two fields relate the two. `transforms` is the list of transformations
+that were applied, and `originalVars` is the set of variables of the problem as
+given (`collectAllVars` of the objectives and the constraints). Both are filled
+in for an infeasible problem too. They are what is needed to optimize a further
+objective over the feasible system: see "Optimizing A Further Objective".
+
 `computeObjective` can be used to evaluate an objective against an optimal
 variable map:
 
@@ -166,9 +174,78 @@
 
 The objective must be in the variables of the feasible system. The
 `feasibleSystem` of a `SimplexResult` is in the transformed variables, so an
-objective in your own variables is only valid for it when no variable was
-shifted, split or fixed.
+objective in your own variables has to be transformed first: see the next
+section.
 
+## Optimizing A Further Objective
+
+After `twoPhaseSimplex` has returned, another objective can be optimized over
+the same constraints without solving again. The feasible system of the result
+is in the transformed variables, so the objective is transformed first and the
+outcome is mapped back:
+
+```haskell
+optimizeFurther ::
+  (MonadLogger m) =>
+  SimplexResult ->
+  ObjectiveFunction ->
+  m (Maybe OptimisationOutcome)
+optimizeFurther (SimplexResult mFeasibleSystem _ transforms originalVars) furtherObjective
+  | not (Map.keysSet (objective furtherObjective) `Set.isSubsetOf` originalVars) =
+      error "optimizeFurther: the objective mentions a variable the problem never had"
+  | otherwise =
+      for mFeasibleSystem $ \feasibleSystem -> do
+        let transformedObjective = foldr applyTransformToObjective furtherObjective transforms
+        outcome <- optimizeFeasibleSystem transformedObjective feasibleSystem
+        pure (postprocess originalVars transforms outcome)
+```
+
+(`for` is from `Data.Traversable`, and `Map` and `Set` are `Data.Map` and
+`Data.Set`; `objective` is exported by `Linear.Simplex.Types` and the other
+functions by `Linear.Simplex.Solver.TwoPhase`.) After the check on the
+objective's variables, which is explained below, the steps are:
+
+1. Apply every transform to the objective with `applyTransformToObjective`, by
+   a `foldr` over the list. This is the order in which `twoPhaseSimplex`
+   applies them.
+2. Call `optimizeFeasibleSystem` with the transformed objective.
+3. Call `postprocess` with the two stored values. For an `Optimal` outcome it
+   undoes the transforms on the variable map, in the order of the list, and
+   then keeps the original variables only. In the map it is given, a variable
+   that is missing has the value 0.
+
+The result is `Nothing` when the problem is infeasible. Otherwise it is the
+outcome that `twoPhaseSimplex` gives for the objective when it is passed in the
+same call as the others.
+
+That holds for a further objective that mentions only variables of the problem
+as given, and the first guard of the function is there to make sure of it. It
+calls `error` for an objective with a key outside `originalVars`; a key with
+coefficient 0 counts. Keep the check when you write the steps yourself. A
+variable that the problem never had has no transform, and without the check
+one of three things happens. When its id is used for nothing else, it is
+treated as a non-negative variable that is in no constraint, whatever the
+`VarDomainMap` says of it, and it is left out of the result. But the solver
+numbers its own variables from just above the largest id of the problem, so
+the id of a new variable is likely to be one of them. When it is the id of a
+slack, artificial or objective variable, `optimizeFeasibleSystem` calls
+`error`, unless the coefficient is 0. When it is the id of the fresh variable
+of a shifted or split variable, the answer can be wrong, and nothing reports
+it: for `x1 >= 2` and `x1 <= 5`, the three steps give the further objective
+`Max x1 + x2` an optimum at `x1 = 5`, where it is unbounded for a non-negative
+`x2`.
+
+A variable is part of the problem when any objective or constraint of the first
+call mentions it, even with coefficient 0. So a variable that a later objective
+will need can be declared in the first call: mention it there, with coefficient
+0 in an objective if nothing else mentions it, and give it its domain in the
+`VarDomainMap`. For `x1 >= 2` and `x1 <= 5` again, a first call with the
+objective `Max x1 + 0·x2` and the domain `0 <= x2 <= 4` makes `x2` an original
+variable, and the function then gives `Max x1 + x2` its optimum, `x1 = 5` and
+`x2 = 4`, as `twoPhaseSimplex` does for both objectives in one call. For a
+variable that the first call did not declare, call `twoPhaseSimplex` again with
+every objective.
+
 ## Example
 
 ```haskell
@@ -197,7 +274,7 @@
       allVars = collectAllVars [objective] constraints
       domainMap = VarDomainMap $ Map.fromSet (const nonNegative) allVars
 
-  SimplexResult feasibleSystem objectiveResults <-
+  SimplexResult feasibleSystem objectiveResults _ _ <-
     runStdoutLoggingT $
       filterLogger (\_ logLevel -> logLevel > LevelInfo) $
       twoPhaseSimplex domainMap [objective] constraints
--- h3/ChangeLog.md
+++ h4/ChangeLog.md
@@ -2,6 +2,7 @@
 
 ## Unreleased changes
 
+- Breaking change: `SimplexResult` has two more fields, `transforms :: [VarTransform]` and `originalVars :: Set Var`: the variable transforms that `twoPhaseSimplex` applied, as `preprocess` returns them, and the variables of the problem as given (`collectAllVars` of the objectives and the constraints). `twoPhaseSimplex` computed both and dropped them when it returned. The `feasibleSystem` of the result is in the transformed variables, so without them a caller could not optimise a further objective over it: an objective in the caller's variables could be answered wrongly when a variable was shifted, split or fixed (for a free `x1` and `x1 <= 5`, `Max x1` came back unbounded). With them the objective can be transformed with `applyTransformToObjective`, optimised with `optimizeFeasibleSystem` and the outcome mapped back with `postprocess`; the README has the recipe and its limits, and the outcome is the one `twoPhaseSimplex` gives for the objective when it is passed in the same call. Both fields are filled in for an infeasible problem too. Code that builds or matches a `SimplexResult` positionally has to give two more arguments or patterns. One built with record syntax without the two fields still compiles, with a `-Wmissing-fields` warning, and those fields are then undefined. `Linear.Simplex.Types` exports two new names, `transforms` and `originalVars`: a module that imports it unqualified and defines either name at top level no longer compiles where it uses the name, and a local binding of either name is reported by `-Wname-shadowing` unless `NamedFieldPuns` or `RecordWildCards` is on. Code that reads the existing fields by name is unaffected. The `Show` and `Read` forms of a `SimplexResult` hold the two fields. No answer of `twoPhaseSimplex` changes.
 - Breaking change for direct callers of `optimizeFeasibleSystem`: it calls `error` when the objective has a nonzero coefficient on a variable id that the feasible system uses for a slack, artificial or objective variable, where it could answer wrongly. This happens when a variable of the objective is in no constraint and the feasible system comes from `findFeasibleSolution`, which cannot keep its fresh ids off an objective it never sees: `Max x2` over `x1 <= 5` came back optimal where the truth is unbounded. Build the feasible system with `findFeasibleSolutionReserving`, passing the objectives' variables, as `twoPhaseSimplex` does. A key with coefficient 0 is accepted whatever its id, since such a term does not change the objective: `Max 1·x1 + 0·x2` over `x1 <= 5` answers `x1 = 5` as before. An objective variable that is in no constraint and is none of those ids is still accepted, as a free non-negative variable. `twoPhaseSimplex` is unchanged. The README now documents `findFeasibleSolutionReserving` and says when to use it.
 - Breaking change for direct callers of `optimizeFeasibleSystem`: the `Optimal` variable map no longer holds the solver's objective row. The map used to carry one extra entry, keyed by the feasible system's `objectiveVar`, with the objective value (sign-restored for a minimisation). It now holds variable values only; `computeObjective` gives the objective value. `twoPhaseSimplex` is unchanged, since `postprocess` already dropped the entry. The entry is what turned a clash of variable ids into a wrong variable value in the bug fixed in #46.
 - Call `error` when the pivoting of phase one reports an unbounded objective: `findFeasibleSolution` used to log "could not pivot" and return `Nothing`, which `twoPhaseSimplex` reports as infeasible. The phase-one objective is minus a sum of non-negative artificial variables, so it is at most zero and the branch cannot be reached. It now fails like the neighbouring impossible branches, instead of answering "infeasible" for a state that would mean a bug in the solver. The neighbouring impossible branch on the same result, "Objective RHS is positive after pivoting", now ends in its `error` too: the `error` was a statement inside an `unless`, followed by more statements, and a lazy monad such as `NoLoggingT Identity` skips an `error` in that position and answers "infeasible". No answer changes on any input.
````

### Commit message

```
feat(simplex)!: return the transforms and the original variables in SimplexResult

- SimplexResult gains transforms and originalVars, the two values postprocess
  takes; twoPhaseSimplex fills them in, for an infeasible problem too
- Add tests that the fields are what preprocess and collectAllVars give, and
  that a further objective optimised with them gets the outcome twoPhaseSimplex
  gives for it, over problems with each kind of transform
- Document the recipe for a further objective in the README, and its limits

BREAKING CHANGE: SimplexResult has two more fields, and Linear.Simplex.Types
exports their selectors, transforms and originalVars. Code that builds or
matches a SimplexResult positionally has to give them.
```

---

## Lean: `mirror/transforms-in-result`

Two commits. The whole edit is `scripts/lean_c4.py <worktree> <stage>`, in
this order:

| Commit | Stages |
|---|---|
| 1, the mirror | `core`; record the five `.out` files at `<H4>` and run the two generators; `docs1 <H4>` (with the real hash in place of `<H4>`) |
| 2, the theorems | `recipe`; `docs2`; record `axioms-further.out` |

`l4a.diff` and `l4.diff` are the two edits to `Linear/` as diffs, each against
the state before it. Both states were built in scratch from `24cdc5d`
(`rebuild.log`):

```
l3: built, 0 lines with warning or error; 2 builds completed: Build completed successfully (64 jobs). Build completed successfully (76 jobs). 
l4a: built, 0 lines with warning or error; 2 builds completed: Build completed successfully (64 jobs). Build completed successfully (76 jobs). 
l4: built, 0 lines with warning or error; 2 builds completed: Build completed successfully (66 jobs). Build completed successfully (78 jobs). 
```

## Lean, commit 1: the mirror

### Code edit: the type and the solver

`Types.lean` imports `Std.Data.TreeSet`, and `SimplexResult` moves below
`VarTransform`, which it now mentions. `twoPhaseSimplex` fills the fields in at
its two results. Its doc comment gives the three steps with their condition,
as the Haskell's does.

```diff
diff -ruN l3/Linear/Simplex/Types.lean l4a/Linear/Simplex/Types.lean
--- l3/Linear/Simplex/Types.lean
+++ l4a/Linear/Simplex/Types.lean
@@ -1,4 +1,5 @@
 import Std.Data.TreeMap
+import Std.Data.TreeSet
 
 /-!
 # Types
@@ -82,14 +83,6 @@
   outcome : OptimisationOutcome
   deriving Repr
 
-/-- Complete result of the two-phase simplex method. -/
-structure SimplexResult where
-  /-- The feasible system (`none` if infeasible). -/
-  feasibleSystem : Option FeasibleSystem
-  /-- Results for each objective (empty if infeasible). -/
-  objectiveResults : List ObjectiveResult
-  deriving Repr
-
 /-- A variable's bounds. `none` means no bound on that side. -/
 structure VarDomain where
   lowerBound : Option SimplexNum
@@ -117,6 +110,24 @@
   | split (originalVar posVar negVar : Var)
   /-- `var = value`. -/
   | fix (var : Var) (value : SimplexNum)
+  deriving Repr
+
+/-- Complete result of the two-phase simplex method: feasibility, the results
+for all requested objectives, and the two values that relate the feasible
+system to the problem as given. It is declared after `VarTransform`, which it
+mentions; the Haskell declares it after `ObjectiveResult`. -/
+structure SimplexResult where
+  /-- The feasible system (`none` if infeasible). It is in the transformed
+  variables, see `transforms`. -/
+  feasibleSystem : Option FeasibleSystem
+  /-- Results for each objective (empty if infeasible). -/
+  objectiveResults : List ObjectiveResult
+  /-- The variable transforms applied before solving, as `preprocess` returns
+  them. Present whether or not the problem is feasible. -/
+  transforms : List VarTransform
+  /-- The variables of the problem as given: `collectAllVars` of the objectives
+  and the constraints. Present whether or not the problem is feasible. -/
+  originalVars : Std.TreeSet Var
   deriving Repr
 
 /-- Why the solver gave no answer. The Haskell has no such type: `outOfFuel`
diff -ruN l3/Linear/Simplex/Solver/TwoPhase.lean l4a/Linear/Simplex/Solver/TwoPhase.lean
--- l3/Linear/Simplex/Solver/TwoPhase.lean
+++ l4a/Linear/Simplex/Solver/TwoPhase.lean
@@ -705,12 +705,18 @@
 Variables not in the `VarDomainMap` are unbounded. The necessary
 transformations are applied before solving and unapplied after.
 
-The result holds the feasible system (`none` if infeasible) and the result for
-each objective function (empty if infeasible). -/
+The result holds the feasible system (`none` if infeasible), the result for
+each objective function (empty if infeasible), and the transforms that were
+applied with the variables of the system as given. With these two, a further
+objective can be optimised over the feasible system: apply the transforms to it
+with `applyTransformToObjective`, call `optimizeFeasibleSystem`, and map the
+outcome back with `postprocess`. The further objective may mention only
+variables of `originalVars`: with any other variable the answer can be wrong. -/
 def twoPhaseSimplex (fuel : Nat) (domainMap : VarDomainMap) (objFunctions : List ObjectiveFunction)
     (constraints : List PolyConstraint) : Except SolverError SimplexResult := do
   -- The original variables are needed both to generate the transforms and to
-  -- filter the results afterwards.
+  -- filter the results afterwards. They are returned in the result with the
+  -- transforms, for a caller who optimises a further objective.
   let originalVars := collectAllVars objFunctions constraints
   let (transformedObjs, transformedConstraints, transforms) :=
     preprocess originalVars objFunctions domainMap constraints
@@ -729,12 +735,21 @@
   let mFeasibleSystem ←
     findFeasibleSolutionReserving fuel (objectiveVars ∪ fixedVars) transformedConstraints
   match mFeasibleSystem with
-  | none => pure { feasibleSystem := none, objectiveResults := [] }
+  | none =>
+    pure
+      { feasibleSystem := none
+        objectiveResults := []
+        transforms := transforms
+        originalVars := originalVars }
   | some feasibleSystem =>
     let objResults ←
       optimizeAllObjectives fuel originalVars transforms feasibleSystem
         (objFunctions.zip transformedObjs)
-    pure { feasibleSystem := some feasibleSystem, objectiveResults := objResults }
+    pure
+      { feasibleSystem := some feasibleSystem
+        objectiveResults := objResults
+        transforms := transforms
+        originalVars := originalVars }
 
 /-- `twoPhaseSimplex` as a `Solver`: an error, whether out of fuel or an
 "impossible" state, is "no answer". -/
```

### The specification-side files: approved by the orchestrator, reported to the owner

`Spec.lean` mentions `SimplexResult` as a type and through `feasibleSystem`
and `objectiveResults` only, and `SpecTermination.lean` as a type only. Both
build unchanged and are byte for byte the files of `24cdc5d`.

`SpecSanity.lean` and `SpecTerminationSanity.lean` build results with the
anonymous constructor `⟨…, …⟩`, which takes every field. Lean rejects each of
them as it stands ("Insufficient number of fields for `⟨...⟩` constructor:
Constructor `Linear.Simplex.SimplexResult.mk` has 4 explicit field, but only 2
were provided"). Default values on the two new fields do not help: the
anonymous constructor ignores them (tried, `lean/exp/Anon.lean`), and the
Haskell type has none. So each such result gains `[]` and `∅`: the wrong
solvers of the sanity files return the same wrong answers, with no transforms
and no variables. No statement about `Sound`, `Terminates`, `FuelMonotone` or
`Correct` changes its meaning, and no proof changes.

There are twelve constructions. The lines are, in `SpecSanity.lean` of
`24cdc5d`: 122 and 124 (`not_sound_alwaysInfeasible`), 131
(`not_sound_alwaysUnbounded`), 141 (`not_sound_noResults`), 171
(`junkSolver`), 176 (the `example`), 182 (`junkSolver_eq_some`). In
`SpecTerminationSanity.lean`: 89 (twice,
`terminates_and_monotone_alwaysInfeasible`), 93
(`not_correct_alwaysInfeasible`), 361 (`toy`), 363 (`toy_terminates`). Six of
the edited lines are re-broken to stay within 100 columns.

```diff
diff -ruN l3/Linear/Simplex/SpecSanity.lean l4a/Linear/Simplex/SpecSanity.lean
--- l3/Linear/Simplex/SpecSanity.lean
+++ l4a/Linear/Simplex/SpecSanity.lean
@@ -119,16 +119,17 @@
   · simp at hc
 
 /-- A solver that always answers "infeasible" is not sound. -/
-theorem not_sound_alwaysInfeasible : ¬ Sound (fun _ _ _ => some ⟨none, []⟩) := by
+theorem not_sound_alwaysInfeasible : ¬ Sound (fun _ _ _ => some ⟨none, [], [], ∅⟩) := by
   intro h
-  exact h.infeasible emptyDomains [] [] ⟨none, []⟩ rfl rfl (fun _ => 0)
+  exact h.infeasible emptyDomains [] [] ⟨none, [], [], ∅⟩ rfl rfl (fun _ => 0)
     (feasible_trivial [] _ (by simp))
 
 def anySystem : FeasibleSystem := ⟨∅, [], [], 0⟩
 
 /-- A solver that always answers "unbounded" is not sound. -/
 theorem not_sound_alwaysUnbounded :
-    ¬ Sound (fun _ objs _ => some ⟨some anySystem, objs.map (⟨·, .unbounded⟩)⟩) := by
+    ¬ Sound
+      (fun _ objs _ => some ⟨some anySystem, objs.map (⟨·, .unbounded⟩), [], ∅⟩) := by
   intro h
   have hu := h.unbounded emptyDomains [.max ∅] [] _ rfl ⟨.max ∅, .unbounded⟩ (by simp) rfl
   obtain ⟨y, _, hb⟩ := hu 0
@@ -138,7 +139,7 @@
   exact Rat.lt_irrefl hb
 
 /-- A solver that answers "feasible" but skips the objectives is not sound. -/
-theorem not_sound_noResults : ¬ Sound (fun _ _ _ => some ⟨some anySystem, []⟩) := by
+theorem not_sound_noResults : ¬ Sound (fun _ _ _ => some ⟨some anySystem, [], [], ∅⟩) := by
   intro h
   have := h.objectives emptyDomains [.max ∅] [] _ rfl rfl
   simp at this
@@ -168,18 +169,21 @@
 def junkSolver : Solver := fun _ objs constraints =>
   match objs, constraints with
   | [.max o], [] =>
-    if o.isEmpty then some ⟨some junkSystem, [⟨.max o, .optimal junkMap⟩]⟩ else none
+    if o.isEmpty then
+      some ⟨some junkSystem, [⟨.max o, .optimal junkMap⟩], [], ∅⟩
+    else none
   | _, _ => none
 
 /-- What the junk solver says for "maximise nothing, subject to nothing". -/
 example :
-    junkSolver ⟨∅⟩ [.max ∅] [] = some ⟨some junkSystem, [⟨.max ∅, .optimal junkMap⟩]⟩ := rfl
+    junkSolver ⟨∅⟩ [.max ∅] []
+      = some ⟨some junkSystem, [⟨.max ∅, .optimal junkMap⟩], [], ∅⟩ := rfl
 
 theorem junkSolver_eq_some {domainMap : VarDomainMap} {objs : List ObjectiveFunction}
     {constraints : List PolyConstraint} {result : SimplexResult}
     (h : junkSolver domainMap objs constraints = some result) :
     ∃ o : VarLitMapSum, o.isEmpty ∧ objs = [.max o] ∧ constraints = [] ∧
-      result = ⟨some junkSystem, [⟨.max o, .optimal junkMap⟩]⟩ := by
+      result = ⟨some junkSystem, [⟨.max o, .optimal junkMap⟩], [], ∅⟩ := by
   unfold junkSolver at h
   split at h
   · split at h
diff -ruN l3/Linear/Simplex/SpecTerminationSanity.lean l4a/Linear/Simplex/SpecTerminationSanity.lean
--- l3/Linear/Simplex/SpecTerminationSanity.lean
+++ l4a/Linear/Simplex/SpecTerminationSanity.lean
@@ -86,11 +86,13 @@
 /-- A solver that always answers "infeasible" at once terminates and is
 monotone. Only `sound` rejects it. -/
 theorem terminates_and_monotone_alwaysInfeasible :
-    Terminates (fun _ _ _ _ => some ⟨none, []⟩) ∧ FuelMonotone (fun _ _ _ _ => some ⟨none, []⟩) :=
+    Terminates (fun _ _ _ _ => some ⟨none, [], [], ∅⟩) ∧
+      FuelMonotone (fun _ _ _ _ => some ⟨none, [], [], ∅⟩) :=
   ⟨fun _ _ _ => ⟨0, _, rfl⟩, fun _ _ _ _ _ _ h _ => h⟩
 
 /-- So the solver that always answers "infeasible" is not `Correct`. -/
-theorem not_correct_alwaysInfeasible : ¬ Correct (fun _ _ _ _ => some ⟨none, []⟩) :=
+theorem not_correct_alwaysInfeasible :
+    ¬ Correct (fun _ _ _ _ => some ⟨none, [], [], ∅⟩) :=
   fun h => SpecSanity.not_sound_alwaysInfeasible (h.sound 0)
 
 /-! ## What a correct solver can be turned into without losing correctness
@@ -358,9 +360,10 @@
 sound; the point is only that the searches compute). -/
 
 /-- Needs fuel 3, then answers "infeasible". -/
-def toy : FueledSolver := fun fuel _ _ _ => if fuel < 3 then none else some ⟨none, []⟩
+def toy : FueledSolver :=
+  fun fuel _ _ _ => if fuel < 3 then none else some ⟨none, [], [], ∅⟩
 
-theorem toy_terminates : Terminates toy := fun _ _ _ => ⟨3, ⟨none, []⟩, rfl⟩
+theorem toy_terminates : Terminates toy := fun _ _ _ => ⟨3, ⟨none, [], [], ∅⟩, rfl⟩
 
 theorem toy_monotone : FuelMonotone toy := by
   intro d o c fuel fuel' result hr hle
```

Not changed: `Sound` in `Spec.lean` says nothing about the two new fields, as
it says nothing about the contents of `feasibleSystem`. Its doc comment lists
what is not claimed and names `feasibleSystem` only. It is left as it is (the
orchestrator's decision 2).

### Statement changes

Kernel-level inventory of the difference between `24cdc5d` and the first
commit (`invdiff-l3-l4a.out`; a theorem is listed when the hash of its
statement changes, a definition when its type or its value does):

```
removed: 0 (0 generated auxiliaries not shown)
added: 2 (0 generated auxiliaries not shown)
  def      Linear.Simplex.SimplexResult.originalVars   [Linear.Simplex.Types]
  def      Linear.Simplex.SimplexResult.transforms   [Linear.Simplex.Types]
changed: 24 (11 generated auxiliaries not shown)
  constructor Linear.Simplex.SimplexResult.mk   [Linear.Simplex.Types]  statement
  def      Linear.Simplex.SpecSanity.junkSolver   [Linear.Simplex.SpecSanity]  value
  theorem  Linear.Simplex.SpecSanity.junkSolver_eq_some   [Linear.Simplex.SpecSanity]  statement
  theorem  Linear.Simplex.SpecSanity.not_sound_alwaysInfeasible   [Linear.Simplex.SpecSanity]  statement
  theorem  Linear.Simplex.SpecSanity.not_sound_alwaysUnbounded   [Linear.Simplex.SpecSanity]  statement
  theorem  Linear.Simplex.SpecSanity.not_sound_noResults   [Linear.Simplex.SpecSanity]  statement
  theorem  Linear.Simplex.SpecTerminationSanity.not_correct_alwaysInfeasible   [Linear.Simplex.SpecTerminationSanity]  statement
  theorem  Linear.Simplex.SpecTerminationSanity.terminates_and_monotone_alwaysInfeasible   [Linear.Simplex.SpecTerminationSanity]  statement
  def      Linear.Simplex.SpecTerminationSanity.toy   [Linear.Simplex.SpecTerminationSanity]  value
  theorem  Linear.Simplex.exists_reserved_twoPhaseSimplex_iff   [Linear.Simplex.Proofs.Sound]  statement
  def      Linear.Simplex.instReprSimplexResult.repr   [Linear.Simplex.Types]  value
  def      Linear.Simplex.twoPhaseSimplex   [Linear.Simplex.Solver.TwoPhase]  value
  theorem  Linear.Simplex.twoPhaseSimplex_eq_ok_cases   [Linear.Simplex.Proofs.Sound]  statement
```

None of `solve_sound`, `solve_correct`, `twoPhaseSimplexTotal_sound`,
`twoPhaseSimplexTotal_agrees`, `exists_fuel_twoPhaseSimplex_eq_ok`,
`twoPhaseSimplex_error` is listed, and the output of
`docs/process/proof-total/Axioms.lean` is identical to the recorded
`axioms.out` (`checks-l4a.out`).

Two theorems of `Proofs/Sound.lean` change, because they spell out the result
of a run. Each result in them gains the two fields. Their proofs do not
change: `rfl` and `pure_eq_ok` close the same goals. Each doc comment gains
one sentence (`lean_c4.py docs1`).

```diff
diff -ruN l3/Linear/Simplex/Proofs/Sound.lean l4a/Linear/Simplex/Proofs/Sound.lean
--- l3/Linear/Simplex/Proofs/Sound.lean
+++ l4a/Linear/Simplex/Proofs/Sound.lean
@@ -144,7 +144,8 @@
 /-- **`twoPhaseSimplex`, taken apart.** With the three results of `preprocess`
 named, a run answers in exactly two ways: phase one says "infeasible", or
 phase one gives a feasible system and every objective pair is optimised over
-it. A run fails exactly when phase one fails or the optimisation of the
+it. Either way the result holds the transforms and the variables of the
+problem. A run fails exactly when phase one fails or the optimisation of the
 objective pairs does. The set of reserved ids is fixed by the problem before
 the fuel is chosen, and it holds every key of every transformed objective.
 This is the only place outside `Proofs/Fuel.lean` where `twoPhaseSimplex` is
@@ -155,10 +156,18 @@
       (∀ (fuel : Nat) (result : SimplexResult),
         twoPhaseSimplex fuel dm objs cs = .ok result ↔
           (findFeasibleSolutionReserving fuel reserved tCs = .ok none ∧
-            result = { feasibleSystem := none, objectiveResults := [] }) ∨
+            result =
+              { feasibleSystem := none
+                objectiveResults := []
+                transforms := ts
+                originalVars := collectAllVars objs cs }) ∨
           ∃ fs rs, findFeasibleSolutionReserving fuel reserved tCs = .ok (some fs) ∧
             optimizeAllObjectives fuel (collectAllVars objs cs) ts fs (objs.zip tObjs) = .ok rs ∧
-            result = { feasibleSystem := some fs, objectiveResults := rs }) ∧
+            result =
+              { feasibleSystem := some fs
+                objectiveResults := rs
+                transforms := ts
+                originalVars := collectAllVars objs cs }) ∧
       ∀ (fuel : Nat) (err : SolverError),
         twoPhaseSimplex fuel dm objs cs = .error err ↔
           findFeasibleSolutionReserving fuel reserved tCs = .error err ∨
@@ -269,16 +278,25 @@
 
 /-- **A run that answers**, with what phase one says about its answer: either
 "infeasible", or a feasible system that represents the transformed
-constraints, and the results of optimising every objective pair over it. -/
+constraints, and the results of optimising every objective pair over it. In
+both cases the result holds the transforms and the variables of the problem. -/
 theorem twoPhaseSimplex_eq_ok_cases (h : twoPhaseSimplex fuel dm objs cs = .ok result) :
     ∃ tObjs tCs ts reserved,
       preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts) ∧
       (∀ o ∈ tObjs, ∀ v, v ∈ o.objective → v ∈ reserved) ∧
       ((findFeasibleSolutionReserving fuel reserved tCs = .ok none ∧
-          result = { feasibleSystem := none, objectiveResults := [] }) ∨
+          result =
+            { feasibleSystem := none
+              objectiveResults := []
+              transforms := ts
+              originalVars := collectAllVars objs cs }) ∨
         ∃ fs rs, fs.Represents reserved tCs ∧
           optimizeAllObjectives fuel (collectAllVars objs cs) ts fs (objs.zip tObjs) = .ok rs ∧
-          result = { feasibleSystem := some fs, objectiveResults := rs }) := by
+          result =
+            { feasibleSystem := some fs
+              objectiveResults := rs
+              transforms := ts
+              originalVars := collectAllVars objs cs }) := by
   obtain ⟨⟨tObjs, tCs, ts⟩, hpre⟩ :
       ∃ p, preprocess (collectAllVars objs cs) objs dm cs = p := ⟨_, rfl⟩
   obtain ⟨reserved, hres, hiff, -⟩ := exists_reserved_twoPhaseSimplex_iff hpre
```

Everything else compiles as it is: `Proofs/Fuel.lean`
(`twoPhaseSimplex_refines` follows the `do` block and does not look at the
result), `Proofs/Termination.lean` and `Solver/Total.lean` (they use the error
half of `exists_reserved_twoPhaseSimplex_iff` and the field theorems), and the
six theorems named after the fields of `Sound`, which take the two lemmas apart
with patterns that do not name the fields.

### Tests

`Test/Support.lean`: in the list of `deriving instance BEq`, `VarTransform`
moves before `SimplexResult`, which now holds a list of it. `gen_tests.py`:
the rendering of a `SimplexResult` gains the two fields (`VarTransform` and
the set of variables were rendered already, for the results of `preprocess`
and `collectAllVars`).

```diff
--- l3/Test/Support.lean
+++ l4a/Test/Support.lean
@@ -18,8 +18,8 @@
 
 deriving instance BEq for
   PolyConstraint, ObjectiveFunction, TableauRow, DictValue, FeasibleSystem,
-  OptimisationOutcome, ObjectiveResult, SimplexResult, VarDomain, VarDomainMap,
-  VarTransform, SolverError, RelationSummary
+  OptimisationOutcome, ObjectiveResult, VarDomain, VarDomainMap, VarTransform,
+  SimplexResult, SolverError, RelationSummary
 
 end Linear.Simplex
 
--- l3/docs/process/port-two-phase/haskell-expected/gen_tests.py
+++ l4a/docs/process/port-two-phase/haskell-expected/gen_tests.py
@@ -471,6 +471,8 @@
             [
                 ("feasibleSystem", render(fields["feasibleSystem"], M(FEASIBLE))),
                 ("objectiveResults", render(fields["objectiveResults"], L(OBJECTIVE_RESULT))),
+                ("transforms", render(fields["transforms"], L(TRANSFORM))),
+                ("originalVars", render(fields["originalVars"], VAR_SET)),
             ]
         )
     if type_ == TRANSFORM:
```

Then, from the Haskell worktree at `<H4>`, with `$D` the directory
`docs/process/port-two-phase/haskell-expected` of the Lean worktree:

```
for s in solver functions fuel gaps errors; do
  nix develop -c cabal repl -v0 lib:simplex-method < $D/$s.ghci > $D/$s.out
done
```

and in the Lean worktree `python3 $D/gen_tests.py` and
`python3 docs/process/proof-total/gen_total_tests.py`. The `.ghci` scripts are
not edited. Expected, as found in scratch (`checks-l4a.out`,
`l4a-tests.diff`):

```
CHANGED from l3: solver.out (122 lines)
unchanged from l3: functions.out
CHANGED from l3: fuel.out (5 lines)
unchanged from l3: gaps.out
unchanged from l3: errors.out
TwoPhase.lean matches: 317 blocks, 343 guards
Test/Total.lean: 20 guards, identical to the generator's output
guards: 343 Test/TwoPhase.lean, 77 Test/Util.lean, 20 Test/Total.lean
guards with the two fields in the expected value: 137 in Test/TwoPhase.lean, 20 in Test/Total.lean
random: 600 systems, 0 errors from Lean, lean exit 0
```

- `solver.out`: the 122 result lines of `twoPhaseSimplex` each gain
  `, transforms = […], originalVars = fromList […]`. `fuel.out`: the same for
  its 5 results of `twoPhaseSimplex`. `functions.out`, `gaps.out` and
  `errors.out` do not change. (Before the change, the scripts run on
  `bb587b1` print exactly the `.out` files of `24cdc5d`: `rebuild.log`.)
- `Test/TwoPhase.lean`: still 317 blocks and **343 guards**; the 137 guards of
  `twoPhaseSimplex` change, each by gaining the two fields in its expected
  value. `Test/Total.lean`: all **20 guards** change the same way. No guard is
  added or removed; `Test/Util.lean` has its 77.
- The first changed guard, as a sample of the form:

```diff
--- l3/Test/TwoPhase.lean
+++ l4a/Test/TwoPhase.lean
@@ -61,7 +61,13 @@
                                , { objectiveFunction := .min (varLitMap [(5, -1)])
                                    outcome := .optimal (varLitMap [(2, 1), (4, 1), (5, 1)]) }
                                , { objectiveFunction := .min (varLitMap [(5, 1)])
-                                   outcome := .optimal (varLitMap []) } ] }
+                                   outcome := .optimal (varLitMap []) } ]
+           transforms := [ .addUpperBound 1 10
+                         , .addUpperBound 2 10
+                         , .addUpperBound 3 10
+                         , .addUpperBound 4 10
+                         , .addUpperBound 5 10 ]
+           originalVars := varSet [1, 2, 3, 4, 5] }
 
 -- bland-2a (`solver.ghci`): the cycling LP through the separate phases (spec 124): phase one
 #guard
```

The 600 random systems of `random.ghci`, run on the changed Haskell and
compared by the changed Lean as the `haskell-expected` README describes: no
error from Lean (`random-l4a.out`). The comparison is of the whole
`SimplexResult`, so it now covers the two fields on all 600.

The generator's mutation check (`gen_tests.py --mutate`) changes the first
number of each expected value, which for a feasible result is in
`feasibleSystem`. That the guards compare the two new fields was checked by
the reviewer, who changed only `originalVars`, then only `transforms`, in
every regenerated guard: 137 + 20 errors each time (`review-scratch/`,
`MutVars*`, `MutTransforms*`).

### README and comments

`lean_c4.py docs1 <H4>` makes these edits; `l4a-docs.diff` shows the README's.

- First section: the mirrored commit becomes `<H4>` and the branch
  `feat/transforms-in-result`; `docs/process/transforms-in-result/` joins
  `docs/process/followups/` as a place where the later changes are recorded.
- "Using it": the guard shown is the guard `simple-1` of `Test/Total.lean`,
  copied again from the regenerated file (it gains `transforms := []` and
  `originalVars := varSet [1]`); a new bullet says what the two fields are;
  `varSet` joins the helpers named.
- "What is not proved": the bullet on the contents of `feasibleSystem` says
  that `Sound` claims nothing about the two fields either.
- "What you have to trust": the types are built on `Rat`, `Std.TreeMap` and
  `Std.TreeSet`.
- The counts of "Agreement with the Haskell library" do not change: 420
  guards, 394 recorded runs, 20 guards in `Test/Total.lean`.
- `Types.lean` and `Solver/TwoPhase.lean`: the doc comments in the diff above
  (`core`). `Proofs/Sound.lean`: the two sentences in the diff above.
- `Solver/Total.lean`, module doc, "What is not proved": "anything about the
  contents of `feasibleSystem` beyond `none`/`some`" stays true and the file
  is not edited.

In the scratch diff `<H4>` appears as itself, because the Haskell commit does
not exist; on the branch the README must hold the hash.

````diff
--- l3/README.md
+++ l4a/README.md
@@ -5,14 +5,15 @@
 gives one.
 
 The solver mirrors the Haskell library `simplex-method` as it is at commit
-`dc67b06` of https://github.com/rasheedja/simplex-method (branch
-`fix/reject-clashing-objective`, not yet merged when this was written). It
+`<H4>` of https://github.com/rasheedja/simplex-method (branch
+`feat/transforms-in-result`, not yet merged when this was written). It
 was ported from commit `2da3c6f` (pull request #46); changes made to the
 Haskell solver since then are made here too, and `docs/process/followups/`
-records them. It ports the modules `Linear.Simplex.Types`,
-`Linear.Simplex.Util` and `Linear.Simplex.Solver.TwoPhase`, function for
-function, without the logging. The fourth module, the pretty-printer
-`Linear.Simplex.Prettify`, is not ported.
+and `docs/process/transforms-in-result/` record them. It ports the modules
+`Linear.Simplex.Types`, `Linear.Simplex.Util` and
+`Linear.Simplex.Solver.TwoPhase`, function for function, without the logging.
+The fourth module, the pretty-printer `Linear.Simplex.Prettify`, is not
+ported.
 
 The proofs are about the Lean code. That the Lean code behaves like the
 Haskell is tested, not proved; see "Agreement with the Haskell library".
@@ -39,7 +40,9 @@
                artificialVars := []
                objectiveVar := 3 }
            objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
-                                   outcome := .optimal (varLitMap [(1, 15)]) } ] }
+                                   outcome := .optimal (varLitMap [(1, 15)]) } ]
+           transforms := []
+           originalVars := varSet [1] }
 ```
 
 How to read it:
@@ -54,11 +57,14 @@
   absent from the point is 0.
 - `feasibleSystem` is `none` when the problem is infeasible. When it is
   `some`, its contents describe the solver's internal problem, not yours.
-- `varDomainMap`, `varLitMap` and `dict` are helpers of `Test/Support.lean`
-  that build the maps from lists. That file also derives the `BEq` instances
-  that `==` uses. They are not part of the library: to run this guard in a
-  file of your own, add `import Test.Support` and
-  `open Linear.Simplex Linear.Simplex.Test`.
+- `transforms` and `originalVars` relate that internal problem to yours: the
+  changes of variables the solver made (none here), and the variables your
+  problem mentions. Both are there for an infeasible problem too.
+- `varDomainMap`, `varLitMap`, `dict` and `varSet` are helpers of
+  `Test/Support.lean` that build the maps and the set from lists. That file
+  also derives the `BEq` instances that `==` uses. They are not part of the
+  library: to run this guard in a file of your own, add `import Test.Support`
+  and `open Linear.Simplex Linear.Simplex.Test`.
 
 With `import Linear` alone, write the maps with `Std.TreeMap.ofList` and give
 the type of the entries (a bare `[(1, 1)]` is read as pairs of `Nat`), and
@@ -147,8 +153,9 @@
   termination and says nothing about running time.
 - **Which optimal point.** When several points are optimal, nothing says
   which one is reported.
-- **The contents of `feasibleSystem`.** Nothing is claimed about it beyond
-  whether it is `none` or `some`.
+- **The contents of `feasibleSystem`.** `Sound` claims nothing about it beyond
+  whether it is `none` or `some`, and nothing about `transforms` and
+  `originalVars`.
 - **Agreement with the Haskell library.** It is tested; see the next section.
 
 ## Agreement with the Haskell library
@@ -198,7 +205,8 @@
 - `Linear/Simplex/Spec.lean` and `Linear/Simplex/SpecTermination.lean`, which
   say what the theorems mean;
 - `Linear/Simplex/Types.lean`, the types the specification is written with.
-  They are built on `Rat` and `Std.TreeMap` of Lean's standard library.
+  They are built on `Rat`, `Std.TreeMap` and `Std.TreeSet` of Lean's standard
+  library.
 
 And you have to trust:
 
````

### Commit message

With the hash in place of `<H4>`:

```
feat: mirror the transforms and the original variables in SimplexResult

- SimplexResult gains transforms and originalVars; twoPhaseSimplex fills them
  in. The results the two sanity files build gain the two fields
- No main theorem changes its statement; two lemmas of Proofs/Sound.lean that
  spell out the result of a run name the two fields
- Regenerate the 137 guards of twoPhaseSimplex and the 20 of the total solver
  from the Haskell at <H4>
```

## Lean, commit 2: the theorems about a further objective

### The new file

`Linear/Simplex/Proofs/FurtherObjective.lean`, imported by `Linear.lean` after
`Proofs/Sound.lean`. It is `scratch/new/FurtherObjective.lean`, to be copied
whole (289 lines, of which the module doc is 71). It changes no
existing statement and adds no definition. The inventory of the difference
between the two commits (`invdiff-l4a-l4.out`):

```
removed: 0 (0 generated auxiliaries not shown)
added: 13 (0 generated auxiliaries not shown)
  theorem  Linear.Simplex.collectAllVars_append_singleton_equiv   [Linear.Simplex.Proofs.FurtherObjective]
  theorem  Linear.Simplex.exists_of_further   [Linear.Simplex.Proofs.FurtherObjective]
  theorem  Linear.Simplex.feasible_append_singleton_iff   [Linear.Simplex.Proofs.FurtherObjective]
  theorem  Linear.Simplex.isOptimal_append_singleton_iff   [Linear.Simplex.Proofs.FurtherObjective]
  theorem  Linear.Simplex.isUnbounded_append_singleton_iff   [Linear.Simplex.Proofs.FurtherObjective]
  theorem  Linear.Simplex.mentions_append_singleton_iff   [Linear.Simplex.Proofs.FurtherObjective]
  theorem  Linear.Simplex.preprocess_append_singleton   [Linear.Simplex.Proofs.FurtherObjective]
  theorem  Linear.Simplex.restrictKeys_collectAllVars_append_singleton   [Linear.Simplex.Proofs.FurtherObjective]
  theorem  Linear.Simplex.twoPhaseSimplex_further_keys   [Linear.Simplex.Proofs.FurtherObjective]
  theorem  Linear.Simplex.twoPhaseSimplex_further_optimal   [Linear.Simplex.Proofs.FurtherObjective]
  theorem  Linear.Simplex.twoPhaseSimplex_further_optimal_and_keys   [Linear.Simplex.Proofs.FurtherObjective]
  theorem  Linear.Simplex.twoPhaseSimplex_further_unbounded   [Linear.Simplex.Proofs.FurtherObjective]
  theorem  Linear.Simplex.twoPhaseSimplex_transforms_originalVars   [Linear.Simplex.Proofs.FurtherObjective]
changed: 0 (0 generated auxiliaries not shown)
```

What the stored values are:

```lean
theorem twoPhaseSimplex_transforms_originalVars
    (h : twoPhaseSimplex fuel dm objs cs = .ok result) :
    result.transforms = (preprocess (collectAllVars objs cs) objs dm cs).2.2 ∧
      result.originalVars = collectAllVars objs cs
```

The three steps are sound:

```lean
theorem twoPhaseSimplex_further_optimal
    (h : twoPhaseSimplex fuel dm objs cs = .ok result) (hfs : result.feasibleSystem = some fs)
    (hobj : ∀ var, var ∈ obj.objective → var ∈ result.originalVars)
    (hrun : optimizeFeasibleSystem fuel'
      (result.transforms.foldr applyTransformToObjective obj) fs = .ok outcome)
    {m : VarLitMap}
    (hm : postprocess result.originalVars result.transforms outcome = .optimal m) :
    IsOptimal dm objs cs obj (assignmentOf m)

theorem twoPhaseSimplex_further_keys
    (h : twoPhaseSimplex fuel dm objs cs = .ok result) (hfs : result.feasibleSystem = some fs)
    (hobj : ∀ var, var ∈ obj.objective → var ∈ result.originalVars)
    (hrun : optimizeFeasibleSystem fuel'
      (result.transforms.foldr applyTransformToObjective obj) fs = .ok outcome)
    {m : VarLitMap}
    (hm : postprocess result.originalVars result.transforms outcome = .optimal m) :
    ∀ var ∈ m, Mentions objs cs var

theorem twoPhaseSimplex_further_unbounded
    (h : twoPhaseSimplex fuel dm objs cs = .ok result) (hfs : result.feasibleSystem = some fs)
    (hobj : ∀ var, var ∈ obj.objective → var ∈ result.originalVars)
    (hrun : optimizeFeasibleSystem fuel'
      (result.transforms.foldr applyTransformToObjective obj) fs = .ok outcome)
    (hu : postprocess result.originalVars result.transforms outcome = .unbounded) :
    IsUnbounded dm objs cs obj
```

`IsOptimal dm objs cs obj` and `IsUnbounded dm objs cs obj` are the
definitions of `Spec.lean` for the problem that was solved: the feasible
points are those of `objs` and `cs`, and the further objective is compared on
them. `fuel'`, the fuel of the further run, is independent of `fuel`. The
hypothesis `hobj` is the check of the Haskell README's function: every key of
the objective, coefficient 0 included, is in `originalVars`.

How it is proved, and why it was cheap. An objective whose variables are all
mentioned can be appended to the list of objectives without changing which
variables are mentioned. `collectAllVars` of the longer list is then a set
with the same members, and `preprocess` reads its set through `toList` and
`max?` only, which `Std` proves equal for two such sets
(`Std.TreeSet.Equiv.of_forall_mem_iff`, `Equiv.toList_eq`, `Equiv.max?_eq`).
So `preprocess` of the longer list returns the same transforms and
constraints, with the transform of the new objective at the end of the
transformed objectives. The feasible system of the run represents those same
constraints, so `optimizeFeasibleSystem_optimal` and `_unbounded` (which have
had no hypothesis on the objective since change 3) and the transport theorems
of `Proofs/Preprocess.lean` apply to the longer list as they are. Their
conclusions for the longer list are the conclusions for the list as given,
because the feasible points are the same. The supporting lemmas:

```lean
theorem mentions_append_singleton_iff
    (hobj : ∀ var, var ∈ obj.objective → Mentions objs cs var) (var : Var) :
    Mentions (objs ++ [obj]) cs var ↔ Mentions objs cs var

theorem feasible_append_singleton_iff
    (hobj : ∀ var, var ∈ obj.objective → Mentions objs cs var) (x : Assignment) :
    Feasible dm (objs ++ [obj]) cs x ↔ Feasible dm objs cs x

theorem isOptimal_append_singleton_iff
    (hobj : ∀ var, var ∈ obj.objective → Mentions objs cs var) (o : ObjectiveFunction)
    (x : Assignment) : IsOptimal dm (objs ++ [obj]) cs o x ↔ IsOptimal dm objs cs o x

theorem isUnbounded_append_singleton_iff
    (hobj : ∀ var, var ∈ obj.objective → Mentions objs cs var) (o : ObjectiveFunction) :
    IsUnbounded dm (objs ++ [obj]) cs o ↔ IsUnbounded dm objs cs o

theorem collectAllVars_append_singleton_equiv
    (hobj : ∀ var, var ∈ obj.objective → Mentions objs cs var) :
    (collectAllVars (objs ++ [obj]) cs).Equiv (collectAllVars objs cs)

theorem restrictKeys_collectAllVars_append_singleton
    (hobj : ∀ var, var ∈ obj.objective → Mentions objs cs var) (m : VarLitMap) :
    restrictKeys m (collectAllVars (objs ++ [obj]) cs)
      = restrictKeys m (collectAllVars objs cs)

theorem preprocess_append_singleton {tObjs : List ObjectiveFunction}
    {tCs : List PolyConstraint} {ts : List VarTransform}
    (hobj : ∀ var, var ∈ obj.objective → Mentions objs cs var)
    (hpre : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts)) :
    preprocess (collectAllVars (objs ++ [obj]) cs) (objs ++ [obj]) dm cs
      = (tObjs ++ [ts.foldr applyTransformToObjective obj], tCs, ts)

theorem exists_of_further (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    (hfs : result.feasibleSystem = some fs)
    (hobj : ∀ var, var ∈ obj.objective → var ∈ result.originalVars) :
    ∃ tObjs tCs ts reserved,
      (∀ var, var ∈ obj.objective → Mentions objs cs var) ∧
      preprocess (collectAllVars (objs ++ [obj]) cs) (objs ++ [obj]) dm cs
        = (tObjs ++ [ts.foldr applyTransformToObjective obj], tCs, ts) ∧
      fs.Represents reserved tCs ∧
      (obj, ts.foldr applyTransformToObjective obj)
        ∈ (objs ++ [obj]).zip (tObjs ++ [ts.foldr applyTransformToObjective obj]) ∧
      result.transforms = ts ∧ result.originalVars = collectAllVars objs cs

theorem twoPhaseSimplex_further_optimal_and_keys
    (h : twoPhaseSimplex fuel dm objs cs = .ok result) (hfs : result.feasibleSystem = some fs)
    (hobj : ∀ var, var ∈ obj.objective → var ∈ result.originalVars)
    (hrun : optimizeFeasibleSystem fuel'
      (result.transforms.foldr applyTransformToObjective obj) fs = .ok outcome)
    {m : VarLitMap}
    (hm : postprocess result.originalVars result.transforms outcome = .optimal m) :
    IsOptimal dm objs cs obj (assignmentOf m) ∧ ∀ var ∈ m, Mentions objs cs var
```

Not proved. The module doc says all three, and the README the first two:

- that the further run answers (that `optimizeFeasibleSystem` returns no error
  for such an objective). The pieces are `Represents.fresh_of_keys` and a
  lemma that the keys of the transform of such an objective are reserved ids
  or keys of the transformed constraints. The second does not exist;
  `Block.mentions_iff` is the per-block fact it would be built from. In
  Haskell the error did not occur in 403,744 feasible cases;
- that the outcome equals the one a call with both objectives reports. That
  needs "phase one depends on the reserved set through its largest element
  only", which means unfolding `runPhaseOne`; tested in Haskell instead;
- anything for an objective with a variable outside `originalVars`.

### The record of the axioms

`docs/process/transforms-in-result/AxiomsFurther.lean`
(`scratch/new/AxiomsFurther.lean`, written by the `recipe` stage) asks Lean
for the statements and the axioms of the four theorems the README names. Its
output is recorded next to it:

```
nix develop -c lake env lean docs/process/transforms-in-result/AxiomsFurther.lean \
  > docs/process/transforms-in-result/axioms-further.out
```

Expected, as found in scratch (`axioms-further-l4.out`), the last four lines:

```
'Linear.Simplex.twoPhaseSimplex_transforms_originalVars' depends on axioms: [propext, Classical.choice, Quot.sound]
'Linear.Simplex.twoPhaseSimplex_further_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Linear.Simplex.twoPhaseSimplex_further_keys' depends on axioms: [propext, Classical.choice, Quot.sound]
'Linear.Simplex.twoPhaseSimplex_further_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### README and comments

`lean_c4.py docs2` makes these edits; `l4-docs.diff` shows the README's.

- "Using it": the bullet on the two fields gains "See "A further objective"
  below for their use."
- "What is proved": a new subsection, "A further objective", with the
  statement of `twoPhaseSimplex_further_optimal`, the other three theorems in
  words, where the record of their axioms is, and why the hypothesis on the
  objective's variables is needed.
- "What is not proved": the bullet on the contents of `feasibleSystem` points
  to that subsection, and a new bullet says that neither a further objective
  getting an answer, nor its outcome being the one a call with every objective
  reports, is proved, and that the Haskell tests check both.
- `Proofs/Sound.lean`, module doc, "What is not proved": two sentences say
  that `Sound` does not mention the two new fields and that
  `Proofs/FurtherObjective.lean` says what they are and proves what they are
  for:

```diff
diff -ruN l4a/Linear/Simplex/Proofs/Sound.lean l4/Linear/Simplex/Proofs/Sound.lean
--- l4a/Linear/Simplex/Proofs/Sound.lean
+++ l4/Linear/Simplex/Proofs/Sound.lean
@@ -49,7 +49,10 @@
 
 Also not claimed, because `Sound` does not claim it: which optimal point is
 reported when there are several, and anything about the contents of
-`result.feasibleSystem` beyond `none`/`some`.
+`result.feasibleSystem` beyond `none`/`some`. `Sound` does not mention
+`result.transforms` and `result.originalVars` either.
+`Proofs/FurtherObjective.lean` says what those two are, and proves what they
+are for.
 
 ## The theorems for `twoPhaseSimplex`
 
--- l4a/Linear.lean
+++ l4/Linear.lean
@@ -24,6 +24,7 @@
 import Linear.Simplex.Proofs.PhaseOne
 import Linear.Simplex.Proofs.PhaseTwo
 import Linear.Simplex.Proofs.Sound
+import Linear.Simplex.Proofs.FurtherObjective
 import Linear.Simplex.Proofs.Termination
 import Linear.Simplex.Proofs.Bland
 import Linear.Simplex.Proofs.SimplexPivotTermination
```

````diff
--- l4a/README.md
+++ l4/README.md
@@ -59,7 +59,8 @@
   `some`, its contents describe the solver's internal problem, not yours.
 - `transforms` and `originalVars` relate that internal problem to yours: the
   changes of variables the solver made (none here), and the variables your
-  problem mentions. Both are there for an infeasible problem too.
+  problem mentions. Both are there for an infeasible problem too. See "A
+  further objective" below for their use.
 - `varDomainMap`, `varLitMap`, `dict` and `varSet` are helpers of
   `Test/Support.lean` that build the maps and the set from lists. That file
   also derives the `BEq` instances that `==` uses. They are not part of the
@@ -143,7 +144,43 @@
 `Classical.choice` and `Quot.sound`. `docs/process/proof-total/Axioms.lean`
 asks Lean for the axioms of the end result and of the seven theorems of the
 table, and `docs/process/proof-total/axioms.out` is its output.
+
+### A further objective
+
+A result holds the feasible system that phase one found, and with
+`transforms` and `originalVars` what is needed to optimise an objective that
+was not passed to the solver: apply the transforms to the objective, run
+`optimizeFeasibleSystem` on it over the feasible system, and map the outcome
+back with `postprocess`. `Proofs/FurtherObjective.lean` proves that what
+comes out is true of the problem that was solved:
+
+```lean
+theorem twoPhaseSimplex_further_optimal
+    (h : twoPhaseSimplex fuel dm objs cs = .ok result) (hfs : result.feasibleSystem = some fs)
+    (hobj : ∀ var, var ∈ obj.objective → var ∈ result.originalVars)
+    (hrun : optimizeFeasibleSystem fuel'
+      (result.transforms.foldr applyTransformToObjective obj) fs = .ok outcome)
+    {m : VarLitMap}
+    (hm : postprocess result.originalVars result.transforms outcome = .optimal m) :
+    IsOptimal dm objs cs obj (assignmentOf m)
+```
+
+`twoPhaseSimplex_further_unbounded` is the same for an outcome that is mapped
+to `.unbounded`, with the conclusion `IsUnbounded dm objs cs obj`, and
+`twoPhaseSimplex_further_keys` says that the point assigns values only to
+variables the problem mentions. `IsOptimal` and `IsUnbounded` are the
+definitions of `Spec.lean`, for the feasible points of the problem that was
+solved. `twoPhaseSimplex_transforms_originalVars` says what the two stored
+values are: the transforms `preprocess` generated and `collectAllVars` of the
+problem. The result of `twoPhaseSimplexTotal` is such a `result`, for some
+fuel (`exists_fuel_twoPhaseSimplex_eq_ok`). These four theorems depend on the
+same three axioms: `docs/process/transforms-in-result/AxiomsFurther.lean` asks
+Lean for them, and `axioms-further.out` next to it is its output.
 
+The hypothesis `hobj` is needed: the further objective may mention only
+variables of the problem as given. A variable the problem never had has no
+transform, and its id may be one the solver gave to a variable of its own.
+
 ## What is not proved
 
 - **Running time.** No bound is proved on the fuel a problem needs or on the
@@ -155,7 +192,12 @@
   which one is reported.
 - **The contents of `feasibleSystem`.** `Sound` claims nothing about it beyond
   whether it is `none` or `some`, and nothing about `transforms` and
-  `originalVars`.
+  `originalVars`. What is proved of the three is in "A further objective".
+- **That a further objective gets an answer.** The theorems of "A further
+  objective" say that an answer is true. They do not say that
+  `optimizeFeasibleSystem` answers for such an objective and does not return
+  an error. Nor do they say that the outcome is the one a call with every
+  objective reports. The Haskell tests check both.
 - **Agreement with the Haskell library.** It is tested; see the next section.
 
 ## Agreement with the Haskell library
````

### Commit message

```
feat: prove the recipe for a further objective sound

- An objective over the original variables, transformed by the stored list,
  optimised over the returned feasible system and mapped back by postprocess,
  gets a true answer (Proofs/FurtherObjective.lean)
- twoPhaseSimplex_transforms_originalVars says what the two stored values are
- Record the axioms of the four theorems the README names
```

---

## Verification

Haskell branch, on its head: `nix develop -c cabal test` with **378 examples,
0 failures** and no warning in the build; `nix develop -c make format-check`;
`nix develop -c cabal haddock all --disable-documentation`;
`nix develop -c cabal check`. The README's function and example compile as
printed (`scripts/readme_check.py` in the Haskell scratch makes the module).
`scripts/verify.sh` does all of this on the scratch copy.

Lean branch. Steps 1, 2, 5, 6, 7 and 8 are run on each of the two commits; a
comparison is with the commit before. For the first that is the orchestrator's
commit of the records, which differs from `24cdc5d` only by files under
`docs/process/transforms-in-result/`.

1. In a clean directory: `nix develop -c lake build` and `nix develop -c lake
   build Test`, with no warning in either log. (Scratch: 64 and 76 jobs for
   the first commit, 66 and 78 for the second.)
2. The banned-word grep of `docs/process/proof-total/checks.sh` (step 1 of
   it): no hit.
3. `nix develop -c lake env lean docs/process/proof-total/Axioms.lean` prints
   exactly `docs/process/proof-total/axioms.out`, on both commits. On the
   second, `docs/process/transforms-in-result/AxiomsFurther.lean` prints
   exactly the recorded `axioms-further.out`, and its last four lines name
   `propext`, `Classical.choice` and `Quot.sound` only.
4. The kernel-level inventory,
   `docs/process/proof-bland/impl-review-scratch/Inventory.lean`, on each
   commit and its parent, compared with
   `docs/process/followups/scratch/invdiff.py`: the two listings above. The
   first has the 2 added definitions and the 24 changed constants, the second
   the 13 added theorems and nothing else.
5. `git diff --stat` against the commit before, over `Spec.lean`,
   `SpecTermination.lean`, `Util.lean`, `Proofs/Termination.lean`,
   `Solver/Total.lean`, `Test/Util.lean`, the six `.ghci` scripts and every
   existing file of `Proofs/` except `Sound.lean`: empty, for both commits.
   The diff of `SpecSanity.lean` and `SpecTerminationSanity.lean` in the first
   commit is the one shown above and nothing else; the second commit does not
   touch them, nor `Types.lean`, `Solver/TwoPhase.lean` or `Test/`
   (`checks-l4.out`).
6. `python3 docs/process/port-two-phase/haskell-expected/gen_tests.py --check`
   and `python3 docs/process/proof-total/gen_total_tests.py --check`: both
   pass. The "Rerun and compare" loop of the `haskell-expected` README, run in
   the Haskell worktree at `<H4>`, prints nothing.
7. Guard counts: `Test/TwoPhase.lean` 343, `Test/Util.lean` 77,
   `Test/Total.lean` 20.
8. The 600 random systems of `random.ghci` on both sides: no error from
   Lean.
9. The mutation check of the generator: `python3 gen_tests.py --mutate
   F.lean` and one error per guard that has a number to change.
   (Scratch: 302 guards that must fail, 302 errors, `mutate-l4.out`.)
10. The README claims that carry a number or a name are checked against the
    tree: `grep '<H4>' README.md` finds nothing and the hash it holds is the
    head of the Haskell branch; the guard shown is the guard `simple-1` of
    `Test/Total.lean`; the guard counts; and, on the second commit, the
    statement shown is the statement of `Proofs/FurtherObjective.lean` and
    the two files of `docs/process/transforms-in-result/` it names exist.

## Sizes

From the scratch diffs (lines added and removed).

| Branch | Files | Lines |
|---|---|---|
| Haskell source | `Types.hs`, `TwoPhase.hs` | +28 −9 |
| Haskell tests | `TwoPhaseSpec.hs`, `SpecSupport.hs`, `PropertySpec.hs` | +295 −32: 25 patterns and 4 comparisons refactored, 20 examples added |
| Haskell docs | `README.md`, `ChangeLog.md` | +81 −3 |
| Lean 1, code and proofs | `Types.lean`, `Solver/TwoPhase.lean`, `Proofs/Sound.lean`, `SpecSanity.lean`, `SpecTerminationSanity.lean` | +81 −30 |
| Lean 1, tests | `Test/Support.lean`, `gen_tests.py`; regenerated `solver.out`, `fuel.out`, `Test/TwoPhase.lean`, `Test/Total.lean` | +4 −2 by hand; 127 recorded results, 157 guards regenerated |
| Lean 1, docs | `README.md` | +23 −15 |
| Lean 2, new | `Proofs/FurtherObjective.lean`; `AxiomsFurther.lean` and its output | +289 (71 of them module doc); +19, and 51 lines of recorded output |
| Lean 2, other | `Linear.lean`, `Proofs/Sound.lean` (module doc) | +5 −1 |
| Lean 2, docs | `README.md` | +44 −2 |
