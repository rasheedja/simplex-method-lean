# Amendment to change 3: a clashing key with coefficient 0 is accepted

For `amendment-brief.md`. It amends `plan.md` (change 3 and "Revision 2") and
reverses decision 2 of `orchestrator-decisions.md`.

## Recommendation

**Take the amended rule.** It was tried in scratch copies of both code bases,
on top of the planner's stage 3.

- **Haskell:** one binding changes. The suite passes with 358 examples. On
  189,750 enumerated cases, every objective the amended check accepts gets the
  answer `twoPhaseSimplex` gives (80,526 of 80,526), and every objective with a
  nonzero coefficient on an allocated id is still rejected (23,864 of 23,864).
- **Lean:** `optimizeFeasibleSystem_optimal` and
  `optimizeFeasibleSystem_unbounded` still hold with no hypothesis on the
  objective. The proof cost is small: one definition and one proofs file
  change (`Proofs/PhaseTwo.lean`, +96 −57 lines), with no new idea. The six
  main theorems keep their statements, and `Proofs/Termination.lean`,
  `Proofs/Sound.lean`, `Proofs/Fuel.lean` and `Solver/Total.lean` are not
  edited.

The edits are left as scripts and diffs that apply on the planner's stage 3
(last section).

## The rule

`optimizeFeasibleSystem` rejects an objective when a key **with a nonzero
coefficient** is a slack, artificial or objective variable id of the feasible
system. A clashing key with coefficient 0 is accepted. The objective that the
rest of the function works on is unchanged: zeros are not stripped from it.

Three things do not change:

- **The exception text.** It says the objective "mentions a variable id that
  the feasible system uses …". That is true whenever it is thrown, so the
  static text, its Lean mirror and the guards that compare the two stay as
  they are.
- **The `LevelError` log line.** It lists `M.keys clashingTerms`, which is now
  the ids with a nonzero coefficient, the ones that caused the rejection.
- **`twoPhaseSimplex`.** It still reserves every key of every objective,
  coefficient 0 included, and never reaches the check.

---

## Haskell: `fix/reject-clashing-objective`

The amendment is part of the branch of change 3, in its one commit.

### The edit

`src/Linear/Simplex/Solver/TwoPhase.hs`, against the planner's stage 3
(`hs-src.diff` in the Haskell scratch):

```diff
--- stage3/src/Linear/Simplex/Solver/TwoPhase.hs
+++ work/src/Linear/Simplex/Solver/TwoPhase.hs
@@ -365,9 +365,10 @@
 --  Then, the feasible system in 'Dict' form as well as a list of slack variables, a list artificial variables, and the objective variable.
 --  Returns 'Optimal' with variable values if an optimal solution is found, or 'Unbounded' if the objective is unbounded.
 --  The variable values do not include the objective value: use 'computeObjective' for that.
---  Calls 'error' if the objective mentions a slack, artificial or objective variable id of the feasible system.
+--  Calls 'error' if the objective has a nonzero coefficient on a slack, artificial or objective variable id of the feasible system.
 --  That happens when a variable of the objective is in no constraint and phase one did not reserve its id:
 --  build the feasible system with 'findFeasibleSolutionReserving', passing the objective's variables.
+--  A key with coefficient 0 is accepted on any id.
 optimizeFeasibleSystem :: (MonadLogger m) => ObjectiveFunction -> FeasibleSystem -> m OptimisationOutcome
 optimizeFeasibleSystem objFunction (FeasibleSystem {dict = phase1Dict, ..})
   | not (M.null clashingTerms) = do
@@ -391,13 +392,17 @@
           logMsg LevelInfo $ "optimizeFeasibleSystem: Found optimal solution: " <> showT result
           pure result
   where
-    -- The terms of the objective on ids that phase one allocated for its own
-    -- slack, artificial and objective variables. Such an id does not name a
-    -- variable of the caller's in the feasible system, so an objective that
-    -- uses one cannot be optimised over it. 'findFeasibleSolutionReserving'
-    -- keeps the allocated ids off the objective's variables.
+    -- The terms of the objective, with a nonzero coefficient, on ids that
+    -- phase one allocated for its own slack, artificial and objective
+    -- variables. Such an id does not name a variable of the caller's in the
+    -- feasible system, so an objective that uses one cannot be optimised over
+    -- it. 'findFeasibleSolutionReserving' keeps the allocated ids off the
+    -- objective's variables. A term with coefficient 0 is left out: it adds
+    -- nothing to the objective row, whatever its variable.
     clashingTerms :: VarLitMapSum
-    clashingTerms = M.restrictKeys objFunction.objective (Set.fromList (objectiveVar : slackVars ++ artificialVars))
+    clashingTerms =
+      M.filter (/= 0) $
+        M.restrictKeys objFunction.objective (Set.fromList (objectiveVar : slackVars ++ artificialVars))
 
     -- Extract basic-variable values directly from the final dictionary.
     -- Omit the slack and artificial variables and the objective row: the map
```

`M.filter (/= 0)` is how the module already drops zero coefficients
(`removeArtificialBasics`). The guard `not (M.null clashingTerms)` and the
rest of the function are untouched. `fourmolu -m check` is clean and the build
prints no warning.

The doc comment line "A key with coefficient 0 is accepted on any id."
**replaces** the sentence that Revision 2 of the plan added there ("A key with
coefficient 0 counts as a mention.").

### Tests

`test/Linear/Simplex/Solver/TwoPhaseSpec.hs`, against the planner's tests of
change 3 (`hs-test.diff`). One planned test goes ("rejects such an id even
with coefficient zero") and three take its place. The other five planned
tests of change 3 and the three of change 2 do not change.

```diff
--- stage3/test/Linear/Simplex/Solver/TwoPhaseSpec.hs
+++ work/test/Linear/Simplex/Solver/TwoPhaseSpec.hs
@@ -3015,9 +3015,24 @@
         fmap (.artificialVars) mFeasibleSystem `shouldBe` Just [3]
         optimizeOver [GEQ x1 1] (Min (M.singleton 3 1)) `shouldThrow` rejection
 
-      it "rejects such an id even with coefficient zero" $ do
-        optimizeOver [constraint] (Max (M.fromList [(1, 1), (2, 0)])) `shouldThrow` rejection
+      it "accepts such an id with coefficient zero" $ do
+        -- A dense objective: x2 is in no constraint and has coefficient 0, and
+        -- 'findFeasibleSolution' gives its id to the slack variable.
+        mFeasibleSystem <- runNoLoggingT $ findFeasibleSolution [LEQ x1 5]
+        fmap (.slackVars) mFeasibleSystem `shouldBe` Just [2]
+        dense <- optimizeOver [LEQ x1 5] (Max (M.fromList [(1, 1), (2, 0)]))
+        dense `shouldBe` Just (Optimal (M.fromList [(1, 5)]))
 
+      it "accepts coefficient zero on every kind of allocated id" $ do
+        mFeasibleSystem <- runNoLoggingT $ findFeasibleSolution [GEQ x1 1]
+        fmap (\feasible -> (feasible.slackVars, feasible.artificialVars, feasible.objectiveVar)) mFeasibleSystem
+          `shouldBe` Just ([2], [3], 4)
+        allZero <- optimizeOver [GEQ x1 1] (Min (M.fromList [(1, 1), (2, 0), (3, 0), (4, 0)]))
+        allZero `shouldBe` Just (Optimal (M.fromList [(1, 1)]))
+
+      it "still rejects a nonzero coefficient on such an id next to a zero one" $ do
+        optimizeOver [constraint] (Max (M.fromList [(1, 1), (2, 0), (3, 1)])) `shouldThrow` rejection
+
       it "rejects it in a pure monad too, when the outcome is demanded" $ do
         let feasible =
               FeasibleSystem
```

Runs (logs in the Haskell scratch):

| Source | Tests | Result |
|---|---|---|
| stage 3 + amendment | amended | **358 examples, 0 failures** (`amended-test.log`) |
| stage 3 | amended | 358 examples, 2 failures: the two "accepts" tests, which get the exception (`tests-on-stage3-test.log`) |
| a mutant that accepts an objective as soon as one clashing key has coefficient 0 | amended | 358 examples, 1 failure: "still rejects a nonzero coefficient on such an id next to a zero one" (`mutant-any-zero-test.log`) |

So the first two tests pin the new behaviour, the dense objective
`Max 1·x1 + 0·x2` over `x1 <= 5` answering `x1 = 5` among them, and the third
pins that a zero next to a nonzero clash does not let the objective through.
The planned tests for a slack, an objective and an artificial variable's id
with coefficient 1, and the pure-monad test, still pass: a nonzero clash still
throws.

### Enumeration

`Fuzz5.hs` in the Haskell scratch: the pairing `findFeasibleSolution` then
`optimizeFeasibleSystem` against `twoPhaseSimplex` with every variable
non-negative, on 1,725 small systems and 110 objectives. The objectives are
the planner's, mine from the review with keys of coefficient 0, and four that
mix a coefficient 0 and a nonzero coefficient on the ids phase one allocates.
On the amended Haskell (`fuzz5-amended.out`):

```
cases: 189750
infeasible (both): 85360
infeasible mismatch: 0
feasible, no key of the objective is an allocated id: 16020
  thrown: 0
  answered, agrees with twoPhaseSimplex: 16020
  answered, disagrees: 0
feasible, every key on an allocated id has coefficient 0: 64506
  thrown: 0
  answered, agrees with twoPhaseSimplex: 64506
  answered, disagrees: 0
feasible, a key on an allocated id has a nonzero coefficient: 23864
  thrown: 23864
  answered, agrees with twoPhaseSimplex: 0
  answered, disagrees: 0
optimal points not feasible (direct): 0
optimal points not feasible (reference): 0
```

Every accepted case agrees with `twoPhaseSimplex`: 16,020 with no key on an
allocated id and 64,506 where every such key has coefficient 0, 80,526 in
all. On the planner's stage 3 the same run throws on those 64,506
(`fuzz5-stage3.out`); nothing else differs.

Also run on the amended Haskell: the planner's `eval3.ghci` (one line
differs from stage 3: case E, `Max x1 + 0·x2` over `x1 <= 5`, now answers
`x1 = 5`); the 600 systems of `random.ghci` (identical to the planner's
output); `cabal haddock all --disable-documentation` and `cabal check` (both
exit 0).

### Texts

**README**, last paragraph of "Phase One And Phase Two". It replaces the
plan's paragraph and the sentence Revision 2 added to it:

> `optimizeFeasibleSystem` calls `error` when the objective has a nonzero
> coefficient on an id that the feasible system uses for a slack, artificial
> or objective variable. That is the case `findFeasibleSolutionReserving`
> exists to prevent. A key with coefficient 0 is accepted on any id: it does
> not change the objective.

**Changelog**, the bullet of change 3, in full (it holds Revision 2's "could
answer wrongly"):

> - `optimizeFeasibleSystem` calls `error` when the objective has a nonzero
>   coefficient on a variable id that the feasible system uses for a slack,
>   artificial or objective variable, where it could answer wrongly. This
>   happens when a variable of the objective is in no constraint and the
>   feasible system comes from `findFeasibleSolution`, which cannot keep its
>   fresh ids off an objective it never sees: `Max x2` over `x1 <= 5` came back
>   optimal where the truth is unbounded. Build the feasible system with
>   `findFeasibleSolutionReserving`, passing the objectives' variables, as
>   `twoPhaseSimplex` does. A key with coefficient 0 is accepted whatever its
>   id, since such a term does not change the objective: `Max 1·x1 + 0·x2` over
>   `x1 <= 5` answers `x1 = 5` as before. An objective variable that is in no
>   constraint and is none of those ids is still accepted, as a free
>   non-negative variable. `twoPhaseSimplex` is unchanged. The README now
>   documents `findFeasibleSolutionReserving` and says when to use it.

**Commit message.** The first two bullets and the footer become:

```
- optimizeFeasibleSystem calls error when the objective has a nonzero
  coefficient on a slack, artificial or objective variable id of the feasible
  system; it could answer wrongly
- Add tests for each kind of id, a zero coefficient (accepted, alone and on
  every kind of id; rejected next to a nonzero one), a pure monad and the
  accepted case

BREAKING CHANGE: findFeasibleSolution followed by optimizeFeasibleSystem
throws for an objective with a nonzero coefficient on a variable whose id
phase one reused; use findFeasibleSolutionReserving.
```

**Verification.** The example count of the branch is 358 (was 356). On the
parent commit's source the five tests that expect the exception fail, as
planned. The two "accepts" tests pass there, because those objectives were
always answered correctly; they fail only on the unamended stage 3.

---

## Lean: `mirror/reject-clashing-objective`

The amendment is part of the branch of change 3.

### The code edit

`Solver/TwoPhase.lean`, against the planner's stage 3 (from `a.diff`). The
filter is written as the solver writes its other `M.filter (/= 0)`
(`removeBasic`).

```diff
--- c3/Linear/Simplex/Solver/TwoPhase.lean
+++ a/Linear/Simplex/Solver/TwoPhase.lean
@@ -425,26 +425,29 @@
     (optimizeFeasibleSystem.phase2ObjectiveRow.substitute phase1Dict)
     { varMapSum := ∅, constant := 0 }
 
-/-- The terms of the objective on ids that phase one allocated for its own
-slack, artificial and objective variables. Such an id does not name a variable
-of the caller's in the feasible system, so an objective that uses one cannot
-be optimised over it. `findFeasibleSolutionReserving` keeps the allocated ids
-off the objective's variables. -/
+/-- The terms of the objective, with a nonzero coefficient, on ids that phase
+one allocated for its own slack, artificial and objective variables. Such an id
+does not name a variable of the caller's in the feasible system, so an
+objective that uses one cannot be optimised over it.
+`findFeasibleSolutionReserving` keeps the allocated ids off the objective's
+variables. A term with coefficient 0 is left out: it adds nothing to the
+objective row, whatever its variable. -/
 def optimizeFeasibleSystem.clashingTerms (objFunction : ObjectiveFunction)
     (slackVars artificialVars : List Var) (objectiveVar : Var) : VarLitMapSum :=
-  restrictKeys objFunction.objective
-    (Std.TreeSet.ofList (objectiveVar :: slackVars ++ artificialVars))
+  (restrictKeys objFunction.objective
+    (Std.TreeSet.ofList (objectiveVar :: slackVars ++ artificialVars))).filter
+    (fun _ coeff => coeff != 0)
 
 /-- Optimises a feasible system by performing the second phase of the two-phase
 simplex method. Gives `optimal` with the variable values, or `unbounded`. The
 variable values do not include the objective value: use `computeObjective` for
 that.
 
-Gives an `impossible` error if the objective mentions a slack, artificial or
-objective variable id of the feasible system. That happens when a variable of
-the objective is in no constraint and phase one did not reserve its id: build
-the feasible system with `findFeasibleSolutionReserving`, passing the
-objective's variables. -/
+Gives an `impossible` error if the objective has a nonzero coefficient on a
+slack, artificial or objective variable id of the feasible system. That happens
+when a variable of the objective is in no constraint and phase one did not
+reserve its id: build the feasible system with `findFeasibleSolutionReserving`,
+passing the objective's variables. A key with coefficient 0 does not count. -/
 def optimizeFeasibleSystem (fuel : Nat) (objFunction : ObjectiveFunction)
     (feasibleSystem : FeasibleSystem) : Except SolverError OptimisationOutcome :=
   if
```

The doc-comment sentence "A key with coefficient 0 does not count." replaces
the mirror of Revision 2's sentence.

### Do the two theorems still hold with no hypothesis? Yes

These four statements are **unchanged** against stage 3
(`make_amendment.py` asserts it, and the inventory below does not list them):

```lean
theorem optimizeFeasibleSystem_optimal (h : fs.Represents reserved cs) {m : VarLitMap}
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok (.optimal m)) :
    NonnegSolution cs (assignmentOf m) ∧
      ∀ y, NonnegSolution cs y → obj.NoWorse (assignmentOf m) y

theorem optimizeFeasibleSystem_unbounded (h : fs.Represents reserved cs)
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok .unbounded) (bound : SimplexNum) :
    ∃ y, NonnegSolution cs y ∧ obj.Beats y bound

theorem optimizeFeasibleSystem_error (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) {err : SolverError}
    (hrun : optimizeFeasibleSystem fuel obj fs = .error err) : err = .outOfFuel

theorem exists_dict_optimizeFeasibleSystem_ok (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) :
    ∃ (z : Var) (d : Dict), d.Feasible z ∧ z ∈ d ∧
      ∀ fuel, (∃ r, simplexPivot fuel z d = .ok r) →
        ∃ o, optimizeFeasibleSystem fuel obj fs = .ok o
```

`optimizeFeasibleSystem_error` and `exists_dict_optimizeFeasibleSystem_ok`
serve `Proofs/Termination.lean` as before: that file is byte for byte the base
commit's and builds.

Why it works. A run that answers passed the check, and the check now gives:
the objective has no **nonzero coefficient** on a slack, artificial or
objective variable id. The proofs of stage 3 used the stronger "no key" in
three places, and each of them only ever needed the coefficient:

1. *The objective row does not read the objective variable.* A term `c·v` of a
   variable that is not basic adds `c` to the coefficient of `v`. Stage 3
   said `v` is not the objective variable. Now: or `c` is 0.
2. *The row has the objective's value at a solution of the other rows.* The
   two sides are compared term by term, and a term with coefficient 0
   contributes nothing on either side (`evalLinear_congr`, which the library
   already has in the coefficient form).
3. *The objective has the same value at two points that agree off the
   allocated ids.* The same lemma.

### Statement changes

Kernel-level inventory against stage 3 (`invdiff-c3-a.out`). None of the six
main theorems is listed, nor any of the four statements above.

```
removed: 1 (0 generated auxiliaries not shown)
  theorem  Linear.Simplex.mem_signedObjective   [Linear.Simplex.Proofs.PhaseTwo]
added: 2 (1 generated auxiliaries not shown)
  theorem  Linear.Simplex.coeff_signedObjective_eq_zero   [Linear.Simplex.Proofs.PhaseTwo]
changed: 16 (1 generated auxiliaries not shown)
  theorem  Linear.Simplex.FeasibleSystem.Represents.exists_feasiblePoint_phase2   [Linear.Simplex.Proofs.PhaseTwo]  statement
  theorem  Linear.Simplex.FeasibleSystem.Represents.feasible_insert_phase2ObjectiveRow   [Linear.Simplex.Proofs.PhaseTwo]  statement
  theorem  Linear.Simplex.FeasibleSystem.Represents.fresh_of_keys   [Linear.Simplex.Proofs.PhaseTwo]  statement
  theorem  Linear.Simplex.FeasibleSystem.Represents.holds_of_feasiblePoint_phase2   [Linear.Simplex.Proofs.PhaseTwo]  statement
  theorem  Linear.Simplex.coeff_phase2ObjectiveRow_eq_zero   [Linear.Simplex.Proofs.PhaseTwo]  statement
  theorem  Linear.Simplex.fresh_of_optimizeFeasibleSystem_eq_ok   [Linear.Simplex.Proofs.PhaseTwo]  statement
  theorem  Linear.Simplex.isEmpty_clashingTerms_iff   [Linear.Simplex.Proofs.PhaseTwo]  statement
  def      Linear.Simplex.optimizeFeasibleSystem.clashingTerms   [Linear.Simplex.Solver.TwoPhase]  value
  theorem  Linear.Simplex.optimizeFeasibleSystem_eq_error   [Linear.Simplex.Proofs.PhaseTwo]  statement
  theorem  Linear.Simplex.optimizeFeasibleSystem_eq_ok_of_simplexPivot_eq_ok   [Linear.Simplex.Proofs.PhaseTwo]  statement
  theorem  Linear.Simplex.optimizeFeasibleSystem_eq_ok_optimal   [Linear.Simplex.Proofs.PhaseTwo]  statement
  theorem  Linear.Simplex.optimizeFeasibleSystem_eq_ok_unbounded   [Linear.Simplex.Proofs.PhaseTwo]  statement
  theorem  Linear.Simplex.optimizeFeasibleSystem_of_fresh   [Linear.Simplex.Proofs.PhaseTwo]  statement
  theorem  Linear.Simplex.optimizeFeasibleSystem_of_not_fresh   [Linear.Simplex.Proofs.PhaseTwo]  statement
  theorem  Linear.Simplex.value_phase2ObjectiveRow_of_sat   [Linear.Simplex.Proofs.PhaseTwo]  statement
```

**The hypothesis `hfresh`.** In stage 3 the phase-two lemmas take, or conclude,
"no key of the objective is an allocated id". Everywhere it becomes "no
variable with a nonzero coefficient in the objective is an allocated id":

```lean
-- before
∀ v, v ∈ obj.objective → v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar

-- after
∀ v, coeff obj.objective v ≠ 0 → v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar
```

That one substitution is the whole change of statement in ten of the listed
theorems: the three `Represents.*_phase2` lemmas,
`optimizeFeasibleSystem_of_not_fresh`, `optimizeFeasibleSystem_of_fresh`,
`fresh_of_optimizeFeasibleSystem_eq_ok`, the two `_eq_ok_` equivalences,
`optimizeFeasibleSystem_eq_ok_of_simplexPivot_eq_ok` and
`optimizeFeasibleSystem_eq_error`. Two of them as examples:

```lean
-- before
theorem FeasibleSystem.Represents.feasible_insert_phase2ObjectiveRow
    (h : fs.Represents reserved cs)
    (hfresh : ∀ v, v ∈ obj.objective →
      v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar) :
    Dict.Feasible fs.objectiveVar
      (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict))

-- after
theorem FeasibleSystem.Represents.feasible_insert_phase2ObjectiveRow
    (h : fs.Represents reserved cs)
    (hfresh : ∀ v, coeff obj.objective v ≠ 0 →
      v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar) :
    Dict.Feasible fs.objectiveVar
      (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict))
```

```lean
-- before
theorem optimizeFeasibleSystem_eq_ok_unbounded :
    optimizeFeasibleSystem fuel obj fs = .ok .unbounded ↔
      (∀ v, v ∈ obj.objective → v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar) ∧
      simplexPivot fuel fs.objectiveVar
        (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict))
        = .ok none

-- after
theorem optimizeFeasibleSystem_eq_ok_unbounded :
    optimizeFeasibleSystem fuel obj fs = .ok .unbounded ↔
      (∀ v, coeff obj.objective v ≠ 0 →
        v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar) ∧
      simplexPivot fuel fs.objectiveVar
        (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict))
        = .ok none
```

The new hypothesis is weaker than the old one (a variable with a nonzero
coefficient is a key), so the lemmas that take it are stronger and the ones
that conclude it say exactly what the new check decides.

**The five statements that change in another way.**

**1.** The lemma on the sign-normalised objective speaks of coefficients.
`mem_signedObjective` has no use left and is deleted.

```lean
-- before
theorem mem_signedObjective (obj : ObjectiveFunction) (v : Var) :
    v ∈ optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj ↔ v ∈ obj.objective

-- after
theorem coeff_signedObjective_eq_zero {obj : ObjectiveFunction} {v : Var}
    (h : coeff obj.objective v = 0) :
    coeff (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) v = 0
```

**2.** The value of the objective row at a solution of the other rows: the
hypothesis is "coefficient 0 at `z`", which "`z` is not a key" implies.

```lean
-- before
theorem value_phase2ObjectiveRow_of_sat (hz : z ∉ obj.objective) {x : Assignment}
    (hs : Dict.Sat (d.erase z) x) :
    (optimizeFeasibleSystem.phase2ObjectiveRow obj d).value x
      = evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) x

-- after
theorem value_phase2ObjectiveRow_of_sat (hz : coeff obj.objective z = 0) {x : Assignment}
    (hs : Dict.Sat (d.erase z) x) :
    (optimizeFeasibleSystem.phase2ObjectiveRow obj d).value x
      = evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) x
```

**3.** The objective row does not read `b`: the same weakening of the second
alternative.

```lean
-- before
theorem coeff_phase2ObjectiveRow_eq_zero (obj : ObjectiveFunction)
    (hrow : ∀ (v : Var) (row : DictValue), d[v]? = some row → coeff row.varMapSum b = 0)
    (hb : b ∈ d ∨ b ∉ obj.objective) :
    coeff (optimizeFeasibleSystem.phase2ObjectiveRow obj d).varMapSum b = 0

-- after
theorem coeff_phase2ObjectiveRow_eq_zero (obj : ObjectiveFunction)
    (hrow : ∀ (v : Var) (row : DictValue), d[v]? = some row → coeff row.varMapSum b = 0)
    (hb : b ∈ d ∨ coeff obj.objective b = 0) :
    coeff (optimizeFeasibleSystem.phase2ObjectiveRow obj d).varMapSum b = 0
```

**4.** What `hkeys` gives. The conclusion is the new `hfresh`; the proof goes
through `mem_of_coeff_ne_zero`.

```lean
-- before
theorem FeasibleSystem.Represents.fresh_of_keys (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) :
    ∀ v, v ∈ obj.objective → v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar

-- after
theorem FeasibleSystem.Represents.fresh_of_keys (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) :
    ∀ v, coeff obj.objective v ≠ 0 →
      v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar
```

**5.** What the check decides.

```lean
-- before
theorem isEmpty_clashingTerms_iff (obj : ObjectiveFunction) (slack art : List Var) (z : Var) :
    (optimizeFeasibleSystem.clashingTerms obj slack art z).isEmpty = true ↔
      ∀ v, v ∈ obj.objective → v ∉ slack ∧ v ∉ art ∧ v ≠ z

-- after
theorem isEmpty_clashingTerms_iff (obj : ObjectiveFunction) (slack art : List Var) (z : Var) :
    (optimizeFeasibleSystem.clashingTerms obj slack art z).isEmpty = true ↔
      ∀ v, coeff obj.objective v ≠ 0 → v ∉ slack ∧ v ∉ art ∧ v ≠ z
```

### Proof changes

All in `Proofs/PhaseTwo.lean`; `a.diff` has them and `lean_amend.py` makes
exactly that edit.

- `coeff_signedObjective_eq_zero`: new, five lines (`coeff_map` and
  `Rat.neg_zero`).
- `coeff_phase2ObjectiveRow_eq_zero`: in the case of a variable that is not
  basic, "`v ≠ b`" becomes "the added coefficient `if v = b then c else 0` is
  0". Ten lines for seven.
- `isEmpty_clashingTerms_iff`: one more step, the membership in a filtered
  map (`TreeMap.getElem?_filter'`, as `Proofs/LinearExpr.lean` does for
  `minKey?` of a filter). This is the longest new proof, about 25 lines.
- `value_phase2ObjectiveRow_of_sat`, `Represents.exists_feasiblePoint_phase2`
  and the two main theorems: `evalLinear_congr_of_mem` becomes
  `evalLinear_congr`, with the hypothesis read as a coefficient.
- The three places that need "the objective variable is not read by the
  objective" get it as `Decidable.of_not_not fun hne => (hfresh _ hne).2.2
  rfl`.
- The other proofs are unchanged; only the hypothesis they pass on has a new
  type.

Not edited by the amendment: `Proofs/Sound.lean`, `Proofs/Fuel.lean`,
`Proofs/Termination.lean`, `Solver/Total.lean`, the spec files, `Types.lean`,
`Util.lean`, `Test/Total.lean`, `Test/Util.lean`, `Test/Support.lean`.

Checked by `rebuild-amend.sh` (`rebuild-amend.log`): `lake build` and `lake
build Test` with no warning and no error; the output of
`docs/process/proof-total/Axioms.lean` identical to the recorded `axioms.out`;
no banned word; no line over 100 columns outside string literals; the files
above byte for byte those of stage 3, and the ones the plan's rules name byte
for byte those of the base commit.

### Tests

The recording scripts change again, on top of `scripts_c3.py`
(`scripts_amend.py`; `a-scripts.diff`):

```diff
--- c3/docs/process/port-two-phase/haskell-expected/solver.ghci
+++ a/docs/process/port-two-phase/haskell-expected/solver.ghci
@@ -521,6 +521,16 @@
 phases "reserved-8" "the same with artificial variables"
   [GEQ (M.singleton 1 1) 1, LEQ (M.singleton 1 1) 5]
   [Max (M.fromList [(1, 1), (7, -1)]), Min (M.fromList [(1, 1), (7, 1)])]
+:}
+:{
+phases "reserved-9" "a key with coefficient 0 on the slack variable's id or on the objective variable's id is accepted"
+  [LEQ (M.singleton 1 1) 5]
+  [Max (M.fromList [(1, 1), (2, 0)]), Min (M.fromList [(1, -1), (3, 0)])]
+:}
+:{
+phases "reserved-10" "keys with coefficient 0 on every kind of allocated id, with artificial variables"
+  [GEQ (M.singleton 1 1) 1, LEQ (M.singleton 1 1) 5]
+  [Min (M.fromList [(1, 1), (2, 0), (3, 0), (4, 0), (5, 0)]), Max (M.fromList [(1, 1), (4, 0)])]
 :}
 tps "reserved-3" "an unbounded objective over an objective-only variable (spec 2931)" (domains [(1, nonNegative), (2, nonNegative)]) [Max (M.fromList [(1, 1), (2, 1)])] [LEQ (M.singleton 1 1) 1]
 tps "reserved-4" "a variable that only appears in a later objective (spec 2944)" (domains [(1, nonNegative), (2, nonNegative)]) [Max (M.singleton 1 1), Max (M.fromList [(1, 1), (2, 1)])] [LEQ (M.singleton 1 1) 1]
--- c3/docs/process/port-two-phase/haskell-expected/errors.ghci
+++ a/docs/process/port-two-phase/haskell-expected/errors.ghci
@@ -54,4 +54,4 @@
 optimizeError "error-optimize-1" "a slack variable's id: the system of reserved-2a, found without reserving the objective's x2" (Max (M.fromList [(1, 1), (2, 1)])) slackOnly
 optimizeError "error-optimize-2" "the objective variable's id" (Max (M.singleton 3 1)) slackOnly
 optimizeError "error-optimize-3" "an artificial variable's id, which is no longer in the dictionary" (Min (M.singleton 3 1)) withArtificial
-optimizeError "error-optimize-4" "a key with coefficient 0 counts" (Max (M.fromList [(1, 1), (2, 0)])) slackOnly
+optimizeError "error-optimize-4" "a nonzero coefficient on the objective variable's id, next to a key with coefficient 0 on the slack variable's id" (Max (M.fromList [(1, 1), (2, 0), (3, 1)])) slackOnly
```

- `errors.ghci`: `error-optimize-4` no longer throws with its old objective,
  so it gets one that does: a nonzero coefficient on the objective variable's
  id next to a zero on the slack variable's id. The section keeps four
  blocks, and the file eight.
- `solver.ghci`: two new blocks, `reserved-9` and `reserved-10`, record
  objectives with coefficient 0 on the slack variable's id, the objective
  variable's id and, with artificial variables, on every kind of id.

Then record the five `.out` files at the Haskell commit of change 3 and run
`gen_tests.py`, as the plan says; `gen_tests.py` is not edited. As found in
scratch, with the output of the amended Haskell (`haskell-out/a/`): **317
blocks and 343 guards** (stage 3: 311 and 337). `solver.out` gains 28 lines,
two lines of `errors.out` change, and `fuel.out`, `gaps.out` and
`functions.out` are those of stage 3. The six new guards and the changed one
(`a-tests.diff`):

```diff
--- c3/Test/TwoPhase.lean
+++ a/Test/TwoPhase.lean
@@ -2533,7 +2533,80 @@
         artificialVars := [4]
         objectiveVar := 5 }
     == .ok (.optimal (varLitMap [(1, 1)]))
+
+-- reserved-9a (`solver.ghci`): a key with coefficient 0 on the slack variable's id or on the objective variable's id is accepted: phase one
+#guard
+  findFeasibleSolution 1000 [.leq (varLitMap [(1, 1)]) 5]
+    == .ok
+         (some
+            { dict := dict [(2, ⟨varLitMap [(1, -1)], 5⟩)]
+              slackVars := [2]
+              artificialVars := []
+              objectiveVar := 3 })
+
+-- reserved-9b (`solver.ghci`): a key with coefficient 0 on the slack variable's id or on the objective variable's id is accepted: phase two
+#guard
+  optimizeFeasibleSystem
+      1000
+      (.max (varLitMap [(1, 1), (2, 0)]))
+      { dict := dict [(2, ⟨varLitMap [(1, -1)], 5⟩)]
+        slackVars := [2]
+        artificialVars := []
+        objectiveVar := 3 }
+    == .ok (.optimal (varLitMap [(1, 5)]))
 
+-- reserved-9c (`solver.ghci`): a key with coefficient 0 on the slack variable's id or on the objective variable's id is accepted: phase two
+#guard
+  optimizeFeasibleSystem
+      1000
+      (.min (varLitMap [(1, -1), (3, 0)]))
+      { dict := dict [(2, ⟨varLitMap [(1, -1)], 5⟩)]
+        slackVars := [2]
+        artificialVars := []
+        objectiveVar := 3 }
+    == .ok (.optimal (varLitMap [(1, 5)]))
+
+-- reserved-10a (`solver.ghci`): keys with coefficient 0 on every kind of allocated id, with artificial variables: phase one
+#guard
+  findFeasibleSolution 1000 [.geq (varLitMap [(1, 1)]) 1, .leq (varLitMap [(1, 1)]) 5]
+    == .ok
+         (some
+            { dict := dict
+                [ (1, ⟨varLitMap [(2, 1)], 1⟩)
+                , (3, ⟨varLitMap [(2, -1)], 4⟩)
+                , (5, ⟨varLitMap [(2, 0)], 0⟩) ]
+              slackVars := [3, 2]
+              artificialVars := [4]
+              objectiveVar := 5 })
+
+-- reserved-10b (`solver.ghci`): keys with coefficient 0 on every kind of allocated id, with artificial variables: phase two
+#guard
+  optimizeFeasibleSystem
+      1000
+      (.min (varLitMap [(1, 1), (2, 0), (3, 0), (4, 0), (5, 0)]))
+      { dict := dict
+          [ (1, ⟨varLitMap [(2, 1)], 1⟩)
+          , (3, ⟨varLitMap [(2, -1)], 4⟩)
+          , (5, ⟨varLitMap [(2, 0)], 0⟩) ]
+        slackVars := [3, 2]
+        artificialVars := [4]
+        objectiveVar := 5 }
+    == .ok (.optimal (varLitMap [(1, 1)]))
+
+-- reserved-10c (`solver.ghci`): keys with coefficient 0 on every kind of allocated id, with artificial variables: phase two
+#guard
+  optimizeFeasibleSystem
+      1000
+      (.max (varLitMap [(1, 1), (4, 0)]))
+      { dict := dict
+          [ (1, ⟨varLitMap [(2, 1)], 1⟩)
+          , (3, ⟨varLitMap [(2, -1)], 4⟩)
+          , (5, ⟨varLitMap [(2, 0)], 0⟩) ]
+        slackVars := [3, 2]
+        artificialVars := [4]
+        objectiveVar := 5 }
+    == .ok (.optimal (varLitMap [(1, 5)]))
+
 -- reserved-3 (`solver.ghci`): an unbounded objective over an objective-only variable (spec 2931)
 #guard
   twoPhaseSimplex
@@ -4078,11 +4151,11 @@
         objectiveVar := 4 }
     == .error (.impossible "optimizeFeasibleSystem: The objective mentions a variable id that the feasible system uses for a slack, artificial or objective variable. Build the feasible system with findFeasibleSolutionReserving, reserving the objective's variables.")
 
--- error-optimize-4
+-- error-optimize-4 (`errors.ghci`): a nonzero coefficient on the objective variable's id, next to a key with coefficient 0 on the slack variable's id
 #guard
   optimizeFeasibleSystem
       1000
-      (.max (varLitMap [(1, 1), (2, 0)]))
+      (.max (varLitMap [(1, 1), (2, 0), (3, 1)]))
       { dict := dict [(2, ⟨varLitMap [(1, -1)], 1⟩)]
         slackVars := [2]
         artificialVars := []
```

`Test/Total.lean` does not change. The 600 random systems agree: the amended
Haskell prints the planner's output, and the amended Lean gives the same
result on all 600 (no output from `lake env lean` on the generated file).

### Docs and records

Where the plan and its Revision 2 are superseded:

- `README.md`, "Agreement with the Haskell library": the counts become "420
  guards (343 in `Test/TwoPhase.lean`, 77 in `Test/Util.lean`), made from 394
  recorded runs". The plan's added sentence on a direct call of
  `optimizeFeasibleSystem` becomes: "… for an objective that has a nonzero
  coefficient on a slack, artificial or objective variable id of the feasible
  system."
- The plan's verification step 7: guard counts of `Test/TwoPhase.lean` are
  327, 327, 343.
- `Proofs/PhaseTwo.lean`, module doc, in the passages the plan already lists
  for rewriting: where it says phase two rejects an objective that "mentions"
  an allocated id, say "has a nonzero coefficient on"; under "How the proofs
  are organised", the objective row "reads no basic variable and not the
  objective variable" is still true, and a sentence says that the check and
  the lemmas speak of coefficients, so a key with coefficient 0 on any id is
  harmless.
- `haskell-expected/README.md` and the header of `errors.ghci`: the eight
  blocks and the sentences of the review's item 11 stand.
- The plan's "Decision on the fix", first bullet ("The check is on keys,
  coefficient 0 included"): replaced by the rule of this amendment. The reason
  it gave no longer holds: the Lean proofs do not need keys.
- **Commit message** of the Lean branch: the first bullet reads
  "optimizeFeasibleSystem throws .impossible when the objective has a nonzero
  coefficient on a slack, artificial or objective variable id of the feasible
  system", and the last "Record the Haskell's error for four such objectives
  and its answers for objectives with a coefficient 0 on such an id, and
  regenerate the guards".

---

## Cost, against the planner's stage 3

| | Files | Lines | Statements |
|---|---|---|---|
| Haskell source | `TwoPhase.hs` | +12 −6 (code: one line becomes three) | |
| Haskell tests | `TwoPhaseSpec.hs` | +15 −2 (one test replaced by three) | |
| Lean solver | `Solver/TwoPhase.lean` | +15 −12 (code: two lines become three) | 1 definition |
| Lean proofs | `Proofs/PhaseTwo.lean` | +96 −57 | 15 changed, 1 added, 1 deleted |
| Lean tests | two `.ghci` scripts, two `.out` files | +11 −1 in the scripts | 6 guards added, 1 changed |

Lean stage 3 was +181 −79 against stage 2; the amendment adds +111 −69 on top
of it, most of it the one substitution in hypotheses and doc comments.

Against the alternative of keeping the original rule: the amended rule costs
about a hundred lines of proof in one file and buys back every call that the
original rule would have broken without need.

## How to apply

Both scripts make exact text replacements and stop if a text is not found
once.

**Haskell** (scratch:
`/Users/junaid/Documents/personal/git/simplex-method/.local-reviews/followups/amendment/`):

- `hs_amend.py <dir> [src|tests|all]` applies on the planner's stage 3
  (`apply.py <dir> 3`, `apply_tests.py <dir> 3`). It also applies with the
  edit of the review's point 1 in place. `hs-src.diff` and `hs-test.diff` are
  the same edits as diffs.
- In the worktree the doc comment of `optimizeFeasibleSystem` also holds
  Revision 2's sentence "A key with coefficient 0 counts as a mention.", which
  the planner's scratch does not have. Delete it by hand; the script adds the
  sentence that replaces it.
- `run.sh` resets the copy and runs the formatter and the suite; `Fuzz5.hs`
  and `fuzz5.ghci` are the enumeration.

**Lean** (scratch: `docs/process/followups/amendment-scratch/`):

- `lean_amend.py <dir>` applies on the planner's stage 3 (`lean_c1.py`,
  `lean_c2.py`, `lean_c3.py`); `a.diff` is the same edit as a diff.
- `scripts_amend.py <haskell-expected dir>` applies on `scripts_c3.py`.
- `rebuild-amend.sh` rebuilds stage 3 from the base commit `b487869` and the
  amended stage from it, and writes the diffs, the build log, the inventories
  and `axioms-a.out` kept there. It does not touch the worktree's own `.lake`.
  The `build/` directory it makes was deleted; delete it again after a run.
- `haskell-out/a/` is what the amended recording scripts print on the amended
  Haskell. The implementor records again at the real commit.
- `make_amendment.py` wrote this file from `amendment.template.md`: the
  statements, the diffs and the listings are copied from the scratch work,
  not typed. Edit the template, not this file.

## Not done

- The module-doc prose of `Proofs/PhaseTwo.lean` was not rewritten in scratch;
  the passages are listed above. The doc comments of the changed declarations
  are in the scripts.
- The generator's mutation check (the plan's verification step 9) was not run
  on the six new guards.
- `hs_amend.py` was not run in the Haskell worktree, where an implementor is
  working; see the note on Revision 2's sentence.

No tracked file was edited, no git write was made, and no build ran in a
worktree's own `.lake` or `dist-newstyle`.
