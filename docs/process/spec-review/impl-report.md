# Implementation report: spec review round 1 changes applied

All three steps of `impl-brief.md` are done. The build is clean under both
`Var = Int` and `Var = Nat`: no errors, no warnings, no `sorry`, no new
`axiom`. Nothing is committed. `Types.lean` is unchanged (`git status` lists
only the three files below).

| File | Change |
| --- | --- |
| `Linear/Simplex/Spec.lean` | `keys` field added to `Sound` after `optimal`; doc comments of `Sound`, `Feasible`, `Solver` replaced; one sentence in the header pointing to `SpecSanity.lean` |
| `Linear/Simplex/SpecSanity.lean` | new, from `scratch/Sanity.lean` plus the junk solver from `scratch/Weak.lean` |
| `Linear.lean` | `import Linear.Simplex.SpecSanity` added |

## Decisions for you to check

- **The junk solver's old soundness theorem is kept, restated.**
  `junkSolver_sound` can no longer be true, so it became
  `junkSolver_soundExceptKeys`: the junk solver satisfies every field of
  `Sound` other than `keys`. To state that, the file has a structure
  `SoundExceptKeys` that copies those five fields. So that the copy cannot
  drift from `Sound` unnoticed, `sound_iff_soundExceptKeys_and_keys` proves
  `Sound solve ↔ SoundExceptKeys solve ∧ (the keys condition)`. The
  structure and the iff are two declarations neither scratch file had. If you
  would sooner not carry a copy of the fields, drop the three together;
  `junkSolver_not_sound` does not depend on them.
- **`junkSolver_not_soundWithKeys` is now `junkSolver_not_sound`**, stating
  `¬ Sound junkSolver`. `SoundWithKeys` is gone.
- **Namespace is `Linear.Simplex.SpecSanity`** (the scratch files used
  `SpecReview`). The helper definitions (`emptyDomains`, `anySystem`,
  `junkSystem`, `FeasiblePlain`, ...) therefore stay out of `Linear.Simplex`.
- **The `#print axioms` lines at the end of `Sanity.lean` are not in the new
  file**, so the build prints nothing. I ran them from a scratch file instead
  (output below).
- **`Weak.lean` had its own copy of `evalLinear_empty`.** It is dropped; the
  junk proofs use the one from `Sanity.lean`. Its other helpers
  (`junkSolver_eq_some`, `feasible_emptyObjective`) are kept because the junk
  proofs need them.

Every theorem and `example` of `Sanity.lean` is kept with its statement and
proof unchanged.

## Diff of `Spec.lean`

```diff
diff --git a/Linear/Simplex/Spec.lean b/Linear/Simplex/Spec.lean
index aac10cb..5251e48 100644
--- a/Linear/Simplex/Spec.lean
+++ b/Linear/Simplex/Spec.lean
@@ -5,7 +5,9 @@ import Linear.Simplex.Types
 
 What it means for a solver to be *sound*. This file contains no algorithm and
 no proofs: it is the part of the development a human has to read and agree
-with. Everything else is checked by Lean against it.
+with. Everything else is checked by Lean against it. The machine-checked facts
+about these definitions (what each one means, what `Sound` implies and which
+wrong solvers it rejects) are in `SpecSanity.lean`.
 -/
 
 namespace Linear.Simplex
@@ -42,8 +44,15 @@ def Mentions (objs : List ObjectiveFunction) (constraints : List PolyConstraint)
   (∃ obj ∈ objs, var ∈ obj.objective) ∨ (∃ c ∈ constraints, var ∈ c.lhs)
 
 /-- `x` is a feasible point of the problem: every constraint holds and every
-mentioned variable is within its domain. The domain of a variable that the
-problem never mentions is ignored. -/
+mentioned variable is within its domain.
+
+"Mentioned" means a key of some constraint or of any objective passed in the
+same call (see `Mentions`). So all objectives of a call share one feasible set,
+and a bound on a variable that only an objective mentions is enforced.
+
+The domain of a variable that the problem never mentions is ignored, even an
+empty one (lower bound above upper bound). That case aside, this is textbook
+feasibility: `feasiblePlain_of_feasible` in `SpecSanity.lean`. -/
 def Feasible (domainMap : VarDomainMap) (objs : List ObjectiveFunction)
     (constraints : List PolyConstraint) (x : Assignment) : Prop :=
   (∀ c ∈ constraints, c.Holds x) ∧
@@ -76,12 +85,18 @@ def IsUnbounded (domainMap : VarDomainMap) (objs : List ObjectiveFunction)
     (constraints : List PolyConstraint) (obj : ObjectiveFunction) : Prop :=
   ∀ bound, ∃ y, Feasible domainMap objs constraints y ∧ obj.Beats y bound
 
-/-- The shape of `twoPhaseSimplex`, without logging. `none` means the solver
-gave up (ran out of fuel); a solver proved terminating never returns it. -/
+/-- The shape of `twoPhaseSimplex`, without logging. `none` means no answer: the
+solver ran out of fuel, or reached a state the Haskell treats as impossible (an
+`error` call). A solver proved terminating never returns it. -/
 abbrev Solver :=
   VarDomainMap → List ObjectiveFunction → List PolyConstraint → Option SimplexResult
 
-/-- Every answer the solver gives is true. -/
+/-- Every answer the solver gives is true.
+
+Not claimed: that the solver answers at all (`none` is always allowed); which
+optimal point is reported when several exist; anything about the contents of
+`feasibleSystem` beyond `none`/`some` (it describes the solver's internal,
+transformed problem, not the caller's). -/
 structure Sound (solve : Solver) : Prop where
   /-- "Infeasible" means there is no feasible point. -/
   infeasible : ∀ domainMap objs constraints result,
@@ -103,6 +118,11 @@ structure Sound (solve : Solver) : Prop where
     solve domainMap objs constraints = some result →
     ∀ r ∈ result.objectiveResults, ∀ varValMap, r.outcome = .optimal varValMap →
     IsOptimal domainMap objs constraints r.objectiveFunction (assignmentOf varValMap)
+  /-- An optimal answer assigns values only to variables the problem mentions. -/
+  keys : ∀ domainMap objs constraints result,
+    solve domainMap objs constraints = some result →
+    ∀ r ∈ result.objectiveResults, ∀ varValMap, r.outcome = .optimal varValMap →
+    ∀ var ∈ varValMap, Mentions objs constraints var
   /-- "Unbounded" means feasible points reach arbitrarily good objective values. -/
   unbounded : ∀ domainMap objs constraints result,
     solve domainMap objs constraints = some result →
```

## Declarations in `SpecSanity.lean`

All names are in the namespace `Linear.Simplex.SpecSanity`.

Theorems (31):

| Section | Theorems |
| --- | --- |
| `evalLinear` means what its doc comment says | `foldl_add_eq_sum`, `evalLinear_eq_sum`, `evalLinear_empty`, `evalLinear_congr` |
| Consequences of `Sound` | `results_nil_of_infeasible`, `not_isUnbounded_of_isOptimal`, `not_infeasible_of_feasible` |
| Wrong solvers are rejected | `sound_none`, `feasible_trivial`, `not_sound_alwaysInfeasible`, `not_sound_alwaysUnbounded`, `not_sound_noResults` |
| A solver rejected only by `keys` (new section) | `junkSolver_eq_some`, `feasible_emptyObjective`, `sound_iff_soundExceptKeys_and_keys`, `junkSolver_soundExceptKeys`, `junkSolver_not_sound` |
| `Feasible` and the textbook notion | `feasible_of_feasiblePlain`, `holds_congr`, `feasiblePlain_of_feasible`, `empty_domain_of_unmentioned_var_ignored` |
| Each small definition pinned down | `perm_sum_eq`, `evalLinear_insert`, `assignmentOf_of_not_mem`, `domainOf_of_not_mem`, `contains_unbounded`, `contains_nonNegative`, `contains_boundedRange`, `not_contains_of_lt` |
| `=` on maps is not "same entries" | `same_entries`, `not_equal` |

Definitions and structures (10): `emptyDomains`, `anySystem`, `junkSystem`,
`junkMap`, `junkSolver`, `SoundExceptKeys`, `FeasiblePlain`, `rootKey`,
`oneThenTwo`, `twoThenOne`.

Unnamed `example`s (10): the worked `evalLinear` example, the zero-coefficient
example, three for `Holds`, two for `NoWorse`, two for `Beats`, and the junk
solver's answer to "maximise nothing, subject to nothing".

## Build results

Command: `nix develop -c lake build`, from the worktree root.

`Var = Int` (this branch), full rebuild after touching `Types.lean`:

```
Build completed successfully (10 jobs).
```

`Var = Nat` (`abbrev Var := Nat` in `Types.lean`, temporarily):

```
✔ [2/10] Built Linear.Simplex.Types (300ms)
✔ [4/10] Built Linear.Simplex.Spec (187ms)
✔ [6/10] Built Linear.Simplex.SpecSanity (271ms)
✔ [8/10] Built Linear (170ms)
Build completed successfully (10 jobs).
```

`Var = Int` again after switching back:

```
✔ [2/10] Built Linear.Simplex.Types (310ms)
✔ [4/10] Built Linear.Simplex.Spec (189ms)
✔ [6/10] Built Linear.Simplex.SpecSanity (257ms)
✔ [8/10] Built Linear (196ms)
Build completed successfully (10 jobs).
```

No warning lines in any of the three. The only other output was Nix's own
"Git tree is dirty" notice, which is about the uncommitted files.

## `#print axioms`

Run from a scratch file that imports `Linear`, under both `Var` types. I
checked 15 theorems; all 15 give the same three standard axioms under both
types. Three of them:

```
'Linear.Simplex.SpecSanity.evalLinear_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Linear.Simplex.SpecSanity.junkSolver_not_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Linear.Simplex.SpecSanity.feasiblePlain_of_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The other twelve: `evalLinear_congr`, `evalLinear_insert`,
`results_nil_of_infeasible`, `not_isUnbounded_of_isOptimal`,
`not_sound_alwaysInfeasible`, `not_sound_alwaysUnbounded`,
`not_sound_noResults`, `sound_iff_soundExceptKeys_and_keys`,
`junkSolver_soundExceptKeys`, `empty_domain_of_unmentioned_var_ignored`,
`same_entries`, `not_equal`.
