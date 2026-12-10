# Plan: more fuel never changes an answer

Branch `proof/fuel`, stacked on `proof/linear-expr`. Small branch.

## Intention

Prove the `monotone` field of `Correct` (`SpecTermination.lean`) for the port,
`FuelMonotone solve`, and the corollary the owner asked for: if the solver
terminates, then at every amount of fuel the only error it can report is
running out of fuel, never an "impossible" state.

Both were already proved in scratch files by two reviewers working
independently. This branch turns those proofs into part of the development.
No algorithm or spec file changes.

Sources (committed on this branch under `docs/process/`):
- `termination-spec/scratch/Port.lean` (spec reviewer): `Refines`, its `refl`,
  `bind` and `mapM` lemmas, `simplexPivot_refines` up to
  `twoPhaseSimplex_refines`, `solve_eq_some_iff`, `solve_fuelMonotone`,
  `impossible_persists`, `only_error_is_outOfFuel`.
- `port-two-phase/review-scratch/prove/Prove.lean` (port reviewer): the same
  monotonicity by another route, and the three `Except` bind lemmas it says
  core lacks.

## Deliverables

### `Linear/Simplex/Proofs/ExceptLemmas.lean`

The small `Except` facts later branches will need repeatedly, stated
generically (any error type): `bind` against `.ok` and `.error` (inversion:
`(a >>= k) = .ok b ↔ ∃ x, a = .ok x ∧ k x = .ok b`, and the error form),
`pure`/`throw` reductions, `toOption = some b ↔ _ = .ok b`,
`List.mapM` in `Except` returning `.ok` (inversion giving a pointwise
statement and equal lengths), `List.foldlM` in `Except` (`nil`/`cons`
inversion). Lift what the two scratch files have; add the rest.

### `Linear/Simplex/Proofs/Fuel.lean`

```lean
/-- `b` is `a` given more fuel: the same outcome, unless `a` ran out of fuel. -/
def Refines {α : Type} (a b : Except SolverError α) : Prop := a = b ∨ a = .error .outOfFuel
```
(use the scratch definition if it differs; say so), then, for
`fuel ≤ fuel'`:

1. `simplexPivot_refines`, `runPhaseOne_refines`,
   `findFeasibleSolutionReserving_refines`, `findFeasibleSolution_refines`,
   `optimizeFeasibleSystem_refines`, `optimizeAllObjectives_refines`,
   `twoPhaseSimplex_refines`: each fueled function at `fuel` is refined by
   itself at `fuel'`.
2. The plain consequences, which later proofs will use more than `Refines`:
   for each function above, `f fuel args = .ok r → f fuel' args = .ok r`, and
   `f fuel args = .error (.impossible m) → f fuel' args = .error (.impossible m)`.
3. `solve_eq_some_iff : solve fuel dm objs cs = some r ↔ twoPhaseSimplex fuel dm objs cs = .ok r`.
4. `solve_fuelMonotone : FuelMonotone solve`.
5. `only_error_is_outOfFuel : Terminates solve → ∀ fuel dm objs cs e,
   twoPhaseSimplex fuel dm objs cs = .error e → e = .outOfFuel`.
6. `simplexPivot_zero : simplexPivot 0 v d = .error .outOfFuel`, and the
   one-step unfolding of `simplexPivot (fuel + 1) v d` as an equation a later
   proof can rewrite with.

### Wiring

`Linear.lean` imports both modules.

## Rules

As for `proof/linear-expr` (its plan's "Rules" and Revision 2 items 5 and 6):
core and `Std` only, no `sorry`/`axiom`/`native_decide`/`unsafe`/`partial`,
standard axioms only, no warnings, `autoImplicit false`, doc comment on every
theorem. `Solver/TwoPhase.lean`, `Util.lean`, the spec files and `Test/` are
not edited. If a solver definition's shape makes a proof awkward, say so in
the report; do not reshape it.

## Out of scope

`Terminates solve` itself (Bland's rule); anything about what the answers
mean.

## Verification and report

Clean-directory `nix develop -c lake build` and `lake build Test`; banned-word
grep; `#print axioms` for every new theorem in
`docs/process/proof-fuel/axioms.out`. Report in
`docs/process/proof-fuel/report.md`: every statement, deviations, what was
lifted from which scratch file and what is new. No git writes.

---

# Revision 2: changes agreed in plan review round 1

Every point of `plan-review-round1.md` is accepted as proposed; its exact
statements are the deliverables. **Where this section and the text above
differ, this section wins.**

1. **Sources.** `Port.lean` states its theorems against local copies of
   `FuelMonotone`/`Terminates`; delete the copies and import
   `SpecTermination.lean`. Lift the `Refines` route only, not `Prove.lean`'s
   section 4. Do not lift `bind_congr_ok`, `mapM_congr_ok`, or the lemmas
   already in `MapLemmas.lean`.
2. **Item 1** gains `optimizeOne_refines`. `findFeasibleSolution_refines` and
   `optimizeAllObjectives_refines` are new, not lifted.
3. **`Fuel.lean` also lists** `Refines.refl`, `Refines.bind`, `mapM_refines`,
   `Refines.eq_ok`, `Refines.eq_impossible`, `Refines.eq_outOfFuel`. The
   docstring of `Refines` says it is not symmetric and says nothing about `b`
   when `a` ran out of fuel.
4. **Item 2** becomes: for each function of item 1 (including `optimizeOne`),
   `f fuel args = .ok r → f fuel' args = .ok r`; and for `twoPhaseSimplex`
   only, the `impossible` form (`impossible_persists`).
5. **Added:** `twoPhaseSimplex_ok_unique` (no order hypothesis on the fuels).
6. **`ExceptLemmas.lean`** is the review's point 6 in full: the plan's list
   with the exact statements given there (`pure_eq` and `throw_eq` not
   `@[simp]`), the eight `mapM` lemmas, the two `foldlM` invariant lemmas,
   `toOption_eq_none`, `eq_ok_or_eq_error`. `mapAccumLM_eq_ok_of_forall` goes
   in `MapLemmas.lean`, next to the other `mapAccumLM` lemmas.
7. **Item 6** is `simplexPivot_zero`, `simplexPivot_succ` ending in the bind,
   and the four conditional equations, as the review states them.

The reviewer's `scratch/PlanReview.lean` proves every statement of the plan
and of the review against the real definitions; start from it.
