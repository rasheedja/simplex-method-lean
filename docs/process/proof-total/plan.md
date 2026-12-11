# Plan: the final theorems, and a solver with no fuel

Branch `proof/total`, stacked on `proof/bland`. Last branch of the
verification.

## Intention

State, in the library and with no hypothesis, the results the two
specifications were written for:

- the fueled port is totally correct: `solve_correct : Correct solve`;
- a solver with no fuel argument, `twoPhaseSimplexTotal`, and the project's end
  result as `SpecTermination.lean` names it:
  `twoPhaseSimplexTotal_sound : Sound twoPhaseSimplexTotal.toSolver`;
- the total solver's answer is the port's answer.

Nothing is left to prove: the plan reviewer of `proof/bland` compiled every
statement below against the library
(`docs/process/proof-bland/review-scratch/SolveCorrectOnSoundLibrary.lean`,
`Tail.lean.in`). This branch places them, rewrites the documentation that
becomes out of date, and adds tests that run the total solver.

## Deliverables

1. **`Linear/Simplex/Proofs/Termination.lean`** (edited). It imports
   `Proofs/SimplexPivotTermination.lean` and gains

   ```lean
   theorem solve_terminates : Terminates solve :=
     terminates_of_simplexPivot simplexPivot_terminates

   theorem solve_correct : Correct solve :=
     solve_correct_of_simplexPivot simplexPivot_terminates
   ```

   Its title, its "It proves two things, and leaves one open", its section
   "What is not proved" and the doc comment of `terminates_of_simplexPivot`
   are rewritten: termination is proved; the conditional theorems remain as
   the steps the proof goes through. `Proofs/Sound.lean`'s sentence "provided
   `simplexPivot` stops, which is not proved yet" is rewritten the same way.
   No statement or proof in either file changes.
2. **`Linear/Simplex/Solver/Total.lean`** (new): the function a user calls.

   ```lean
   /-- The two-phase simplex method with no fuel argument: it always answers. -/
   def twoPhaseSimplexTotal : TotalSolver :=
     SpecTerminationSanity.totalByDoubling solve solve_correct.terminates solve_correct.monotone

   theorem twoPhaseSimplexTotal_sound : Sound twoPhaseSimplexTotal.toSolver

   theorem twoPhaseSimplexTotal_agrees {fuel : Nat} {domainMap : VarDomainMap}
       {objs : List ObjectiveFunction} {constraints : List PolyConstraint} {result : SimplexResult}
       (h : solve fuel domainMap objs constraints = some result) :
       twoPhaseSimplexTotal domainMap objs constraints = result

   theorem exists_fuel_twoPhaseSimplex_eq_ok (domainMap : VarDomainMap)
       (objs : List ObjectiveFunction) (constraints : List PolyConstraint) :
       ∃ fuel, ∀ fuel', fuel ≤ fuel' →
         twoPhaseSimplex fuel' domainMap objs constraints =
           .ok (twoPhaseSimplexTotal domainMap objs constraints)
   ```

   The doc comment of `twoPhaseSimplexTotal` says how it runs: it tries fuel
   1, 2, 4, … and returns the first answer; the run that answers is executed
   twice (once by the search's test, once to return the result), which is a
   cost and not a correctness matter; the search stops by the termination
   proof, so `#print axioms` of the definition lists the standard axioms.
   The module doc is the page a user of the library reads first: what the
   function is, the three theorems about it in plain words, and where the
   specifications are.
3. **`Linear/Simplex/SpecTerminationSanity.lean`** (one sentence). Its header
   says "It adds nothing to the specification and no solver depends on it."
   That becomes false. The orchestrator authorises this one edit to a sanity
   file (not to a specification file): replace the sentence with "It adds
   nothing to the specification. One construction of it is used by a solver:
   the port's total solver is `totalByDoubling` applied to `solve`
   (`Solver/Total.lean`)." Nothing else in that file changes, and
   `Spec.lean`, `SpecSanity.lean`, `SpecTermination.lean` are not touched.
4. **Tests** (`Test/Total.lean`, imported by `Test.lean`): `#guard`s that run
   `twoPhaseSimplexTotal` and compare with the recorded Haskell results
   already used in `Test/TwoPhase.lean`: at least ten of its
   `twoPhaseSimplex` cases chosen across the groups (optimal, infeasible,
   unbounded, several objectives, each transform, the Bland cycling LP, a
   case needing artificial variables), each asserting
   `twoPhaseSimplexTotal dm objs cs == <the same expected SimplexResult>`.
   Expected values are copied from the existing guards, not recomputed.
5. **`Linear.lean`** imports `Solver/Total.lean` (after the proofs).
6. **`README.md`** at the repository root (new; the repository has none): what
   the library is (a Lean 4 port of the Haskell `simplex-method`, mirroring
   it function for function), what is proved, stated exactly and without
   overclaiming (soundness against `Spec.lean`; termination under Bland's
   rule; the total solver; that the Lean code is proved, and its agreement
   with the Haskell is tested, not proved: 329 recorded cases and the
   reviewers' side-by-side runs), what a reader must trust (`Spec.lean`,
   `SpecTermination.lean`, the types, Lean's kernel and three standard
   axioms), how to build and test (`nix develop -c lake build`,
   `lake build Test`), the layout of `Linear/Simplex/`, and a short usage
   example of `twoPhaseSimplexTotal`. No badges, no roadmap, no claims about
   performance.

## Rules

As for the other proof branches: core and `Std` only; no
`sorry`/`axiom`/`native_decide`/`unsafe`/`partial`; standard axioms only; no
warnings; `autoImplicit false`; doc comments; no git writes. Edits are limited
to the files named above. The definition `twoPhaseSimplexTotal` is exactly as
given.

## Verification and report

Clean-directory `nix develop -c lake build` and `lake build Test`; the
banned-word grep; a check file with `#check` and `#print axioms` for
`solve_correct`, `twoPhaseSimplexTotal_sound`, `twoPhaseSimplexTotal_agrees`,
`exists_fuel_twoPhaseSimplex_eq_ok`, output kept in
`docs/process/proof-total/axioms.out`; `git diff` showing the three spec files
unchanged. Report in `docs/process/proof-total/report.md`.

---

# Revision 2: changes agreed in plan review

The plan was reviewed by the termination branch's reviewer
(`docs/process/proof-bland/review-round1.md`, section "Review of the
final-branch plan", points P1 to P6, and its findings 1 to 7). Everything is
accepted. **Where this section and the text above differ, this section wins.**

1. **P1.** The README says "404 recorded cases (327 in `Test/TwoPhase.lean`,
   77 in `Test/Util.lean`)", not 329.
2. **P2.** `Proofs/SimplexPivot.lean` joins deliverable 1, comments only: the
   two replacements the review gives (lines 71 to 74 and 324 to 325).
3. **P3.** The seven comment findings of the termination review are applied
   here: `Proofs/SimplexPivotTermination.lean`, `Proofs/MapLemmas.lean`,
   `Proofs/Bland.lean`, comments only, exactly as each finding proposes. In
   `Proofs/Termination.lean` the code block under "What is proved" gains the
   two new statements, and the last paragraph of "What is not proved" (the
   three definitions a reader of the conditional theorems has to read) stays.
4. **P4.** The README also says: running compiled code trusts Lean's compiler
   and runtime, which nothing here verifies; and has a "not proved" list in
   its own words (no bound on running time beyond `2 ^ N` pivots for one run
   of the loop; which optimal point is reported when several exist; anything
   about `feasibleSystem` beyond `none`/`some`; agreement with the Haskell,
   which is tested). Its usage example is taken verbatim from a `#guard` of
   `Test/Total.lean`.
5. **P5.** Verification adds `solve_terminates` and the definition
   `twoPhaseSimplexTotal` to the `#print axioms` list; runs
   `docs/process/proof-bland/impl-review-scratch/Inventory.lean` on fd728b2
   and on the new head and compares (expected: nothing removed or changed;
   added `solve_terminates`, `solve_correct`, the definition, its three
   theorems, and generated auxiliaries); and the unchanged-files check also
   names `Types.lean`, `Util.lean`, `Solver/TwoPhase.lean`,
   `Test/TwoPhase.lean`, `Test/Util.lean`, `Test/Support.lean`, and shows the
   diff of `SpecTerminationSanity.lean` is the one sentence.
6. **P6, taken.** The definition is

   ```lean
   def twoPhaseSimplexTotal : TotalSolver :=
     SpecTerminationSanity.totalByDoubling solve solve_terminates solve_fuelMonotone
   ```

   so that the function a user reads depends on termination and monotonicity
   only, not on the soundness proof. `twoPhaseSimplexTotal_sound` is still
   `sound_totalByDoubling solve_correct`. This replaces the text the plan
   fixed "exactly as given".

Sources: the reviewer's `docs/process/proof-bland/impl-review-scratch/Total.lean`
and `TotalAlt.lean` compile every statement against fd728b2.
