import Scratch.Facts
import Scratch.Port

/-!
# Termination spec, review round 1: what is left to prove for the port

`Facts.lean` turns any `Correct` fueled solver into a sound total solver.
`Port.lean` proves one of the three fields of `Correct` for the port. Put
together: once the port is proved sound at every fuel and proved to terminate,
the total solver below is sound, with no further work.

This file needs `Facts.lean` and `Port.lean` as modules `Scratch.Facts` and
`Scratch.Port` of a project that has the port and `SpecTermination.lean`. See
`README.md`.
-/

open Linear.Simplex

/-- The port, searching for its own fuel, is a sound total solver, given the
two theorems still to be proved. -/
theorem port_total_sound (hsound : ∀ fuel, Sound (solve fuel)) (hterminates : Terminates solve) :
    Sound
      (TerminationReview.totalByDoubling solve hterminates
        TerminationReview.solve_fuelMonotone).toSolver :=
  TerminationReview.sound_totalByDoubling
    (h := ⟨hsound, hterminates, TerminationReview.solve_fuelMonotone⟩)

/-- And it gives the answers of the fueled port. -/
theorem port_total_agrees (hsound : ∀ fuel, Sound (solve fuel)) (hterminates : Terminates solve)
    {fuel : Nat} {domainMap : VarDomainMap} {objs : List ObjectiveFunction}
    {constraints : List PolyConstraint} {result : SimplexResult}
    (hr : solve fuel domainMap objs constraints = some result) :
    TerminationReview.totalByDoubling solve hterminates TerminationReview.solve_fuelMonotone
      domainMap objs constraints = result := by
  have h : Correct solve := ⟨hsound, hterminates, TerminationReview.solve_fuelMonotone⟩
  rw [TerminationReview.totalByDoubling_eq_totalOf h]
  exact TerminationReview.totalOf_agrees h hr

#print axioms port_total_sound
#print axioms port_total_agrees
