import Linear.Simplex.SpecTermination
import Linear.Simplex.SpecSanity

/-!
# Checked facts about the termination specification

`SpecTermination.lean`, like `Spec.lean`, has to be read and agreed with by a
human. This file helps with that reading. It adds nothing to the
specification. Every statement below is a fact *about* the definitions in
`SpecTermination.lean`, and Lean has checked each one, so the reader need not
take it on trust. Nothing here is about a particular solver.

How to read it: look only at the statements (the text between `theorem` and
`:=`), not at the proofs after `:=`. If the file compiles, the statements are
true. A statement `¬ Correct s` says the solver `s` is rejected by the
specification.

Contents:

* A correct solver has exactly one answer per problem, and gives it from some
  amount of fuel on.
* Wrong solvers are rejected, so the specification is not vacuous.
* A sound total solver is a correct solver that ignores its fuel.
-/

namespace Linear.Simplex.SpecTerminationSanity

/-! ## One answer per problem

`Correct` pins down a unique answer for each problem, and `FuelMonotone` alone
is what does it. -/

/-- Two answers to the same problem, at any two amounts of fuel, are equal. -/
theorem answer_unique {solve : FueledSolver} (h : FuelMonotone solve)
    {domainMap : VarDomainMap} {objs : List ObjectiveFunction} {constraints : List PolyConstraint}
    {fuel₁ fuel₂ : Nat} {result₁ result₂ : SimplexResult}
    (h₁ : solve fuel₁ domainMap objs constraints = some result₁)
    (h₂ : solve fuel₂ domainMap objs constraints = some result₂) : result₁ = result₂ := by
  have a := h domainMap objs constraints fuel₁ (max fuel₁ fuel₂) result₁ h₁ (Nat.le_max_left ..)
  have b := h domainMap objs constraints fuel₂ (max fuel₁ fuel₂) result₂ h₂ (Nat.le_max_right ..)
  rw [a] at b
  exact Option.some.inj b

/-- A correct solver has exactly one answer per problem: some fuel gives it, and
no fuel gives a different one. -/
theorem correct_exactly_one_answer {solve : FueledSolver} (h : Correct solve)
    (domainMap : VarDomainMap) (objs : List ObjectiveFunction) (constraints : List PolyConstraint) :
    ∃ result, (∃ fuel, solve fuel domainMap objs constraints = some result) ∧
      ∀ fuel' result', solve fuel' domainMap objs constraints = some result' → result' = result := by
  obtain ⟨fuel, result, hr⟩ := h.terminates domainMap objs constraints
  exact ⟨result, ⟨fuel, hr⟩, fun _ _ hr' => answer_unique h.monotone hr' hr⟩

/-- From some amount of fuel on, a correct solver always gives that answer. -/
theorem correct_eventually_constant {solve : FueledSolver} (h : Correct solve)
    (domainMap : VarDomainMap) (objs : List ObjectiveFunction) (constraints : List PolyConstraint) :
    ∃ fuel result, ∀ fuel', fuel ≤ fuel' → solve fuel' domainMap objs constraints = some result := by
  obtain ⟨fuel, result, hr⟩ := h.terminates domainMap objs constraints
  exact ⟨fuel, result, fun fuel' hle => h.monotone domainMap objs constraints fuel fuel' result hr hle⟩

/-! ## The specification is not vacuous: wrong solvers are rejected -/

/-- A solver that never answers does not terminate. -/
theorem not_terminates_never : ¬ Terminates (fun _ _ _ _ => none) := by
  intro h
  obtain ⟨_, _, hr⟩ := h ⟨∅⟩ [] []
  cases hr

/-- A solver that always answers "infeasible" is not `Correct`. -/
theorem not_correct_alwaysInfeasible :
    ¬ Correct (fun _ _ _ _ => some ⟨none, [], [], ∅⟩) :=
  fun h => SpecSanity.not_sound_alwaysInfeasible (h.sound 0)

/-! ## A sound total solver is a correct solver -/

/-- A sound total solver is a correct fueled solver that ignores its fuel. So
`Sound` of a total solver claims no less than `Correct` of a fueled one. -/
theorem correct_of_sound_total {total : TotalSolver} (h : Sound total.toSolver) :
    Correct (fun _ => total.toSolver) where
  sound := fun _ => h
  terminates := fun _ _ _ => ⟨0, _, rfl⟩
  monotone := fun _ _ _ _ _ _ hr _ => hr

end Linear.Simplex.SpecTerminationSanity
