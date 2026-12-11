import Linear.Simplex.Proofs.PhaseOneFinish
import Linear.Simplex.Proofs.PhaseOneStart

/-!
Plan review of `proof/sound`, round 1, point 1 (reviewer's scratch; not library code).

Question: are the four phase-one theorems the soundness assembly needs derivable from
`PhaseOneDefs.lean`, `PhaseOneFinish.lean`, `PhaseOneRows.lean`, `PhaseOneStart.lean` as
committed at bab42c3? This file imports those (and, through them, `SimplifySystem.lean`) and
NOT `Proofs/PhaseOne.lean`, and proves the four under the names and in the forms of
`docs/process/proof-sound/plan.md`, "What is used".

    nix develop -c lake env lean docs/process/proof-sound-check/FromFourFiles.lean

Expected: four `#print axioms` lines, standard axioms only.
-/

namespace Linear.Simplex

set_option autoImplicit false

open Std

section

variable {fuel : Nat} {reserved : TreeSet Var} {cs : List PolyConstraint}

theorem check_eq_of_nil (hcs : contradictingConstantConstraints cs = []) :
    findFeasibleSolutionReserving fuel reserved cs = runPhaseOne fuel reserved cs := by
  unfold findFeasibleSolutionReserving
  rw [hcs]

theorem check_eq_of_ne_nil (hcs : contradictingConstantConstraints cs ≠ []) :
    findFeasibleSolutionReserving fuel reserved cs = .ok none := by
  unfold findFeasibleSolutionReserving
  split
  · rfl
  · next h => exact absurd h hcs

/-- The two halves, joined: `phaseOneStart_ok`, `phaseOneStart_spec`, `runPhaseOne_eq`. -/
theorem check_run (reserved : TreeSet Var) {cs : List PolyConstraint}
    (hcs : contradictingConstantConstraints cs = []) :
    ∃ start, IsPhaseOneStart reserved cs start ∧
      ∀ fuel, runPhaseOne fuel reserved cs = phaseOneFinish fuel start := by
  obtain ⟨start, hstart⟩ := phaseOneStart_ok reserved cs
  exact ⟨start, phaseOneStart_spec hcs hstart, fun fuel => by rw [runPhaseOne_eq, hstart, ok_bind]⟩

/-- **"Infeasible" is true.** -/
theorem findFeasibleSolutionReserving_none
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok none) (y : Assignment) :
    ¬ NonnegSolution cs y := by
  by_cases hcs : contradictingConstantConstraints cs = []
  · obtain ⟨start, hstart, heq⟩ := check_run reserved hcs
    rw [check_eq_of_nil hcs, heq] at h
    exact phaseOneFinish_none hstart h y
  · exact fun hy => not_holds_of_contradictingConstantConstraints_ne_nil hcs y hy.2

/-- **"Feasible" comes with a represented system.** -/
theorem findFeasibleSolutionReserving_some {fs : FeasibleSystem}
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok (some fs)) :
    fs.Represents reserved cs := by
  by_cases hcs : contradictingConstantConstraints cs = []
  · obtain ⟨start, hstart, heq⟩ := check_run reserved hcs
    rw [check_eq_of_nil hcs, heq] at h
    exact phaseOneFinish_some hstart h
  · rw [check_eq_of_ne_nil hcs] at h
    cases h

/-- **The only error of phase one is running out of fuel.** -/
theorem findFeasibleSolutionReserving_error {err : SolverError}
    (h : findFeasibleSolutionReserving fuel reserved cs = .error err) : err = .outOfFuel := by
  by_cases hcs : contradictingConstantConstraints cs = []
  · obtain ⟨start, hstart, heq⟩ := check_run reserved hcs
    rw [check_eq_of_nil hcs, heq] at h
    exact (phaseOneFinish_error hstart h).1
  · rw [check_eq_of_ne_nil hcs] at h
    cases h

/-- Phase one answers with every fuel with which its one run of `simplexPivot` answers. -/
theorem exists_dict_findFeasibleSolutionReserving_ok (reserved : TreeSet Var)
    (cs : List PolyConstraint) :
    ∃ (z : Var) (d : Dict), d.Feasible z ∧ z ∈ d ∧
      ∀ fuel, (∃ r, simplexPivot fuel z d = .ok r) →
        ∃ o, findFeasibleSolutionReserving fuel reserved cs = .ok o := by
  by_cases hcs : contradictingConstantConstraints cs = []
  · obtain ⟨start, hstart, heq⟩ := check_run reserved hcs
    refine ⟨start.objectiveVar, phase1System start, hstart.feasible_phase1System,
      TreeMap.mem_insert_self, fun fuel ⟨r, hr⟩ => ?_⟩
    rw [check_eq_of_nil hcs, heq]
    cases hfin : phaseOneFinish fuel start with
    | ok o => exact ⟨o, rfl⟩
    | error err =>
      have hrun := (phaseOneFinish_error hstart hfin).2
      rw [hr] at hrun
      cases hrun
  · -- no run is made; any feasible dictionary with its objective row will do: the one row 0 = 0
    have hempty : Dict.Feasible 0 (∅ : Dict) :=
      ⟨fun v row hrow => absurd (mem_of_getElem?_eq_some hrow) TreeMap.not_mem_emptyc,
        fun v row hrow => absurd (mem_of_getElem?_eq_some hrow) TreeMap.not_mem_emptyc⟩
    exact ⟨0, (∅ : Dict).insert 0 { varMapSum := ∅, constant := 0 },
      hempty.insert_objective (fun b _ => coeff_empty b) (coeff_empty 0)
        (fun w r hw => absurd (mem_of_getElem?_eq_some hw) TreeMap.not_mem_emptyc),
      TreeMap.mem_insert_self, fun fuel _ => ⟨none, check_eq_of_ne_nil hcs⟩⟩

end

end Linear.Simplex

open Linear.Simplex in
#print axioms findFeasibleSolutionReserving_none
open Linear.Simplex in
#print axioms findFeasibleSolutionReserving_some
open Linear.Simplex in
#print axioms findFeasibleSolutionReserving_error
open Linear.Simplex in
#print axioms exists_dict_findFeasibleSolutionReserving_ok
