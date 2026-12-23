import Linear.Simplex.Proofs.SimplifySystem
import Linear.Simplex.Proofs.PhaseOneFinish
import Linear.Simplex.Proofs.PhaseOneStart

/-!
# Phase one gives true answers

`findFeasibleSolutionReserving fuel reserved cs` answers `none`
("infeasible"), `some fs` ("feasible, and here is a dictionary to optimise
over") or an error. This file proves that, for a constraint list `cs` over
non-negative variables, the first two answers are true and the only error is
running out of fuel. There is no hypothesis on `cs`, `reserved` or `fuel`.

## The main theorems

```
theorem findFeasibleSolutionReserving_none
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok none) (y : Assignment) :
    ¬ NonnegSolution cs y

theorem findFeasibleSolutionReserving_some
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok (some fs)) :
    fs.Represents reserved cs

theorem findFeasibleSolutionReserving_error
    (h : findFeasibleSolutionReserving fuel reserved cs = .error err) : err = .outOfFuel

theorem exists_dict_findFeasibleSolutionReserving_ok (reserved : TreeSet Var)
    (cs : List PolyConstraint) :
    ∃ (z : Var) (d : Dict), d.Feasible z ∧ z ∈ d ∧
      ∀ fuel, (∃ r, simplexPivot fuel z d = .ok r) →
        ∃ o, findFeasibleSolutionReserving fuel reserved cs = .ok o
```

`NonnegSolution` and `FeasibleSystem.Represents` are defined in
`Proofs/PhaseOneDefs.lean`, with what each field of `Represents` is for. A
represented system has a solution
(`FeasibleSystem.Represents.exists_nonnegSolution`), so "feasible" is true as
well as useful. The first three, and `_objective_mem_iff`, hold for
`findFeasibleSolution`, which reserves no id.

## The errors

`findFeasibleSolutionReserving_error` covers every "impossible" error on the
paths of phase one: the three of `toTableauRow`; "objective row missing after
phase one"; "objective RHS is positive"; "objective is unbounded in phase
one"; "artificial basic variable is nonzero" of `removeBasic`; the two of
`pivot` as `removeBasic` calls it; and, through `simplexPivot_error`, the two
of `pivot` and the one of `simplexPivot` inside the phase-one run. The errors
of `pivot` and `simplexPivot` can also be reached from phase two, which has to
exclude them on its own path.

The form the termination proof uses is
`exists_dict_findFeasibleSolutionReserving_ok`. "The only error is
`.outOfFuel`" does not say that phase one ever answers. The fourth theorem
reduces that to `simplexPivot`: phase one makes at most one run of it, on a
feasible dictionary that has its objective row and is fixed by the problem
before the fuel is chosen, and it answers with every fuel with which that run
answers.

## How the proofs are organised

`runPhaseOne` is `phaseOneStart` followed by `phaseOneFinish`
(`runPhaseOne_eq`). `Proofs/PhaseOneStart.lean` proves that the first half
answers and that its answer satisfies `IsPhaseOneStart`;
`Proofs/PhaseOneFinish.lean` proves the three statements of the second half
from `IsPhaseOneStart`. `exists_isPhaseOneStart_runPhaseOne_eq` puts the two
together, and it is the only statement of this file that mentions a
definition of the proofs. `findFeasibleSolutionReserving` then adds one case:
a constant constraint that cannot hold, where the answer is "infeasible"
without a run (`not_holds_of_contradictingConstantConstraints_ne_nil` of
`Proofs/SimplifySystem.lean`).

## Conventions

No lemma here is `@[simp]`, and an argument that a hypothesis determines is
implicit.
-/

namespace Linear.Simplex

set_option autoImplicit false

open Std

/-! ## `runPhaseOne`

Under the hypothesis that `findFeasibleSolutionReserving` has established: no
constant constraint contradicts. -/

section RunPhaseOne

variable {fuel : Nat} {reserved : TreeSet Var} {cs : List PolyConstraint}

/-- `runPhaseOne` is its second half on a start state that satisfies
`IsPhaseOneStart` and does not depend on the fuel. The two halves of the
proof meet here; the theorems below cite this and the theorems of
`Proofs/PhaseOneFinish.lean`. -/
theorem exists_isPhaseOneStart_runPhaseOne_eq (reserved : TreeSet Var) {cs : List PolyConstraint}
    (hcs : contradictingConstantConstraints cs = []) :
    ∃ start, IsPhaseOneStart reserved cs start ∧
      ∀ fuel, runPhaseOne fuel reserved cs = phaseOneFinish fuel start := by
  obtain ⟨start, hstart⟩ := phaseOneStart_ok reserved cs
  refine ⟨start, phaseOneStart_spec hcs hstart, fun fuel => ?_⟩
  rw [runPhaseOne_eq, hstart, ok_bind]

/-- "Feasible" from `runPhaseOne` comes with a represented system. -/
theorem runPhaseOne_some (hcs : contradictingConstantConstraints cs = []) {fs : FeasibleSystem}
    (h : runPhaseOne fuel reserved cs = .ok (some fs)) : fs.Represents reserved cs := by
  obtain ⟨start, hstart, heq⟩ := exists_isPhaseOneStart_runPhaseOne_eq reserved hcs
  exact phaseOneFinish_some hstart ((heq fuel).symm.trans h)

/-- "Infeasible" from `runPhaseOne` is true. -/
theorem runPhaseOne_none (hcs : contradictingConstantConstraints cs = [])
    (h : runPhaseOne fuel reserved cs = .ok none) (y : Assignment) : ¬ NonnegSolution cs y := by
  obtain ⟨start, hstart, heq⟩ := exists_isPhaseOneStart_runPhaseOne_eq reserved hcs
  exact phaseOneFinish_none hstart ((heq fuel).symm.trans h) y

/-- The only error of `runPhaseOne` is running out of fuel. -/
theorem runPhaseOne_error (hcs : contradictingConstantConstraints cs = []) {err : SolverError}
    (h : runPhaseOne fuel reserved cs = .error err) : err = .outOfFuel := by
  obtain ⟨start, hstart, heq⟩ := exists_isPhaseOneStart_runPhaseOne_eq reserved hcs
  exact (phaseOneFinish_error hstart ((heq fuel).symm.trans h)).1

end RunPhaseOne

/-! ## `findFeasibleSolutionReserving`

It answers "infeasible" at once when a constant constraint contradicts, and
runs `runPhaseOne` otherwise. The two equations below are the only places
outside `Proofs/Fuel.lean` where it is unfolded. -/

section Reserving

variable {fuel : Nat} {reserved : TreeSet Var} {cs : List PolyConstraint}

/-- With no contradicting constant constraint, `findFeasibleSolutionReserving`
is `runPhaseOne`. -/
theorem findFeasibleSolutionReserving_eq_of_nil (hcs : contradictingConstantConstraints cs = []) :
    findFeasibleSolutionReserving fuel reserved cs = runPhaseOne fuel reserved cs := by
  unfold findFeasibleSolutionReserving
  rw [hcs]

/-- With a contradicting constant constraint, `findFeasibleSolutionReserving`
answers "infeasible", whatever the fuel. -/
theorem findFeasibleSolutionReserving_eq_of_ne_nil
    (hcs : contradictingConstantConstraints cs ≠ []) :
    findFeasibleSolutionReserving fuel reserved cs = .ok none := by
  unfold findFeasibleSolutionReserving
  split
  · rfl
  · next h => exact absurd h hcs

/-- **"Infeasible" is true**: no assignment that is non-negative at every
variable satisfies the constraints. -/
theorem findFeasibleSolutionReserving_none
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok none) (y : Assignment) :
    ¬ NonnegSolution cs y := by
  by_cases hcs : contradictingConstantConstraints cs = []
  · rw [findFeasibleSolutionReserving_eq_of_nil hcs] at h
    exact runPhaseOne_none hcs h y
  · exact fun hy => not_holds_of_contradictingConstantConstraints_ne_nil hcs y hy.2

/-- **"Feasible" comes with a represented system**: the returned
`FeasibleSystem` is a faithful dictionary form of the constraints, in the form
phase two needs. In particular the constraints have a solution
(`FeasibleSystem.Represents.exists_nonnegSolution`). -/
theorem findFeasibleSolutionReserving_some {fs : FeasibleSystem}
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok (some fs)) :
    fs.Represents reserved cs := by
  by_cases hcs : contradictingConstantConstraints cs = []
  · rw [findFeasibleSolutionReserving_eq_of_nil hcs] at h
    exact runPhaseOne_some hcs h
  · rw [findFeasibleSolutionReserving_eq_of_ne_nil hcs] at h
    cases h

/-- The returned dictionary has a row for the objective variable exactly when
there are artificial variables: the phase-one objective row is left in it.
Phase two inserts its own row over it either way, so nothing depends on this;
it is on record for a reader of the returned dictionary. -/
theorem findFeasibleSolutionReserving_objective_mem_iff {fs : FeasibleSystem}
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok (some fs)) :
    fs.objectiveVar ∈ fs.dict ↔ fs.artificialVars ≠ [] := by
  by_cases hcs : contradictingConstantConstraints cs = []
  · rw [findFeasibleSolutionReserving_eq_of_nil hcs] at h
    obtain ⟨start, hstart, heq⟩ := exists_isPhaseOneStart_runPhaseOne_eq reserved hcs
    exact phaseOneFinish_objective_mem_iff hstart ((heq fuel).symm.trans h)
  · rw [findFeasibleSolutionReserving_eq_of_ne_nil hcs] at h
    cases h

/-- **The only error of phase one is running out of fuel.** None of the
"impossible" errors on its paths is reached; the module doc lists them. -/
theorem findFeasibleSolutionReserving_error {err : SolverError}
    (h : findFeasibleSolutionReserving fuel reserved cs = .error err) : err = .outOfFuel := by
  by_cases hcs : contradictingConstantConstraints cs = []
  · rw [findFeasibleSolutionReserving_eq_of_nil hcs] at h
    exact runPhaseOne_error hcs h
  · rw [findFeasibleSolutionReserving_eq_of_ne_nil hcs] at h
    cases h

/-- There is a feasible dictionary that has its objective row: one row
`0 = 0` under the objective variable. For a problem on which phase one makes
no run of `simplexPivot`, where any such dictionary will do. -/
theorem exists_feasible_mem : ∃ (z : Var) (d : Dict), d.Feasible z ∧ z ∈ d := by
  have hempty : Dict.Feasible 0 (∅ : Dict) :=
    ⟨fun v row hrow => absurd (mem_of_getElem?_eq_some hrow) TreeMap.not_mem_emptyc,
      fun v row hrow => absurd (mem_of_getElem?_eq_some hrow) TreeMap.not_mem_emptyc⟩
  exact ⟨0, (∅ : Dict).insert 0 { varMapSum := ∅, constant := 0 },
    hempty.insert_objective (fun b _ => coeff_empty b) (coeff_empty 0)
      (fun w r hw => absurd (mem_of_getElem?_eq_some hw) TreeMap.not_mem_emptyc),
    TreeMap.mem_insert_self⟩

/-- **Phase one answers with every fuel with which `simplexPivot` answers on
one dictionary**, which is feasible, has its objective row, and is fixed by
the problem before the fuel is chosen. When phase one runs `simplexPivot`, it
is the dictionary of that run; otherwise any such dictionary will do. So a
proof that `simplexPivot` stops on every such dictionary gives a fuel with
which phase one answers; this is the form the termination proof uses. -/
theorem exists_dict_findFeasibleSolutionReserving_ok (reserved : TreeSet Var)
    (cs : List PolyConstraint) :
    ∃ (z : Var) (d : Dict), d.Feasible z ∧ z ∈ d ∧
      ∀ fuel, (∃ r, simplexPivot fuel z d = .ok r) →
        ∃ o, findFeasibleSolutionReserving fuel reserved cs = .ok o := by
  by_cases hcs : contradictingConstantConstraints cs = []
  · -- the dictionary of the run: the start dictionary with its objective row
    obtain ⟨start, hstart, heq⟩ := exists_isPhaseOneStart_runPhaseOne_eq reserved hcs
    refine ⟨start.objectiveVar, phase1System start, hstart.feasible_phase1System,
      TreeMap.mem_insert_self, fun fuel hok => ?_⟩
    obtain ⟨r, hr⟩ := hok
    rw [findFeasibleSolutionReserving_eq_of_nil hcs, heq fuel]
    rcases eq_ok_or_eq_error (phaseOneFinish fuel start) with ho | ⟨err, herr⟩
    · exact ho
    · -- an error of the second half is the error of the run, which answered
      have hrun := (phaseOneFinish_error hstart herr).2
      rw [hr] at hrun
      cases hrun
  · -- no run is made: the answer is "infeasible" with every fuel
    obtain ⟨z, d, hf, hz⟩ := exists_feasible_mem
    exact ⟨z, d, hf, hz, fun fuel _ => ⟨none, findFeasibleSolutionReserving_eq_of_ne_nil hcs⟩⟩

end Reserving

/-! ## `findFeasibleSolution`

`findFeasibleSolution fuel` is `findFeasibleSolutionReserving fuel ∅` by
definition, so each theorem is the one above with no reserved id. -/

section NoReserved

variable {fuel : Nat} {cs : List PolyConstraint}

/-- "Infeasible" from `findFeasibleSolution` is true. -/
theorem findFeasibleSolution_none (h : findFeasibleSolution fuel cs = .ok none) (y : Assignment) :
    ¬ NonnegSolution cs y :=
  findFeasibleSolutionReserving_none (reserved := ∅) h y

/-- "Feasible" from `findFeasibleSolution` comes with a represented system. -/
theorem findFeasibleSolution_some {fs : FeasibleSystem}
    (h : findFeasibleSolution fuel cs = .ok (some fs)) : fs.Represents ∅ cs :=
  findFeasibleSolutionReserving_some (reserved := ∅) h

/-- The dictionary `findFeasibleSolution` returns has a row for the objective
variable exactly when there are artificial variables. -/
theorem findFeasibleSolution_objective_mem_iff {fs : FeasibleSystem}
    (h : findFeasibleSolution fuel cs = .ok (some fs)) :
    fs.objectiveVar ∈ fs.dict ↔ fs.artificialVars ≠ [] :=
  findFeasibleSolutionReserving_objective_mem_iff (reserved := ∅) h

/-- The only error of `findFeasibleSolution` is running out of fuel. -/
theorem findFeasibleSolution_error {err : SolverError}
    (h : findFeasibleSolution fuel cs = .error err) : err = .outOfFuel :=
  findFeasibleSolutionReserving_error (reserved := ∅) h

end NoReserved

end Linear.Simplex
