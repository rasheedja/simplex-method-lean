import Linear

/-!
The statements the plan fixes for the definitions and for Part C (`plan.md`
with Revision 2, `plan-review-round1.md` points 2 and 3c), written out as the
plan and the review write them and closed by the library's declaration of the
same name. If a library statement were weaker than, or different from, the
agreed one, the matching `example` would not elaborate.

The statements of the other parts are checked the same way in the stage
files next to this one: Part 0 and `PhaseOneDefs.lean` in `Stage1Check.lean`,
Part B in `Stage2Check.lean`, Part A in `StageY1Check.lean` and
`StageY2Check.lean`. Those four also print axioms; the axioms of the whole
branch are in `Axioms.lean`.

    nix develop -c lake env lean docs/process/proof-phase-one/impl-check/Statements.lean

Expected: no output.
-/

set_option autoImplicit false

namespace Linear.Simplex

open Std

/-! ## The definitions on the reading path (plan, "Definitions"; Revision 2 item 2) -/

example (cs : List PolyConstraint) (y : Assignment) :
    NonnegSolution cs y = ((∀ v, 0 ≤ y v) ∧ ∀ c ∈ cs, c.Holds y) := rfl

/-- `Represents` is its seven fields, with the field `coeff_objective_eq_zero`. -/
example (fs : FeasibleSystem) (reserved : TreeSet Var) (cs : List PolyConstraint) :
    fs.Represents reserved cs ↔
      Dict.Feasible fs.objectiveVar fs.dict ∧
      (∀ (v : Var) (row : DictValue), fs.dict[v]? = some row →
        coeff row.varMapSum fs.objectiveVar = 0) ∧
      (∀ v, (v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) →
        v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar) ∧
      (∀ a ∈ fs.artificialVars, a ∉ fs.dict) ∧
      (∀ (v : Var) (row : DictValue), fs.dict[v]? = some row →
        ∀ a ∈ fs.artificialVars, a ∉ row.varMapSum) ∧
      (∀ y, NonnegSolution cs y →
        ∃ x, Dict.FeasiblePoint fs.objectiveVar (fs.dict.erase fs.objectiveVar) x ∧
          ∀ v, v ∉ fs.slackVars → v ∉ fs.artificialVars → v ≠ fs.objectiveVar → x v = y v) ∧
      (∀ x, Dict.FeasiblePoint fs.objectiveVar (fs.dict.erase fs.objectiveVar) x →
        ∀ c ∈ cs, c.Holds x) :=
  ⟨fun h => ⟨h.feasible, h.coeff_objective_eq_zero, h.fresh, h.artificial_not_mem,
      h.artificial_not_key, h.extend, h.restrict⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- `IsPhaseOneStart` is its eight fields, with the field `coeff_objective_eq_zero`. -/
example (reserved : TreeSet Var) (cs : List PolyConstraint) (start : FeasibleSystem) :
    IsPhaseOneStart reserved cs start ↔
      Dict.Feasible start.objectiveVar start.dict ∧
      start.objectiveVar ∉ start.dict ∧
      (∀ (v : Var) (row : DictValue), start.dict[v]? = some row →
        coeff row.varMapSum start.objectiveVar = 0) ∧
      (∀ a ∈ start.artificialVars, a ∈ start.dict) ∧
      start.objectiveVar ∉ start.artificialVars ∧
      (∀ v, (v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) →
        v ∉ start.slackVars ∧ v ∉ start.artificialVars ∧ v ≠ start.objectiveVar) ∧
      (∀ y, NonnegSolution cs y →
        ∃ x, start.dict.Sat x ∧ (∀ v, v ≠ start.objectiveVar → 0 ≤ x v) ∧
          (∀ a ∈ start.artificialVars, x a = 0) ∧
          ∀ v, v ∉ start.slackVars → v ∉ start.artificialVars → v ≠ start.objectiveVar →
            x v = y v) ∧
      (∀ x, start.dict.Sat x → (∀ v, v ≠ start.objectiveVar → 0 ≤ x v) →
        (∀ a ∈ start.artificialVars, x a = 0) → ∀ c ∈ cs, c.Holds x) :=
  ⟨fun h => ⟨h.feasible, h.objective_not_mem, h.coeff_objective_eq_zero, h.artificial_mem,
      h.objective_not_artificial, h.fresh, h.extend, h.restrict⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

example (fuel : Nat) (reservedVars : TreeSet Var) (unsimplifiedSystem : List PolyConstraint) :
    runPhaseOne fuel reservedVars unsimplifiedSystem
      = phaseOneStart reservedVars unsimplifiedSystem >>= phaseOneFinish fuel :=
  runPhaseOne_eq fuel reservedVars unsimplifiedSystem

example {fs : FeasibleSystem} {reserved : TreeSet Var} {cs : List PolyConstraint}
    (h : fs.Represents reserved cs) : ∃ y, NonnegSolution cs y := h.exists_nonnegSolution

/-! ## The two halves (plan A5 and B7; review round 1, point 3c, change 1) -/

section Halves

variable {fuel : Nat} {reserved : TreeSet Var} {cs : List PolyConstraint}
  {start : FeasibleSystem}

example (reserved : TreeSet Var) (cs : List PolyConstraint) :
    ∃ start, phaseOneStart reserved cs = .ok start := phaseOneStart_ok reserved cs

example (hcs : contradictingConstantConstraints cs = [])
    (h : phaseOneStart reserved cs = .ok start) : IsPhaseOneStart reserved cs start :=
  phaseOneStart_spec hcs h

example (h : IsPhaseOneStart reserved cs start) {err : SolverError}
    (hrun : phaseOneFinish fuel start = .error err) :
    err = .outOfFuel ∧
      simplexPivot fuel start.objectiveVar (phase1System start) = .error .outOfFuel :=
  phaseOneFinish_error h hrun

end Halves

/-! ## Part C (plan, "Part C"; no `SimplifyFacts` or `StartFacts` hypothesis) -/

section PartC

variable {fuel : Nat} {reserved : TreeSet Var} {cs : List PolyConstraint}

example (hcs : contradictingConstantConstraints cs = []) {fs : FeasibleSystem}
    (h : runPhaseOne fuel reserved cs = .ok (some fs)) : fs.Represents reserved cs :=
  runPhaseOne_some hcs h

example (hcs : contradictingConstantConstraints cs = [])
    (h : runPhaseOne fuel reserved cs = .ok none) (y : Assignment) : ¬ NonnegSolution cs y :=
  runPhaseOne_none hcs h y

example (hcs : contradictingConstantConstraints cs = []) {err : SolverError}
    (h : runPhaseOne fuel reserved cs = .error err) : err = .outOfFuel :=
  runPhaseOne_error hcs h

example (hcs : contradictingConstantConstraints cs = []) :
    findFeasibleSolutionReserving fuel reserved cs = runPhaseOne fuel reserved cs :=
  findFeasibleSolutionReserving_eq_of_nil hcs

example (hcs : contradictingConstantConstraints cs ≠ []) :
    findFeasibleSolutionReserving fuel reserved cs = .ok none :=
  findFeasibleSolutionReserving_eq_of_ne_nil hcs

example (h : findFeasibleSolutionReserving fuel reserved cs = .ok none) (y : Assignment) :
    ¬ NonnegSolution cs y := findFeasibleSolutionReserving_none h y

example {fs : FeasibleSystem}
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok (some fs)) :
    fs.Represents reserved cs := findFeasibleSolutionReserving_some h

example {fs : FeasibleSystem}
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok (some fs)) :
    fs.objectiveVar ∈ fs.dict ↔ fs.artificialVars ≠ [] :=
  findFeasibleSolutionReserving_objective_mem_iff h

example {err : SolverError}
    (h : findFeasibleSolutionReserving fuel reserved cs = .error err) : err = .outOfFuel :=
  findFeasibleSolutionReserving_error h

/-- Review round 1, point 3c, change 2, as the review states it. -/
example (reserved : TreeSet Var) (cs : List PolyConstraint) :
    ∃ (z : Var) (d : Dict), d.Feasible z ∧ z ∈ d ∧
      ∀ fuel, (∃ r, simplexPivot fuel z d = .ok r) →
        ∃ o, findFeasibleSolutionReserving fuel reserved cs = .ok o :=
  exists_dict_findFeasibleSolutionReserving_ok reserved cs

/-! The same four for `findFeasibleSolution`, with `reserved := ∅`. -/

example (fuel : Nat) : findFeasibleSolution fuel = findFeasibleSolutionReserving fuel ∅ := rfl

example (h : findFeasibleSolution fuel cs = .ok none) (y : Assignment) :
    ¬ NonnegSolution cs y := findFeasibleSolution_none h y

example {fs : FeasibleSystem} (h : findFeasibleSolution fuel cs = .ok (some fs)) :
    fs.Represents ∅ cs := findFeasibleSolution_some h

example {fs : FeasibleSystem} (h : findFeasibleSolution fuel cs = .ok (some fs)) :
    fs.objectiveVar ∈ fs.dict ↔ fs.artificialVars ≠ [] :=
  findFeasibleSolution_objective_mem_iff h

example {err : SolverError} (h : findFeasibleSolution fuel cs = .error err) :
    err = .outOfFuel := findFeasibleSolution_error h

end PartC

/-! ## The uses the plan and the review name -/

/-- "Feasible" is true: the constraints have a non-negative solution. -/
example {fuel : Nat} {reserved : TreeSet Var} {cs : List PolyConstraint} {fs : FeasibleSystem}
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok (some fs)) :
    ∃ y, NonnegSolution cs y :=
  (findFeasibleSolutionReserving_some h).exists_nonnegSolution

/-- The use by termination (review round 1, point 3c): from "`simplexPivot`
answers with some fuel on every feasible dictionary that has its objective
row", which nobody has proved yet and is a hypothesis here, phase one answers
with some fuel. No definition of the proofs is mentioned. -/
example
    (hBland : ∀ (z : Var) (d : Dict), d.Feasible z → z ∈ d →
      ∃ fuel r, simplexPivot fuel z d = .ok r)
    (reserved : TreeSet Var) (cs : List PolyConstraint) :
    ∃ fuel o, findFeasibleSolutionReserving fuel reserved cs = .ok o := by
  obtain ⟨z, d, hf, hz, hok⟩ := exists_dict_findFeasibleSolutionReserving_ok reserved cs
  obtain ⟨fuel, r, hr⟩ := hBland z d hf hz
  exact ⟨fuel, hok fuel ⟨r, hr⟩⟩

end Linear.Simplex
