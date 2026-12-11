import Linear

/-! Checks of two sentences of the module doc of `Proofs/PhaseTwo.lean`. Not part of the library. -/

namespace Linear.Simplex
open Std

/-- "On a system that phase one returned ... the check is the only "impossible" error a caller
of phase two can meet there": with `Represents` and no hypothesis on the objective, an error of
phase two is running out of fuel or the check's. -/
example {fuel : Nat} {fs : FeasibleSystem} {reserved : TreeSet Var} {cs : List PolyConstraint}
    {obj : ObjectiveFunction} (h : fs.Represents reserved cs) {err : SolverError}
    (hrun : optimizeFeasibleSystem fuel obj fs = .error err) :
    err = .outOfFuel ∨
      err = .impossible
        "optimizeFeasibleSystem: The objective mentions a variable id that the feasible system uses for a slack, artificial or objective variable. Build the feasible system with findFeasibleSolutionReserving, reserving the objective's variables." := by
  by_cases hf : ∀ v, coeff obj.objective v ≠ 0 →
      v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar
  · exact Or.inl (simplexPivot_error (h.feasible_insert_phase2ObjectiveRow hf)
      TreeMap.mem_insert_self ((optimizeFeasibleSystem_eq_error hf).mp hrun))
  · rw [optimizeFeasibleSystem_of_not_fresh hf] at hrun
    exact Or.inr (Except.error.inj hrun).symm

/-- "With `findFeasibleSolution_some` the first two theorems say that every answer of
`findFeasibleSolution` followed by `optimizeFeasibleSystem` is true, whatever the objective." -/
example {fuel fuel' : Nat} {cs : List PolyConstraint} {fs : FeasibleSystem}
    {obj : ObjectiveFunction} (hfs : findFeasibleSolution fuel cs = .ok (some fs)) :
    (∀ m, optimizeFeasibleSystem fuel' obj fs = .ok (.optimal m) →
      NonnegSolution cs (assignmentOf m) ∧
        ∀ y, NonnegSolution cs y → obj.NoWorse (assignmentOf m) y) ∧
    (optimizeFeasibleSystem fuel' obj fs = .ok .unbounded →
      ∀ bound, ∃ y, NonnegSolution cs y ∧ obj.Beats y bound) :=
  ⟨fun _ hrun => optimizeFeasibleSystem_optimal (findFeasibleSolution_some hfs) hrun,
    fun hrun bound => optimizeFeasibleSystem_unbounded (findFeasibleSolution_some hfs) hrun bound⟩

end Linear.Simplex
