import Linear

/-!
Every theorem `plan.md` marks **main**, restated here as the plan writes it,
with Revision 2 applied (the hypothesis `hkeys` of item 2; the split of
`twoPhaseSimplex_keys` of item 3, in the form `plan-review-round2.md` point 2
writes out), every variable bound in the statement, and closed with the
library theorem of the same name. 14 statements (`solve_sound` twice, the
second time with nothing opened): the four of phase two (1f),
the six fields of `Sound` for `twoPhaseSimplex` (2c), `solve_sound` (2d), and
`twoPhaseSimplex_error`, `terminates_of_simplexPivot`,
`solve_correct_of_simplexPivot` (part 3).

    nix develop -c lake env lean docs/process/proof-sound/impl-check/Statements.lean

The expected result is exit 0 and no output.
-/

set_option autoImplicit false

open Linear.Simplex Std

namespace SoundStatements

/-! ## Phase two (plan 1f, Revision 2 item 2) -/

-- `optimizeFeasibleSystem_optimal`
example {fuel : Nat} {fs : FeasibleSystem} {reserved : TreeSet Var} {cs : List PolyConstraint}
    {obj : ObjectiveFunction} (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) {m : VarLitMap}
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok (.optimal m)) :
    (∀ c ∈ cs, c.Holds (assignmentOf m)) ∧ (∀ v, v ≠ fs.objectiveVar → 0 ≤ assignmentOf m v) ∧
      ∀ y, NonnegSolution cs y → obj.NoWorse (assignmentOf m) y :=
  optimizeFeasibleSystem_optimal h hkeys hrun

-- `optimizeFeasibleSystem_unbounded`
example {fuel : Nat} {fs : FeasibleSystem} {reserved : TreeSet Var} {cs : List PolyConstraint}
    {obj : ObjectiveFunction} (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs)
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok .unbounded) (bound : SimplexNum) :
    ∃ y, NonnegSolution cs y ∧ obj.Beats y bound :=
  optimizeFeasibleSystem_unbounded h hkeys hrun bound

-- `optimizeFeasibleSystem_error`
example {fuel : Nat} {fs : FeasibleSystem} {reserved : TreeSet Var} {cs : List PolyConstraint}
    {obj : ObjectiveFunction} (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) {err : SolverError}
    (hrun : optimizeFeasibleSystem fuel obj fs = .error err) : err = .outOfFuel :=
  optimizeFeasibleSystem_error h hkeys hrun

-- `exists_dict_optimizeFeasibleSystem_ok`
example {fs : FeasibleSystem} {reserved : TreeSet Var} {cs : List PolyConstraint}
    {obj : ObjectiveFunction} (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) :
    ∃ (z : Var) (d : Dict), d.Feasible z ∧ z ∈ d ∧
      ∀ fuel, (∃ r, simplexPivot fuel z d = .ok r) →
        ∃ o, optimizeFeasibleSystem fuel obj fs = .ok o :=
  exists_dict_optimizeFeasibleSystem_ok h hkeys

/-! ## The fields of `Sound`, for `twoPhaseSimplex` (plan 2c, Revision 2 item 3) -/

-- `twoPhaseSimplex_infeasible`
example {fuel : Nat} {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {result : SimplexResult}
    (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    (hnone : result.feasibleSystem = none) (x : Assignment) : ¬ Feasible dm objs cs x :=
  twoPhaseSimplex_infeasible h hnone x

-- `twoPhaseSimplex_feasible`
example {fuel : Nat} {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {result : SimplexResult}
    (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    (hsome : result.feasibleSystem.isSome) : ∃ x, Feasible dm objs cs x :=
  twoPhaseSimplex_feasible h hsome

-- `twoPhaseSimplex_objectives`
example {fuel : Nat} {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {result : SimplexResult}
    (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    (hsome : result.feasibleSystem.isSome) :
    result.objectiveResults.map (·.objectiveFunction) = objs :=
  twoPhaseSimplex_objectives h hsome

-- `twoPhaseSimplex_optimal`
example {fuel : Nat} {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {result : SimplexResult}
    (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {r : ObjectiveResult} (hr : r ∈ result.objectiveResults) {m : VarLitMap}
    (hm : r.outcome = .optimal m) :
    IsOptimal dm objs cs r.objectiveFunction (assignmentOf m) :=
  twoPhaseSimplex_optimal h hr hm

-- `twoPhaseSimplex_keys`
example {fuel : Nat} {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {result : SimplexResult}
    (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {r : ObjectiveResult} (hr : r ∈ result.objectiveResults) {m : VarLitMap}
    (hm : r.outcome = .optimal m) : ∀ var ∈ m, Mentions objs cs var :=
  twoPhaseSimplex_keys h hr hm

-- `twoPhaseSimplex_unbounded`
example {fuel : Nat} {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {result : SimplexResult}
    (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {r : ObjectiveResult} (hr : r ∈ result.objectiveResults) (hu : r.outcome = .unbounded) :
    IsUnbounded dm objs cs r.objectiveFunction :=
  twoPhaseSimplex_unbounded h hr hu

/-! ## The theorem (plan 2d) -/

-- `solve_sound`
example (fuel : Nat) : Sound (solve fuel) :=
  solve_sound fuel

-- the same, with every name written in full and nothing opened
example : ∀ fuel : Nat, Linear.Simplex.Sound (Linear.Simplex.solve fuel) :=
  Linear.Simplex.solve_sound

/-! ## Errors and termination (plan part 3) -/

-- `twoPhaseSimplex_error`
example {fuel : Nat} {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {err : SolverError}
    (h : twoPhaseSimplex fuel dm objs cs = .error err) : err = .outOfFuel :=
  twoPhaseSimplex_error h

-- `terminates_of_simplexPivot`
example
    (hpivot : ∀ (z : Var) (d : Dict), d.Feasible z → z ∈ d →
      ∃ fuel r, simplexPivot fuel z d = .ok r) :
    Terminates solve :=
  terminates_of_simplexPivot hpivot

-- `solve_correct_of_simplexPivot`
example
    (hpivot : ∀ (z : Var) (d : Dict), d.Feasible z → z ∈ d →
      ∃ fuel r, simplexPivot fuel z d = .ok r) :
    Correct solve :=
  solve_correct_of_simplexPivot hpivot

/-! ## The consumer Revision 2 item 2 is for

Phase one and phase two called one after the other with no reserved id, for an
objective over the variables of the constraints
(`plan-review-round1.md` point 5). With the hypothesis `v ∈ reserved` alone,
here `v ∈ ∅`, these would hold for the empty objective only. Not main
theorems; here to show that the widened `hkeys` serves this use. -/

example {fuel fuel' : Nat} {cs : List PolyConstraint} {fs : FeasibleSystem}
    {obj : ObjectiveFunction} (hobj : ∀ v, v ∈ obj.objective → ∃ c ∈ cs, v ∈ c.lhs)
    (h1 : findFeasibleSolution fuel cs = .ok (some fs)) {m : VarLitMap}
    (h2 : optimizeFeasibleSystem fuel' obj fs = .ok (.optimal m)) :
    (∀ c ∈ cs, c.Holds (assignmentOf m)) ∧ (∀ v, v ≠ fs.objectiveVar → 0 ≤ assignmentOf m v) ∧
      ∀ y, NonnegSolution cs y → obj.NoWorse (assignmentOf m) y :=
  optimizeFeasibleSystem_optimal (findFeasibleSolution_some h1) (fun v hv => Or.inr (hobj v hv)) h2

example {fuel fuel' : Nat} {cs : List PolyConstraint} {fs : FeasibleSystem}
    {obj : ObjectiveFunction} (hobj : ∀ v, v ∈ obj.objective → ∃ c ∈ cs, v ∈ c.lhs)
    (h1 : findFeasibleSolution fuel cs = .ok (some fs))
    (h2 : optimizeFeasibleSystem fuel' obj fs = .ok .unbounded) (bound : SimplexNum) :
    ∃ y, NonnegSolution cs y ∧ obj.Beats y bound :=
  optimizeFeasibleSystem_unbounded (findFeasibleSolution_some h1)
    (fun v hv => Or.inr (hobj v hv)) h2 bound

end SoundStatements
