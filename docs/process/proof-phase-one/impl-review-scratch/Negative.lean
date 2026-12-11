import Linear

/-!
Reviewer's negative control: the checker reports a statement that is stronger than the library
theorem, and a wrong definition. Expected: three errors and nothing else.

    nix develop -c lake env lean docs/process/proof-phase-one/impl-review-scratch/Negative.lean
-/

set_option autoImplicit false

namespace Linear.Simplex

open Std

-- "infeasible" without the non-negativity of `NonnegSolution`: not what the library proves
example {fuel : Nat} {reserved : TreeSet Var} {cs : List PolyConstraint}
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok none) (y : Assignment) :
    ¬ ∀ c ∈ cs, c.Holds y :=
  findFeasibleSolutionReserving_none h y

-- the error theorem for a run that answered
example {fuel : Nat} {reserved : TreeSet Var} {cs : List PolyConstraint} {err : SolverError}
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok none) : err = .outOfFuel :=
  findFeasibleSolutionReserving_error h

-- a `phaseOneFinish` that drops the test for artificial variables is not the library's
example : @phaseOneFinish = fun _ start => pure (some start) := rfl

end Linear.Simplex
