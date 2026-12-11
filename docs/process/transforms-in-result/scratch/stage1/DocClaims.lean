import Linear
import Test.Support

/-! Checks of sentences this stage writes: the doc comments of `SimplexResult` and of
`twoPhaseSimplex`, and the README's bullet on the two fields. Not part of the library.

    nix develop -c lake env lean docs/process/transforms-in-result/scratch/stage1/DocClaims.lean -/

open Linear.Simplex Linear.Simplex.Test

/-- The three steps of the doc comment of `twoPhaseSimplex`: apply the transforms to the
objective, call `optimizeFeasibleSystem`, map the outcome back with `postprocess`. -/
def further (result : SimplexResult) (obj : ObjectiveFunction) :
    Option (Except SolverError OptimisationOutcome) :=
  result.feasibleSystem.map fun fs =>
    (optimizeFeasibleSystem 1000 (result.transforms.foldr applyTransformToObjective obj) fs).map
      (postprocess result.originalVars result.transforms)

/-- `x1 ≥ 2`, `x1 ≤ 5`, maximise `x1`. -/
def shifted : SimplexResult :=
  twoPhaseSimplexTotal (varDomainMap [(1, lowerBoundOnly 2)]) [.max (varLitMap [(1, 1)])]
    [.leq (varLitMap [(1, 1)]) 5]

-- "The variable transforms applied before solving, as `preprocess` returns them" and "the
-- variables of the problem as given: `collectAllVars` of the objectives and the constraints".
#guard shifted.transforms == [.shift 1 2 2]
#guard shifted.transforms ==
  (preprocess (varSet [1]) [.max (varLitMap [(1, 1)])] (varDomainMap [(1, lowerBoundOnly 2)])
    [.leq (varLitMap [(1, 1)]) 5]).2.2
#guard shifted.originalVars ==
  collectAllVars [.max (varLitMap [(1, 1)])] [.leq (varLitMap [(1, 1)]) 5]
#guard shifted.originalVars == varSet [1]

-- "With these two, a further objective can be optimised over the feasible system": the three
-- steps give `Min x1` the outcome it has in a call with both objectives.
#guard further shifted (.min (varLitMap [(1, 1)])) == some (.ok (.optimal (varLitMap [(1, 2)])))
#guard
  ((twoPhaseSimplexTotal (varDomainMap [(1, lowerBoundOnly 2)])
      [.max (varLitMap [(1, 1)]), .min (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1)]) 5]).objectiveResults.map (·.outcome))
    == [.optimal (varLitMap [(1, 5)]), .optimal (varLitMap [(1, 2)])]

-- "The further objective may mention only variables of `originalVars`: with any other variable
-- the answer can be wrong." `x2` is not a variable of the problem, and id 2 is the shifted `x1`.
-- The three steps answer "optimal" for `Max x1 + x2`; in a call with both objectives it is
-- unbounded.
#guard further shifted (.max (varLitMap [(1, 1), (2, 1)]))
  == some (.ok (.optimal (varLitMap [(1, 5)])))
#guard
  ((twoPhaseSimplexTotal (varDomainMap [(1, lowerBoundOnly 2), (2, nonNegative)])
      [.max (varLitMap [(1, 1)]), .max (varLitMap [(1, 1), (2, 1)])]
      [.leq (varLitMap [(1, 1)]) 5]).objectiveResults.map (·.outcome))
    == [.optimal (varLitMap [(1, 5)]), .unbounded]

-- "Present whether or not the problem is feasible", "Both are there for an infeasible problem
-- too": `x1 ≥ 2` and `x1 ≤ 1`, with `x2` in the objective only.
#guard
  twoPhaseSimplexTotal (varDomainMap [(1, lowerBoundOnly 2), (2, nonNegative)])
      [.max (varLitMap [(1, 1), (2, 1)])] [.leq (varLitMap [(1, 1)]) 1]
    == { feasibleSystem := none
         objectiveResults := []
         transforms := [.shift 1 3 2]
         originalVars := varSet [1, 2] }
