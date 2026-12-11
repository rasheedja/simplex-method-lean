import Linear

/-! Planner scratch (proof/sound): what the code does on the cases the brief names. Evaluation
only; the theorems of `All.lean` cover every input.

    nix develop -c lake env lean docs/process/proof-sound/scratch/Examples.lean
-/

open Linear.Simplex Std

def e (l : List (Var × SimplexNum)) : VarLitMapSum := TreeMap.ofList l
def dm (l : List (Var × VarDomain)) : VarDomainMap := ⟨TreeMap.ofList l⟩

def showOutcome : OptimisationOutcome → String
  | .unbounded => "unbounded"
  | .optimal m => s!"optimal {m.toList}"

def showResult : Except SolverError SimplexResult → String
  | .error .outOfFuel => "error: out of fuel"
  | .error (.impossible s) => s!"error: impossible {s}"
  | .ok r =>
    match r.feasibleSystem with
    | none => "infeasible"
    | some fs =>
      s!"feasible; objectiveVar {fs.objectiveVar}, slack {fs.slackVars}, artificial {fs.artificialVars}; " ++
        s!"results {r.objectiveResults.map (fun o => showOutcome o.outcome)}"

-- x1 + x2 ≤ 4, x1 ≥ 1, both non-negative
def cs1 : List PolyConstraint := [.leq (e [(1, 1), (2, 1)]) 4, .geq (e [(1, 1)]) 1]
def nn : VarDomainMap := dm [(1, nonNegative), (2, nonNegative), (3, nonNegative)]

-- 1. zero objectives: phase one only, no results
#eval showResult (twoPhaseSimplex 100 nn [] cs1)
-- 2. several objectives over one feasible system, a maximisation and a minimisation
#eval showResult (twoPhaseSimplex 100 nn [.max (e [(1, 1), (2, 2)]), .min (e [(1, 1), (2, 2)])] cs1)
-- 3. a variable that only an objective mentions (3): reserved, so no slack id collides with it
#eval showResult (twoPhaseSimplex 100 nn [.max (e [(3, -1)]), .max (e [(3, 1)])] cs1)
-- 4. a fixed variable (2 = 5/2) in an objective and a constraint
#eval showResult (twoPhaseSimplex 100 (dm [(1, nonNegative), (2, boundedRange (5/2) (5/2))])
  [.max (e [(1, 1), (2, 1)])] [.leq (e [(1, 1), (2, 1)]) 4])
-- 5. the raw answer of phase two holds the objective variable, with the sign restored for `min`
def fs1 : Option FeasibleSystem :=
  match findFeasibleSolutionReserving 100 (TreeSet.ofList [1, 2]) cs1 with
  | .ok r => r
  | .error _ => none
#eval fs1.map (fun fs => (fs.objectiveVar, fs.slackVars, fs.artificialVars))
#eval fs1.map (fun fs => (optimizeFeasibleSystem 100 (.max (e [(1, 1), (2, 2)])) fs).toOption.map showOutcome)
#eval fs1.map (fun fs => (optimizeFeasibleSystem 100 (.min (e [(1, 1), (2, 2)])) fs).toOption.map showOutcome)
-- 6. an objective that is not reserved and mentions the objective variable: outside the
--    hypothesis of the phase-two theorems; `twoPhaseSimplex` never makes this call
#eval fs1.map (fun fs => (optimizeFeasibleSystem 100 (.max (e [(fs.objectiveVar, 1)])) fs).toOption.map showOutcome)
