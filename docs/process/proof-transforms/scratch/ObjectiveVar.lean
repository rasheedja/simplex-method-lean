import Linear.Simplex.Solver.TwoPhase

/-!
# Scratch: the phase-two map holds the objective variable

Added after the plan was handed over. Run with
`nix develop -c lake env lean docs/process/proof-transforms/scratch/ObjectiveVar.lean`.

The plan's interface asks for `0 ≤ y var` on the mentioned variables only,
because `assignmentOf m` of a phase-two map `m` is not non-negative everywhere:
`m` has a key for the objective variable, with the objective value. Each line
prints the objective variable and the raw maps `optimizeFeasibleSystem` gives
for the transformed problem, before `postprocess`.
-/

open Linear.Simplex

def lit (entries : List (Var × SimplexNum)) : VarLitMap := Std.TreeMap.ofList entries
def doms (entries : List (Var × VarDomain)) : VarDomainMap := ⟨Std.TreeMap.ofList entries⟩

def rawMaps (dm : VarDomainMap) (objs : List ObjectiveFunction) (cs : List PolyConstraint) :
    Var × List (List (Var × SimplexNum)) :=
  let (tObjs, tCs, ts) := preprocess (collectAllVars objs cs) objs dm cs
  let reserved := unions (tObjs.map (fun obj => keysSet obj.objective)) ∪
    Std.TreeSet.ofList (ts.filterMap (fun | .fix v _ => some v | _ => none))
  match findFeasibleSolutionReserving 100 reserved tCs with
  | .ok (some fs) =>
    (fs.objectiveVar, tObjs.map (fun tObj =>
      match optimizeFeasibleSystem 100 tObj fs with
      | .ok (.optimal m) => m.toList
      | _ => []))
  | _ => (0, [])

-- min x, x ≥ -3, x unbounded: objective variable 5, value -3
#eval rawMaps (doms []) [.min (lit [(1, 1)])] [.geq (lit [(1, 1)]) (-3)]
-- max -x, x ≥ 2, x ≥ 0 (no transform): objective variable 4, value -2
#eval rawMaps (doms [(1, ⟨some 0, none⟩)]) [.max (lit [(1, -1)])] [.geq (lit [(1, 1)]) 2]
