import Linear.Simplex.Solver.TwoPhase

/-!
# Scratch: how the transforms behave on the edge cases

Run with `nix develop -c lake env lean docs/process/proof-transforms/scratch/EdgeCases.lean`.

Each case prints: the transforms, the transformed objectives and constraints,
the answer, and (for an optimal answer) whether the reported point is feasible
for the caller's problem and has only mentioned keys (`check`).
-/

open Linear.Simplex

def lit (entries : List (Var × SimplexNum)) : VarLitMap := Std.TreeMap.ofList entries
def doms (entries : List (Var × VarDomain)) : VarDomainMap := ⟨Std.TreeMap.ofList entries⟩

def evalL (e : VarLitMapSum) (m : VarLitMap) : Rat :=
  e.foldl (fun acc v c => acc + c * m.getD v 0) 0

def holdsB (m : VarLitMap) : PolyConstraint → Bool
  | .leq l r => evalL l m ≤ r
  | .geq l r => evalL l m ≥ r
  | .eq l r => evalL l m == r

def inDomain (d : VarDomain) (x : Rat) : Bool :=
  (match d.lowerBound with | none => true | some l => l ≤ x) &&
  (match d.upperBound with | none => true | some u => x ≤ u)

/-- The reported point satisfies every constraint, every mentioned variable is
in its domain, and every key is mentioned. -/
def checkPoint (dm : VarDomainMap) (objs : List ObjectiveFunction) (cs : List PolyConstraint)
    (m : VarLitMap) : Bool :=
  let vars := collectAllVars objs cs
  cs.all (holdsB m) &&
    vars.toList.all (fun v => inDomain (dm.unVarDomainMap.getD v unbounded) (m.getD v 0)) &&
    m.keys.all vars.contains

structure Report where
  transforms : List VarTransform
  tObjs : List ObjectiveFunction
  tCs : List PolyConstraint
  answer : String
  deriving Repr

def describe (dm : VarDomainMap) (objs : List ObjectiveFunction) (cs : List PolyConstraint) :
    Report :=
  let (tObjs, tCs, ts) := preprocess (collectAllVars objs cs) objs dm cs
  let answer :=
    match twoPhaseSimplex 1000 dm objs cs with
    | .error e => s!"error {repr e}"
    | .ok r =>
      match r.feasibleSystem with
      | none => "infeasible"
      | some _ =>
        String.intercalate "; " (r.objectiveResults.map (fun o =>
          match o.outcome with
          | .unbounded => "unbounded"
          | .optimal m =>
            s!"optimal {repr m.toList} value {evalL o.objectiveFunction.objective m} check {checkPoint dm objs cs m}"))
  { transforms := ts, tObjs := tObjs, tCs := tCs, answer := answer }

/-! ## A variable with no domain entry is unbounded: `split` -/

-- max x, x ≤ 5: optimal 5
#eval describe (doms []) [.max (lit [(1, 1)])] [.leq (lit [(1, 1)]) 5]
-- min x, x ≥ -3: optimal -3 (a negative value, from negVar)
#eval describe (doms []) [.min (lit [(1, 1)])] [.geq (lit [(1, 1)]) (-3)]
-- min x, x ≤ 5: unbounded
#eval describe (doms []) [.min (lit [(1, 1)])] [.leq (lit [(1, 1)]) 5]
-- two unbounded variables: fresh ids 3,4 go to variable 2 and 5,6 to variable 1
#eval describe (doms []) [.max (lit [(1, 1), (2, 1)])]
  [.leq (lit [(1, 1)]) 5, .leq (lit [(2, 1)]) (-7), .geq (lit [(1, 1), (2, 1)]) (-100)]

/-! ## A key with coefficient 0 -/

-- x has coefficient 0 in the only constraint, domain [2,3]: x must still be in [2,3]
#eval describe (doms [(1, ⟨some 2, some 3⟩), (2, ⟨some 0, none⟩)]) [.max (lit [(2, 1)])]
  [.leq (lit [(1, 0), (2, 1)]) 4]
-- the same with an empty domain [3,2] for x: infeasible
#eval describe (doms [(1, ⟨some 3, some 2⟩), (2, ⟨some 0, none⟩)]) [.max (lit [(2, 1)])]
  [.leq (lit [(1, 0), (2, 1)]) 4]
-- x only a zero key of the objective, empty domain: infeasible
#eval describe (doms [(1, ⟨some 1, some 0⟩)]) [.max (lit [(1, 0)])] []
-- x only a zero key of the objective, domain [1,4]: optimal, x = 1
#eval describe (doms [(1, ⟨some 1, some 4⟩)]) [.max (lit [(1, 0)])] []
-- x a zero key, unbounded below, upper bound -2: x must be ≤ -2
#eval describe (doms [(1, ⟨none, some (-2)⟩)]) [.max (lit [(1, 0)])] []
-- x a zero key, fixed at 7
#eval describe (doms [(1, ⟨some 7, some 7⟩)]) [.max (lit [(1, 0)])] [.leq (lit [(1, 0)]) 3]

/-! ## An empty domain (lower above upper) -/

-- mentioned variable, [5,1]: infeasible
#eval describe (doms [(1, ⟨some 5, some 1⟩)]) [.max (lit [(1, 1)])] [.leq (lit [(1, 1)]) 10]
-- mentioned variable, [0,-1] (no shift, only the bound row): infeasible
#eval describe (doms [(1, ⟨some 0, some (-1)⟩)]) [.max (lit [(1, 1)])] [.leq (lit [(1, 1)]) 10]
-- unmentioned variable 9 with an empty domain: ignored
#eval describe (doms [(9, ⟨some 5, some 1⟩), (1, ⟨some 0, none⟩)]) [.max (lit [(1, 1)])]
  [.leq (lit [(1, 1)]) 10]
-- a domain entry on an id that a fresh variable will take (2), empty: ignored
#eval describe (doms [(2, ⟨some 5, some 1⟩), (1, ⟨some 3, none⟩)]) [.min (lit [(1, 1)])]
  [.leq (lit [(1, 1)]) 10]

/-! ## Coincident bounds: `fix` -/

-- x fixed at 3, max x + y, y ≤ x + 1 (y - x ≤ 1), y ≥ 0: optimal x = 3, y = 4, value 7
#eval describe (doms [(1, ⟨some 3, some 3⟩), (2, ⟨some 0, none⟩)]) [.max (lit [(1, 1), (2, 1)])]
  [.leq (lit [(1, -1), (2, 1)]) 1]
-- x fixed at 0
#eval describe (doms [(1, ⟨some 0, some 0⟩), (2, ⟨some 0, none⟩)]) [.max (lit [(1, 1), (2, 1)])]
  [.leq (lit [(1, -1), (2, 1)]) 1]
-- x fixed at 5, constraint x ≤ 3: infeasible (a constant contradiction after the fix)
#eval describe (doms [(1, ⟨some 5, some 5⟩)]) [.max (lit [(1, 1)])] [.leq (lit [(1, 1)]) 3]
-- every variable fixed: the objective becomes empty
#eval describe (doms [(1, ⟨some 5, some 5⟩), (2, ⟨some (-2), some (-2)⟩)])
  [.max (lit [(1, 1), (2, 3)]), .min (lit [(1, 1)])] [.leq (lit [(1, 1), (2, 1)]) 3]
-- a fixed variable that only an objective mentions
#eval describe (doms [(1, ⟨some 5, some 5⟩), (2, ⟨some 0, some 9⟩)])
  [.max (lit [(1, 1)])] [.leq (lit [(2, 1)]) 3]

/-! ## Shifts and bounds -/

-- negative lower bound, upper bound: x ∈ [-4, 6], max and min
#eval describe (doms [(1, ⟨some (-4), some 6⟩)]) [.max (lit [(1, 1)]), .min (lit [(1, 1)])] []
-- lower bound only, positive: min x = 3
#eval describe (doms [(1, ⟨some 3, none⟩)]) [.min (lit [(1, 1)]), .max (lit [(1, 1)])] []
-- upper bound only: max x = -2, min unbounded
#eval describe (doms [(1, ⟨none, some (-2)⟩)]) [.max (lit [(1, 1)]), .min (lit [(1, 1)])] []
-- a variable that only an objective mentions, with an upper bound: the bound is enforced
#eval describe (doms [(1, ⟨some 0, some 8⟩), (2, ⟨some 0, none⟩)])
  [.max (lit [(1, 1)])] [.leq (lit [(2, 1)]) 3]
-- mixed: x ∈ [1,4] shifted, y free split, z fixed at 2, w ≥ 0; max x + y - z + w
#eval describe
  (doms [(1, ⟨some 1, some 4⟩), (3, ⟨some 2, some 2⟩), (4, ⟨some 0, none⟩)])
  [.max (lit [(1, 1), (2, 1), (3, -1), (4, 1)]), .min (lit [(2, 1)])]
  [.leq (lit [(1, 1), (2, 1)]) 10, .leq (lit [(4, 1), (3, 1)]) 5, .geq (lit [(2, 1), (1, -1)]) (-6)]
-- no variables at all
#eval describe (doms []) [.max (lit [])] []
#eval describe (doms [(1, ⟨some 1, some 0⟩)]) [] []

/-! ## Why the hypotheses of the plan's lemmas are there

Not about `twoPhaseSimplex`: the transform functions called on inputs the
solver never gives them. -/

-- A `shift` onto a variable that is already a key (2) overwrites its
-- coefficient: `x1 + x2 ≤ 5` becomes `x2 ≤ 5`, not `2·x2 ≤ 5`.
#eval applyTransformToConstraints (.shift 1 2 0) [.leq (lit [(1, 1), (2, 1)]) 5]
-- A `split` with posVar = negVar keeps only the positive term.
#eval applyTransformToConstraints (.split 1 2 2) [.leq (lit [(1, 1)]) 5]
-- `preprocess` with a variable the problem does not mention (9, domain [0,-1]):
-- the row `x9 ≤ -1` makes the transformed problem infeasible, and the caller's
-- problem `max x1, x1 ≤ 3, x1 ≥ 0` is feasible.
#eval preprocess (Std.TreeSet.ofList [1, 9]) [.max (lit [(1, 1)])]
  (doms [(1, ⟨some 0, none⟩), (9, ⟨some 0, some (-1)⟩)]) [.leq (lit [(1, 1)]) 3]
-- `preprocess` without a variable the problem mentions (2): the fresh id for
-- the shift of 1 is 2, and the two variables are merged.
#eval preprocess (Std.TreeSet.ofList [1]) [.max (lit [(1, 1)])]
  (doms [(1, ⟨some 3, none⟩), (2, ⟨some 0, none⟩)]) [.leq (lit [(1, 1), (2, 1)]) 10]
