import Linear.Simplex.Solver.TwoPhase

/-!
# Plan review, point 3: inputs of the reviewer's own

Run from the worktree root:

    nix develop -c lake env lean docs/process/proof-transforms/review-scratch/Inputs.lean

Every case states the answer worked out by hand (`expect`) and prints `ok` when
`twoPhaseSimplex` gives it and every reported point passes a feasibility check
for the caller's problem; otherwise it prints what the solver said.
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

def checkPoint (dm : VarDomainMap) (objs : List ObjectiveFunction) (cs : List PolyConstraint)
    (m : VarLitMap) : Bool :=
  let vars := collectAllVars objs cs
  cs.all (holdsB m) &&
    vars.toList.all (fun v => inDomain (dm.unVarDomainMap.getD v unbounded) (m.getD v 0)) &&
    m.keys.all vars.contains

/-- The answer by hand: infeasible, or per objective `none` (unbounded) or the optimal value. -/
inductive Expect where
  | infeasible
  | results (rs : List (Option Rat))
  deriving BEq, Repr

def run (dm : VarDomainMap) (objs : List ObjectiveFunction) (cs : List PolyConstraint)
    (expect : Expect) : String :=
  match twoPhaseSimplex 1000 dm objs cs with
  | .error e => s!"ERROR {repr e}"
  | .ok r =>
    let got : Expect :=
      match r.feasibleSystem with
      | none => .infeasible
      | some _ =>
        .results (r.objectiveResults.map (fun o =>
          match o.outcome with
          | .unbounded => none
          | .optimal m => some (evalL o.objectiveFunction.objective m)))
    let pointsOk := r.objectiveResults.all (fun o =>
      match o.outcome with
      | .unbounded => true
      | .optimal m => checkPoint dm objs cs m)
    if got == expect && pointsOk then "ok"
    else s!"MISMATCH got {repr got} pointsOk {pointsOk} transforms {repr (preprocess (collectAllVars objs cs) objs dm cs).2.2}"

/-! ## An id that is both fixed and in a constant constraint -/

-- x1 = 5 by its domain; `0·x1 ≤ -1` is a constant contradiction whatever x1 is
#eval run (doms [(1, ⟨some 5, some 5⟩)]) [.max (lit [(1, 1)])] [.leq (lit [(1, 0)]) (-1)] .infeasible
-- x1 = 5; `0·x1 ≤ 3` is a tautology; x1 + x2 ≤ 7, x2 ≥ 0; max x2 = 2
#eval run (doms [(1, ⟨some 5, some 5⟩), (2, ⟨some 0, none⟩)]) [.max (lit [(2, 1)])]
  [.leq (lit [(1, 0)]) 3, .leq (lit [(1, 1), (2, 1)]) 7] (.results [some 2])
-- x1 = 5; the row `x1 = 5` becomes the constant tautology `∅ = 0`; max x1 = 5, min x1 = 5
#eval run (doms [(1, ⟨some 5, some 5⟩)]) [.max (lit [(1, 1)]), .min (lit [(1, 1)])]
  [.eq (lit [(1, 1)]) 5] (.results [some 5, some 5])
-- x1 = 5; the row `x1 ≥ 6` becomes the constant contradiction `∅ ≥ 1`
#eval run (doms [(1, ⟨some 5, some 5⟩)]) [.max (lit [(1, 1)])] [.geq (lit [(1, 1)]) 6] .infeasible
-- x1 = 5; `x1 + 0·x2 ≤ 5` becomes `0·x2 ≤ 0`, a constant constraint that still has the key x2;
-- x2 has no domain entry (split): max x2 and min x2 are both unbounded
#eval run (doms [(1, ⟨some 5, some 5⟩)]) [.max (lit [(2, 1)]), .min (lit [(2, 1)])]
  [.leq (lit [(1, 1), (2, 0)]) 5] (.results [none, none])
-- the same with x2 ∈ [1, 3]: the constraint is constant, the domain of x2 is still enforced
#eval run (doms [(1, ⟨some 5, some 5⟩), (2, ⟨some 1, some 3⟩)])
  [.max (lit [(2, 1)]), .min (lit [(2, 1)])]
  [.leq (lit [(1, 1), (2, 0)]) 5] (.results [some 3, some 1])
-- the same with `x1 + 0·x2 ≤ 4`: after the fix `0·x2 ≤ -1`, a contradiction
#eval run (doms [(1, ⟨some 5, some 5⟩), (2, ⟨some 1, some 3⟩)]) [.max (lit [(2, 1)])]
  [.leq (lit [(1, 1), (2, 0)]) 4] .infeasible
-- two fixed variables whose sum is the whole row: `x1 + x2 = 7` with x1 = 5, x2 = 2 (tautology)
-- and with x2 = 3 (contradiction)
#eval run (doms [(1, ⟨some 5, some 5⟩), (2, ⟨some 2, some 2⟩)]) [.min (lit [(1, 2), (2, -1)])]
  [.eq (lit [(1, 1), (2, 1)]) 7] (.results [some 8])
#eval run (doms [(1, ⟨some 5, some 5⟩), (2, ⟨some 3, some 3⟩)]) [.min (lit [(1, 2), (2, -1)])]
  [.eq (lit [(1, 1), (2, 1)]) 7] .infeasible
-- a negative fixed value in a `geq` row with a negative coefficient: -2·x1 ≥ 6 with x1 = -3
#eval run (doms [(1, ⟨some (-3), some (-3)⟩)]) [.max (lit [(1, 1)])]
  [.geq (lit [(1, -2)]) 6] (.results [some (-3)])
#eval run (doms [(1, ⟨some (-3), some (-3)⟩)]) [.max (lit [(1, 1)])]
  [.geq (lit [(1, -2)]) 7] .infeasible

/-! ## A variable only an objective mentions, with an empty domain -/

-- x1 ∈ [5, 1] is in no constraint; x2 is fine: no feasible point, for every objective
#eval run (doms [(1, ⟨some 5, some 1⟩), (2, ⟨some 0, none⟩)]) [.max (lit [(1, 1)])]
  [.leq (lit [(2, 1)]) 3] .infeasible
-- the same with lower bound 0 (no shift, only the bound row `x1 ≤ -1`)
#eval run (doms [(1, ⟨some 0, some (-1)⟩), (2, ⟨some 0, none⟩)]) [.min (lit [(1, 1)])]
  [.leq (lit [(2, 1)]) 3] .infeasible
-- only the second objective mentions it: the feasible set is shared, so still infeasible
#eval run (doms [(1, ⟨some 5, some 1⟩), (2, ⟨some 0, none⟩)])
  [.max (lit [(2, 1)]), .max (lit [(1, 1)])] [.leq (lit [(2, 1)]) 3] .infeasible
-- no constraint at all
#eval run (doms [(1, ⟨some 5, some 1⟩)]) [.max (lit [(1, 1)])] [] .infeasible
#eval run (doms [(1, ⟨some (-1), some (-2)⟩)]) [.min (lit [(1, -1)])] [] .infeasible
-- a non-empty domain for contrast: objective-only x1 ∈ [-4, -2], no constraint
#eval run (doms [(1, ⟨some (-4), some (-2)⟩)]) [.max (lit [(1, 1)]), .min (lit [(1, 1)])] []
  (.results [some (-2), some (-4)])
-- objective-only, unbounded below, in a maximisation with a negative coefficient: unbounded
#eval run (doms [(2, ⟨some 0, none⟩)]) [.max (lit [(1, -1)])] [.leq (lit [(2, 1)]) 3]
  (.results [none])
-- objective-only, lower bound 3: max of -x1 is -3
#eval run (doms [(1, ⟨some 3, none⟩), (2, ⟨some 0, none⟩)]) [.max (lit [(1, -1)])]
  [.leq (lit [(2, 1)]) 3] (.results [some (-3)])

/-! ## Many transforms, fresh ids interleaved -/

-- x1 free, x2 ≥ -3, x3 ≤ 4, x4 ∈ [-2, 2], x5 = 1, x6 ∈ [0, 5].
-- x1 + x2 ≤ 10, x1 - x2 ≤ 2, x1 - x2 ≥ -8.
-- max of the sum of all six: 10 + 4 + 2 + 1 + 5 = 22.
-- min x1 + x2 + x4: x2 = -3, x1 = -11, x4 = -2: -16.
-- min of the sum: x3 is unbounded below: unbounded.
def many : VarDomainMap :=
  doms [(2, ⟨some (-3), none⟩), (3, ⟨none, some 4⟩), (4, ⟨some (-2), some 2⟩),
    (5, ⟨some 1, some 1⟩), (6, ⟨some 0, some 5⟩)]
#eval run many
  [.max (lit [(1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1)]),
   .min (lit [(1, 1), (2, 1), (4, 1)]),
   .min (lit [(1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1)])]
  [.leq (lit [(1, 1), (2, 1)]) 10, .leq (lit [(1, 1), (2, -1)]) 2, .geq (lit [(1, 1), (2, -1)]) (-8)]
  (.results [some 22, some (-16), none])
#eval (preprocess (collectAllVars
    [.max (lit [(1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1)])]
    [.leq (lit [(1, 1), (2, 1)]) 10]) [.max (lit [(1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1)])]
    many [.leq (lit [(1, 1), (2, 1)]) 10]).2.2

-- the same problem with the ids spread out and in the opposite order
-- (x1 ↦ 40, x2 ↦ 31, x3 ↦ 22, x4 ↦ 13, x5 ↦ 7, x6 ↦ 0), so the fresh ids are handed out
-- to the variables in the other order, and one variable has id 0
def manyRev : VarDomainMap :=
  doms [(31, ⟨some (-3), none⟩), (22, ⟨none, some 4⟩), (13, ⟨some (-2), some 2⟩),
    (7, ⟨some 1, some 1⟩), (0, ⟨some 0, some 5⟩)]
#eval run manyRev
  [.max (lit [(40, 1), (31, 1), (22, 1), (13, 1), (7, 1), (0, 1)]),
   .min (lit [(40, 1), (31, 1), (13, 1)]),
   .min (lit [(40, 1), (31, 1), (22, 1), (13, 1), (7, 1), (0, 1)])]
  [.leq (lit [(40, 1), (31, 1)]) 10, .leq (lit [(40, 1), (31, -1)]) 2,
   .geq (lit [(40, 1), (31, -1)]) (-8)]
  (.results [some 22, some (-16), none])

-- five free variables in a chain: x1 ≤ x2 ≤ x3 ≤ x4 ≤ x5 ≤ 9, x1 ≥ -9;
-- max x1 = 9, min x5 = -9, max x5 - x1 = 18, min x3 - 2·x1 … = x3 - 2·x1 ≥ x1 - 2·x1 = -x1 ≥ -9
#eval run (doms [])
  [.max (lit [(1, 1)]), .min (lit [(5, 1)]), .max (lit [(5, 1), (1, -1)]),
   .min (lit [(3, 1), (1, -2)])]
  [.leq (lit [(1, 1), (2, -1)]) 0, .leq (lit [(2, 1), (3, -1)]) 0, .leq (lit [(3, 1), (4, -1)]) 0,
   .leq (lit [(4, 1), (5, -1)]) 0, .leq (lit [(5, 1)]) 9, .geq (lit [(1, 1)]) (-9)]
  (.results [some 9, some (-9), some 18, some (-9)])

/-! ## Domain entries for ids above every mentioned id (the ids that become fresh) -/

-- mentioned: 1 (≥ 3, shift) and 2 (free, split). Fresh ids are 3, 4 (for 2) and 5 (for 1).
-- The domain map has entries for 3 (fixed at 100), 4 (empty) and 5 (≥ 7): all to be ignored.
-- x1 + x2 ≤ 10, x2 ≤ 4: max x1 + x2 = 10; min x1 - x2 = 3 - 4 = -1; min x2 unbounded.
#eval run
  (doms [(1, ⟨some 3, none⟩), (3, ⟨some 100, some 100⟩), (4, ⟨some 5, some 1⟩), (5, ⟨some 7, none⟩)])
  [.max (lit [(1, 1), (2, 1)]), .min (lit [(1, 1), (2, -1)]), .min (lit [(2, 1)])]
  [.leq (lit [(1, 1), (2, 1)]) 10, .leq (lit [(2, 1)]) 4]
  (.results [some 10, some (-1), none])
-- an entry far above, and one exactly at `max + 1` with an upper bound only
#eval run (doms [(1, ⟨some (-2), some 6⟩), (2, ⟨none, some (-50)⟩), (1000, ⟨some 1, some 0⟩)])
  [.max (lit [(1, 1)]), .min (lit [(1, 1)])] [.leq (lit [(1, 2)]) 8]
  (.results [some 4, some (-2)])
-- only id 0 is mentioned; entries for 1 and 2, which the split of 0 takes
#eval run (doms [(1, ⟨some 9, some 9⟩), (2, ⟨some 9, some 9⟩)])
  [.max (lit [(0, 1)]), .min (lit [(0, 1)])] [.leq (lit [(0, 1)]) (-5)]
  (.results [some (-5), none])
