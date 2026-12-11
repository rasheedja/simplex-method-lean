import Linear

/-! Reviewer's scratch (plan review of proof/sound, round 1, point 2). Evaluation only: the
hypothesis of `terminates_of_simplexPivot` on the classical degenerate dictionary on which the
largest-coefficient rule cycles (Chvátal, *Linear Programming*, ch. 3), and on Beale's. Not a
proof of anything; it shows that the port's rule gets out of the cycle, as Bland's does.

    nix develop -c lake env lean docs/process/proof-sound/review-scratch/Cycling.lean
-/

open Linear.Simplex Std

def row (c : SimplexNum) (l : List (Var × SimplexNum)) : DictValue :=
  { varMapSum := TreeMap.ofList l, constant := c }

/-- The least fuel up to `bound` with which the run answers, and the answer: the objective
constant of the last dictionary, or "unbounded". -/
def firstAnswer (z : Var) (d : Dict) (bound : Nat) : String :=
  match (List.range (bound + 1)).find? (fun f => (simplexPivot f z d).toOption.isSome) with
  | none => s!"no answer with fuel up to {bound}"
  | some f =>
    match simplexPivot f z d with
    | .ok (some d') => s!"fuel {f}: optimal, objective {(d'[z]?.map (·.constant))}, basis {d'.keys}"
    | .ok none => s!"fuel {f}: unbounded"
    | .error _ => "unreachable"

/-- Chvátal's example. Basic 5, 6, 7; objective variable 8. -/
def chvatal : Dict := TreeMap.ofList
  [ (5, row 0 [(1, -1/2), (2, 11/2), (3, 5/2), (4, -9)])
  , (6, row 0 [(1, -1/2), (2, 3/2), (3, 1/2), (4, -1)])
  , (7, row 1 [(1, -1)])
  , (8, row 0 [(1, 10), (2, -57), (3, -9), (4, -24)]) ]

/-- Beale's example. Basic 5, 6, 7; objective variable 8. -/
def beale : Dict := TreeMap.ofList
  [ (5, row 0 [(1, -1/4), (2, 8), (3, 1), (4, -9)])
  , (6, row 0 [(1, -1/2), (2, 12), (3, 1/2), (4, -3)])
  , (7, row 1 [(3, -1)])
  , (8, row 0 [(1, 3/4), (2, -20), (3, 1/2), (4, -6)]) ]

#eval firstAnswer 8 chvatal 200
#eval firstAnswer 8 beale 200
