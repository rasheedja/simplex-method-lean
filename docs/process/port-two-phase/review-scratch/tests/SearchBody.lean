
/-! Reviewer scratch: looks for an input on which the real port and the mutant
in `Linear.Simplex.Mutant` (written above by `mutants.py dual`) give different
results, through `findFeasibleSolution` and through `twoPhaseSimplex`. -/

open Linear.Simplex

namespace Search

def showQ (q : Rat) : String := if q.den == 1 then s!"{q.num}" else s!"({q.num})/{q.den}"

def showM (m : VarLitMap) : String :=
  "{" ++ ", ".intercalate (m.toList.map fun (k, v) => s!"{k}:{showQ v}") ++ "}"

def showC : PolyConstraint → String
  | .leq l r => s!"LEQ {showM l} {showQ r}"
  | .geq l r => s!"GEQ {showM l} {showQ r}"
  | .eq l r => s!"EQ {showM l} {showQ r}"

def lcg (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

def draws (seed n : Nat) : Array Nat :=
  ((List.range n).foldl
    (fun (acc : Nat × Array Nat) _ => let s := lcg acc.1; (s, acc.2.push (s / 65536)))
    (seed * 7919 + 17, #[])).2

def coeffs : Array (Option Rat) :=
  #[none, some (-1), some 1, some 2, some 0, some (-2), none, some 1, some 3, some (-1)]

def rhss : Array Rat := #[0, 0, 0, 0, 1, -1, 2, 0]

/-- Small systems that are mostly equations with right-hand side 0, so that
phase one often ends with artificial variables basic at zero. -/
def randomSystem (seed : Nat) : List PolyConstraint :=
  let rs := draws seed 64
  let nVars := 2 + rs[0]! % 3
  let nCons := 2 + rs[1]! % 3
  (List.range nCons).map fun j =>
    let lhs : VarLitMap :=
      Std.TreeMap.ofList ((List.range nVars).filterMap fun i =>
        (coeffs[rs[4 + 6 * j + i]! % 10]!).map fun c => (i + 1, c))
    let rhs : Rat := rhss[rs[40 + j]! % 8]!
    match rs[50 + j]! % 5 with
    | 0 => .leq lhs rhs
    | 1 => .geq lhs rhs
    | _ => .eq lhs rhs

def objectiveOf (seed : Nat) : ObjectiveFunction :=
  let rs := draws (seed + 1000003) 8
  let m : VarLitMap :=
    Std.TreeMap.ofList ((List.range 4).filterMap fun i =>
      (coeffs[rs[1 + i]! % 10]!).map fun c => (i + 1, c))
  if rs[0]! % 2 == 0 then .max m else .min m

def nonNeg (cs : List PolyConstraint) (o : ObjectiveFunction) : VarDomainMap :=
  ⟨Std.TreeMap.ofList ((collectAllVars [o] cs).toList.map fun v => (v, nonNegative))⟩

def run (count : Nat) : IO Unit := do
  let mut phaseOneDiffers := 0
  let mut wholeDiffers := 0
  let mut withArtificial := 0
  let mut shown := 0
  for seed in List.range count do
    let cs := randomSystem seed
    let a := findFeasibleSolution 1000 cs
    let b := Mutant.findFeasibleSolution 1000 cs
    match a with
    | .ok (some fs) => if !fs.artificialVars.isEmpty then withArtificial := withArtificial + 1
    | _ => pure ()
    let o := objectiveOf seed
    let d := nonNeg cs o
    let wholeSame := twoPhaseSimplex 1000 d [o] cs == Mutant.twoPhaseSimplex 1000 d [o] cs
    if !wholeSame then wholeDiffers := wholeDiffers + 1
    if !(a == b) then
      phaseOneDiffers := phaseOneDiffers + 1
      if shown < 5 then
        shown := shown + 1
        IO.println s!"seed {seed}: [{", ".intercalate (cs.map showC)}]"
    else if !wholeSame && shown < 5 then
      shown := shown + 1
      IO.println s!"seed {seed} (twoPhaseSimplex only): [{", ".intercalate (cs.map showC)}]"
  IO.println s!"{count} systems, {withArtificial} feasible with artificial variables: findFeasibleSolution differs on {phaseOneDiffers}, twoPhaseSimplex on {wholeDiffers}"

end Search

def main (args : List String) : IO Unit := Search.run (args.head!.toNat!)
