
/-! Reviewer scratch: like `SearchBody.lean`, but with random variable domains
and two objectives, so that the transforms are exercised. Compares `preprocess`
(with the system's own variable set and with a smaller, arbitrary one) and
`twoPhaseSimplex` between the real port and the mutant. -/

open Linear.Simplex

namespace Search

def lcg (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

def draws (seed n : Nat) : Array Nat :=
  ((List.range n).foldl
    (fun (acc : Nat × Array Nat) _ => let s := lcg acc.1; (s, acc.2.push (s / 65536)))
    (seed * 7919 + 17, #[])).2

def coeffs : Array (Option Rat) :=
  #[none, some (-1), some 1, some 2, some 0, some (-2), none, some 1, some 3, some (1 / 2)]

def rhss : Array Rat := #[0, 1, 4, -1, 2, 10, -3, 5 / 2]

def varIds : Array Nat := #[1, 2, 4, 7]

def mapAt (rs : Array Nat) (off nVars : Nat) : VarLitMap :=
  Std.TreeMap.ofList ((List.range nVars).filterMap fun i =>
    (coeffs[rs[off + i]! % 10]!).map fun c => (varIds[i]!, c))

def randomCase (seed : Nat) :
    VarDomainMap × List ObjectiveFunction × List PolyConstraint × Std.TreeSet Var :=
  let rs := draws seed 96
  let nVars := 1 + rs[0]! % 4
  let nCons := rs[1]! % 4
  let cs := (List.range nCons).map fun j =>
    let lhs := mapAt rs (4 + 6 * j) nVars
    let rhs : Rat := rhss[rs[40 + j]! % 8]!
    match rs[50 + j]! % 3 with
    | 0 => PolyConstraint.leq lhs rhs
    | 1 => .geq lhs rhs
    | _ => .eq lhs rhs
  let objs := (List.range (1 + rs[2]! % 2)).map fun k =>
    let m := mapAt rs (56 + 5 * k) nVars
    if rs[66 + k]! % 2 == 0 then ObjectiveFunction.max m else .min m
  let domains : List (Var × VarDomain) := (List.range nVars).filterMap fun i =>
    let l : Rat := rhss[rs[70 + i]! % 8]!
    let w : Rat := ((rs[76 + i]! % 4 : Nat) : Rat)
    match rs[82 + i]! % 8 with
    | 0 => none
    | 1 => some (varIds[i]!, nonNegative)
    | 2 => some (varIds[i]!, lowerBoundOnly l)
    | 3 => some (varIds[i]!, upperBoundOnly l)
    | 4 => some (varIds[i]!, boundedRange l (l + w))
    | 5 => some (varIds[i]!, boundedRange l l)
    | 6 => some (varIds[i]!, boundedRange 0 w)
    | _ => some (varIds[i]!, unbounded)
  -- an arbitrary variable set for `preprocess`: some of the ids, whether used or not
  let given := Std.TreeSet.ofList ((List.range 4).filterMap fun i =>
    if rs[88 + i]! % 2 == 0 then some varIds[i]! else none)
  (⟨Std.TreeMap.ofList domains⟩, objs, cs, given)

def run (count : Nat) : IO Unit := do
  let mut preDiffers := 0
  let mut preGivenDiffers := 0
  let mut wholeDiffers := 0
  let mut withTransforms := 0
  let mut feasible := 0
  for seed in List.range count do
    let (d, objs, cs, given) := randomCase seed
    let vars := collectAllVars objs cs
    let p := preprocess vars objs d cs
    if !p.2.2.isEmpty then withTransforms := withTransforms + 1
    if !(p == Mutant.preprocess vars objs d cs) then preDiffers := preDiffers + 1
    if !(preprocess given objs d cs == Mutant.preprocess given objs d cs) then
      preGivenDiffers := preGivenDiffers + 1
    let r := twoPhaseSimplex 1000 d objs cs
    match r with
    | .ok ⟨some _, _⟩ => feasible := feasible + 1
    | _ => pure ()
    if !(r == Mutant.twoPhaseSimplex 1000 d objs cs) then
      wholeDiffers := wholeDiffers + 1
      if wholeDiffers ≤ 3 then IO.println s!"twoPhaseSimplex differs at seed {seed}"
  IO.println s!"{count} cases, {withTransforms} with transforms, {feasible} feasible: preprocess differs on {preDiffers}, preprocess with an arbitrary variable set on {preGivenDiffers}, twoPhaseSimplex on {wholeDiffers}"

end Search

def main (args : List String) : IO Unit := Search.run (args.head!.toNat!)
