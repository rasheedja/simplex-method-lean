import Linear.Simplex.Util

/-!
Reviewer scratch (round 1): prints the same lines as `diff.ghci`, so the two
outputs can be compared with `diff`. Run from the worktree root:

    nix develop -c lake env lean --run docs/process/port-algorithm/review-scratch/Diff.lean > lean.out
-/

open Linear.Simplex

def showQ (q : Rat) : String := s!"{q.num}/{q.den}"

def showM (m : VarLitMap) : String :=
  "[" ++ ",".intercalate (m.toList.map fun (k, v) => s!"{k}:{showQ v}") ++ "]"

def showS (s : Std.TreeSet Var) : String :=
  "{" ++ ",".intercalate (s.toList.map toString) ++ "}"

def showC : PolyConstraint → String
  | .leq l r => "L" ++ showM l ++ "=" ++ showQ r
  | .geq l r => "G" ++ showM l ++ "=" ++ showQ r
  | .eq l r => "E" ++ showM l ++ "=" ++ showQ r

def showCs (cs : List PolyConstraint) : String := " ".intercalate (cs.map showC)

def showD (d : Dict) : String :=
  "{" ++ ";".intercalate (d.toList.map fun (k, v) => s!"{k}=>{showM v.varMapSum}|{showQ v.constant}") ++ "}"

def vm (l : List (Nat × Rat)) : VarLitMap := Std.TreeMap.ofList l

def mkC (k : Nat) (l : VarLitMapSum) (r : Rat) : PolyConstraint :=
  match k with
  | 0 => .leq l r
  | 1 => .geq l r
  | _ => .eq l r

def listsOf (pool : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => pool.flatMap fun x => (listsOf pool n).map (x :: ·)

def runCase (cs : List PolyConstraint) : String :=
  showCs cs ++ " -> " ++ showCs (simplifySystem cs)

def lcg (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

def raws (n seed : Nat) : Array Nat :=
  ((List.range n).foldl
    (fun (acc : Nat × Array Nat) _ => let s := lcg acc.1; (s, acc.2.push (s / 65536)))
    (seed, #[])).2

def lhsU : Array VarLitMapSum :=
  #[∅, vm [(1, 1)], vm [(1, 1), (2, 0)], vm [(2, 1)], vm [(1, -1 / 2), (3, 2)]]

def rhsU : Array Rat := #[0, 5, -3 / 4]

def coeffU : Array Rat := #[-2, -1 / 3, 0, 1 / 2, 1, 3]

def randomSystem (i : Nat) : List PolyConstraint :=
  let rs := raws 36 (i * 7919 + 1)
  let p := rs[0]! % 5 + 1
  let keys : Array (VarLitMapSum × Rat) :=
    (Array.range 5).map fun j => (lhsU[rs[1 + 2 * j]! % 5]!, rhsU[rs[2 + 2 * j]! % 3]!)
  let n := rs[11]! % 13
  (List.range n).map fun t =>
    let key := keys[rs[12 + 2 * t]! % p]!
    mkC (rs[13 + 2 * t]! % 3) key.1 key.2

def randMap (rs : Array Nat) (off : Nat) : VarLitMap :=
  vm ((List.range 5).filterMap fun k =>
    let r := rs[off + k]!
    if r % 3 != 0 then some (k, coeffU[(r / 3) % 6]!) else none)

def randSet (rs : Array Nat) (off : Nat) : Std.TreeSet Var :=
  Std.TreeSet.ofList ((List.range 5).filter fun k => rs[off + k]! % 2 == 0)

def fixBasic (bv : Nat) (m : VarLitMap) : VarLitMap :=
  if m[bv]? == some 0 then m.insert bv 5 else m

def ratioLt (x y : Rat × Nat) : Bool := x.1 < y.1 || (x.1 == y.1 && x.2 < y.2)

def otherCase (i : Nat) : String :=
  let rs := raws 80 (i * 104729 + 7)
  let mA := randMap rs 0
  let mB := randMap rs 5
  let mC := randMap rs 10
  let s1 := randSet rs 17
  let s2 := randSet rs 22
  let t : Tableau :=
    Std.TreeMap.ofList ((List.range 5).filterMap fun bv =>
      if rs[27 + bv]! % 2 == 0
        then some (bv, TableauRow.mk (fixBasic bv (randMap rs (32 + 5 * bv))) coeffU[rs[57 + bv]! % 6]!)
        else none)
  let len := rs[62]! % 7
  let pairs : List (Rat × Nat) :=
    (List.range len).map fun j => (coeffU[rs[63 + 2 * j]! % 6]!, rs[64 + 2 * j]! % 3)
  let ints : List Int := (List.range len).map fun j => ((rs[63 + j]! % 11 : Nat) : Int) - 5
  let r := mapAccumL (fun (s x : Int) => (s * 2 + x, s - x)) 1 ints
  " ; ".intercalate
    [ showM mA
    , showM mB
    , showM mC
    , showS s1
    , showS s2
    , showM (combineVarLitMapSums mA mB)
    , showM (foldVarLitMap [mA, mB, mC])
    , showM (foldVarLitMap [mC, mA])
    , showM (insertWith (· - ·) (rs[15]! % 5) coeffU[rs[16]! % 6]! mA)
    , showM (withoutKeys mA s1)
    , showM (restrictKeys mA s1)
    , showS (keysSet mB)
    , showS (unions [s1, s2, keysSet mC])
    , showD (tableauInDictionaryForm t)
    , match minimumBy ratioLt pairs with
      | none => "N"
      | some (q, v) => showQ q ++ "," ++ toString v
    , toString r.1 ++ "|" ++ ",".intercalate (r.2.map toString)
    ]

def a : VarLitMapSum := vm [(1, 1)]

def pool1 : List PolyConstraint := [0, 1, 2].map fun k => mkC k a 5

def pool2 : List PolyConstraint :=
  [(a, (5 : Rat)), (vm [(1, 1), (2, 0)], 5)].flatMap fun (l, r) => [0, 1, 2].map fun k => mkC k l r

def pool3 : List PolyConstraint :=
  (lhsU.toList.take 4).flatMap fun l =>
    (rhsU.toList.take 2).flatMap fun r => [0, 1, 2].map fun k => mkC k l r

def main : IO Unit := do
  IO.println "# E1"
  for n in List.range 9 do
    for cs in listsOf pool1 n do IO.println (runCase cs)
  IO.println "# E2"
  for n in List.range 7 do
    for cs in listsOf pool2 n do IO.println (runCase cs)
  IO.println "# E3"
  for n in List.range 4 do
    for cs in listsOf pool3 n do IO.println (runCase cs)
  IO.println "# R"
  for i in List.range 20000 do IO.println (runCase (randomSystem i))
  IO.println "# O"
  for i in List.range 5000 do IO.println (otherCase i)
  IO.println "# S"
  IO.println (",".intercalate (coeffU.toList.map fun q => showQ (signum q)))
