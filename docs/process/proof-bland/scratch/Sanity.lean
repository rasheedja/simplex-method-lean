import Linear.Simplex.Solver.TwoPhase

/-!
# Sanity: `simplexPivot` on the classical cycling examples, and on random
degenerate dictionaries

Before proving that `simplexPivot` terminates, check by evaluation that what the
proof claims is true of this code:

* the bases along a run are pairwise distinct (the claim of Bland's argument);
* the run answers (no out of fuel, no "impossible" error);
* the traced copy of the loop used here returns what `simplexPivot` returns.

Run with `nix develop -c lake env lean --run <this file>`; the `#eval`s at the
end are small and run with `lake env lean <this file>` as well.
-/

open Linear.Simplex

namespace BlandSanity

/-- The loop of `simplexPivot`, returning the dictionaries it visits as well. -/
def trace : Nat → Var → Dict → List Dict × Except SolverError (Option Dict)
  | 0, _, d => ([d], .error .outOfFuel)
  | fuel + 1, z, d =>
    match d[z]? with
    | none => ([d], .error (.impossible "simplexPivot: objective row missing from the dictionary"))
    | some rowz =>
      match (rowz.varMapSum.filter (fun _ c => c > 0)).minKey? with
      | none => ([d], .ok (some d))
      | some e =>
        match simplexPivot.ratioTest z d e with
        | none => ([d], .ok none)
        | some l =>
          match pivot l e d with
          | .error err => ([d], .error err)
          | .ok d' =>
            let (ds, r) := trace fuel z d'
            (d :: ds, r)

/-- A dictionary as plain data, for comparison. -/
def dictData (d : Dict) : List (Var × List (Var × SimplexNum) × SimplexNum) :=
  d.toList.map (fun (v, row) => (v, row.varMapSum.toList, row.constant))

def outcomeData : Except SolverError (Option Dict) →
    Nat × Option (List (Var × List (Var × SimplexNum) × SimplexNum))
  | .ok (some d) => (0, some (dictData d))
  | .ok none => (1, none)
  | .error .outOfFuel => (2, none)
  | .error (.impossible _) => (3, none)

def pairwiseDistinct (l : List (List Var)) : Bool :=
  match l with
  | [] => true
  | x :: xs => !xs.contains x && pairwiseDistinct xs

/-- What one run is checked for. -/
structure Verdict where
  /-- pivots made -/
  pivots : Nat
  /-- the bases along the run are pairwise distinct -/
  distinct : Bool
  /-- 0 optimal, 1 unbounded, 2 out of fuel, 3 impossible -/
  outcome : Nat
  /-- the traced loop and `simplexPivot` agree -/
  agrees : Bool
  /-- pivots that did not change the objective constant -/
  degenerate : Nat
  deriving Repr

def objConst (z : Var) (d : Dict) : SimplexNum :=
  match d[z]? with
  | some row => row.constant
  | none => 0

def countDegenerate (z : Var) : List Dict → Nat
  | a :: b :: rest => (if objConst z a == objConst z b then 1 else 0) + countDegenerate z (b :: rest)
  | _ => 0

def check (fuel : Nat) (z : Var) (d : Dict) : Verdict :=
  let (ds, r) := trace fuel z d
  { pivots := ds.length - 1
    distinct := pairwiseDistinct (ds.map (·.keys))
    outcome := (outcomeData r).1
    agrees := outcomeData r == outcomeData (simplexPivot fuel z d)
    degenerate := countDegenerate z ds }

/-! ## The slack dictionary of `max c·x, A x ≤ b, x ≥ 0` -/

/-- `ids` gives the variable of each column (the structural variables first,
then one slack per row); `z` is the objective variable. -/
def slackDict (z : Var) (ids : List Var) (obj : List SimplexNum)
    (rows : List (List SimplexNum × SimplexNum)) : Dict :=
  let n := obj.length
  let col (j : Nat) : Var := ids.getD j 0
  let expr (cs : List SimplexNum) (sign : SimplexNum) : VarLitMapSum :=
    Std.TreeMap.ofList ((List.range n).filterMap (fun j =>
      let c := cs.getD j 0
      if c == 0 then none else some (col j, sign * c)))
  let basicRows : List (Var × DictValue) :=
    (List.range rows.length).map (fun i =>
      let (cs, b) := rows.getD i ([], 0)
      (col (n + i), { varMapSum := expr cs (-1), constant := b }))
  Std.TreeMap.ofList ((z, { varMapSum := expr obj 1, constant := 0 }) :: basicRows)

/-- Chvátal's example: the largest-coefficient rule cycles on it. -/
def chvatal : List SimplexNum × List (List SimplexNum × SimplexNum) :=
  ( [10, -57, -9, -24]
  , [ ([1/2, -11/2, -5/2, 9], 0), ([1/2, -3/2, -1/2, 1], 0), ([1, 0, 0, 0], 1) ] )

/-- Beale's example, as a maximisation. -/
def beale : List SimplexNum × List (List SimplexNum × SimplexNum) :=
  ( [3/4, -150, 1/50, -6]
  , [ ([1/4, -60, -1/25, 9], 0), ([1/2, -90, -1/50, 3], 0), ([0, 0, 1, 0], 1) ] )

/-- Kuhn's example, as a maximisation. -/
def kuhn : List SimplexNum × List (List SimplexNum × SimplexNum) :=
  ( [2, 3, -1, -12]
  , [ ([-2, -9, 1, 9], 0), ([1/3, 1, -1/3, -2], 0), ([2, 3, -1, -12], 2) ] )

def insertEverywhere {α : Type} (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertEverywhere x ys).map (y :: ·)

def perms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (insertEverywhere x)

/-- The summary of many runs. -/
structure Summary where
  runs : Nat := 0
  maxPivots : Nat := 0
  totalPivots : Nat := 0
  degeneratePivots : Nat := 0
  notDistinct : Nat := 0
  optimal : Nat := 0
  unbounded : Nat := 0
  outOfFuel : Nat := 0
  impossible : Nat := 0
  disagree : Nat := 0
  deriving Repr

def Summary.add (s : Summary) (v : Verdict) : Summary :=
  { runs := s.runs + 1
    maxPivots := max s.maxPivots v.pivots
    totalPivots := s.totalPivots + v.pivots
    degeneratePivots := s.degeneratePivots + v.degenerate
    notDistinct := s.notDistinct + (if v.distinct then 0 else 1)
    optimal := s.optimal + (if v.outcome == 0 then 1 else 0)
    unbounded := s.unbounded + (if v.outcome == 1 then 1 else 0)
    outOfFuel := s.outOfFuel + (if v.outcome == 2 then 1 else 0)
    impossible := s.impossible + (if v.outcome == 3 then 1 else 0)
    disagree := s.disagree + (if v.agrees then 0 else 1) }

/-- Every renumbering of the seven variables of an example, for the given
objective variable, with fuel 200. -/
def cyclerSummary (z : Var) (base : List Var)
    (ex : List SimplexNum × List (List SimplexNum × SimplexNum)) : Summary :=
  (perms base).foldl (fun s ids => s.add (check 200 z (slackDict z ids ex.1 ex.2))) {}

/-! ## Random degenerate dictionaries -/

def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616

/-- A number below `n` from the high bits of the state. -/
def pick (s n : Nat) : Nat := (s / 4294967296) % n

/-- A feasible dictionary with `m` rows and `n` columns: small integer
coefficients with many zeros, constants 0 most of the time, the variables
numbered by a pseudo-random permutation of `0, …, m + n`, the objective
variable among them. Returns the next state too. -/
def randomDict (seed m n : Nat) : Nat × Var × Dict := Id.run do
  let mut s := seed
  -- a pseudo-random permutation of 0..m+n by repeated insertion
  let mut ids : List Var := []
  for v in List.range (m + n + 1) do
    s := lcg s
    let pos := pick s (ids.length + 1)
    ids := ids.take pos ++ [v] ++ ids.drop pos
  let z := ids.getD (m + n) 0
  let mut entries : List (Var × DictValue) := []
  for i in List.range (m + 1) do
    let mut cs : List (Var × SimplexNum) := []
    for j in List.range n do
      s := lcg s
      let r := pick s 9
      -- 0 with probability 3/9, otherwise -3..3 without 0
      let c : SimplexNum := if r < 3 then 0 else if r < 6 then (Int.ofNat (r - 2) : Int) else -(Int.ofNat (r - 5) : Int)
      s := lcg s
      -- an explicit zero key now and then
      if c != 0 || pick s 4 == 0 then cs := (ids.getD (m + j) 0, c) :: cs
    s := lcg s
    let b : SimplexNum := if pick s 4 == 0 then (Int.ofNat (pick (lcg s) 3 + 1) : Int) else 0
    s := lcg s
    let key := if i == m then z else ids.getD i 0
    entries := (key, { varMapSum := Std.TreeMap.ofList cs, constant := if i == m then 0 else b }) :: entries
  return (s, z, Std.TreeMap.ofList entries)

def randomSummary (seed count m n fuel : Nat) : Summary := Id.run do
  let mut s := seed
  let mut acc : Summary := {}
  for _ in List.range count do
    let (s', z, d) := randomDict s m n
    s := s'
    acc := acc.add (check fuel z d)
  return acc

end BlandSanity

open BlandSanity in
def main (args : List String) : IO Unit := do
  let count := (args.head? >>= String.toNat?).getD 2000
  IO.println "cycling examples, every renumbering of the 7 variables, z = 0 / 4 / 9"
  for (name, ex) in [("chvatal", chvatal), ("beale", beale), ("kuhn", kuhn)] do
    for z in [0, 4, 9] do
      IO.println s!"{name} z={z}: {repr (cyclerSummary z [1, 2, 3, 5, 6, 7, 8] ex)}"
  IO.println s!"random degenerate dictionaries, {count} per shape, fuel 5000"
  for (m, n) in [(2, 2), (3, 3), (3, 5), (4, 4), (5, 3), (5, 6), (6, 8)] do
    IO.println s!"m={m} n={n}: {repr (randomSummary (1000 * m + n) count m n 5000)}"

-- The three examples in their textbook numbering, objective variable last.
#eval BlandSanity.check 200 8 (BlandSanity.slackDict 8 [1, 2, 3, 4, 5, 6, 7] BlandSanity.chvatal.1 BlandSanity.chvatal.2)
#eval BlandSanity.check 200 8 (BlandSanity.slackDict 8 [1, 2, 3, 4, 5, 6, 7] BlandSanity.beale.1 BlandSanity.beale.2)
#eval BlandSanity.check 200 8 (BlandSanity.slackDict 8 [1, 2, 3, 4, 5, 6, 7] BlandSanity.kuhn.1 BlandSanity.kuhn.2)
