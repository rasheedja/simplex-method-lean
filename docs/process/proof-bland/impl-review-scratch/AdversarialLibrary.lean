import Linear

/-!
# Reviewer's evaluation, against the library (implementation review, point 3)

`review-scratch/Adversarial.lean` of the plan review, changed in three places:

* it imports the library at the reviewed commit, which now has the theorem

  ```
  theorem simplexPivot_terminates_of_varsBelow {z : Var} {d : Dict} {N : Nat} (hf : d.Feasible z)
      (hz : z ∈ d) (hN : d.VarsBelow N) : ∃ r, simplexPivot (2 ^ N) z d = .ok r
  ```

* `varsBelowB` tests `Dict.VarsBelow`, and `answers_of_tests` applies the library theorem to
  a dictionary that passes the three tests, so each run below is an instance of the theorem;
* a run has fuel `2 ^ N`, the theorem's own amount, and not `2 ^ N + 1`.

A run that does not answer, makes `2 ^ N` pivots or more, or visits a basis twice would
contradict the library theorem.

    nix develop -c lake env lean --run docs/process/proof-bland/impl-review-scratch/AdversarialLibrary.lean <family> [args]

Families: `hand`, `small z`, `wide layout part parts`, `random seed count`.
-/

open Linear.Simplex Std

namespace BlandReview

/-! ## The hypotheses, as tests -/

/-- `Dict.Feasible z d` as a test: no basic variable has a nonzero coefficient in any row,
and every row other than the row of `z` has a non-negative constant. -/
def feasibleB (z : Var) (d : Dict) : Bool :=
  d.toList.all fun entry =>
    d.keys.all (fun b => coeff entry.2.varMapSum b == 0) &&
      (entry.1 == z || decide (0 ≤ entry.2.constant))

/-- The test is sound: a dictionary that passes it is `Feasible`. -/
theorem feasible_of_feasibleB {z : Var} {d : Dict} (h : feasibleB z d = true) : d.Feasible z := by
  unfold feasibleB at h
  rw [List.all_eq_true] at h
  refine ⟨fun v row hv b hb => ?_, fun v row hv hvz => ?_⟩
  · have := h (v, row) (TreeMap.mem_toList_iff_getElem?_eq_some.mpr hv)
    simp only [Bool.and_eq_true, List.all_eq_true] at this
    exact beq_iff_eq.mp (this.1 b (TreeMap.mem_keys.mpr hb))
  · have := h (v, row) (TreeMap.mem_toList_iff_getElem?_eq_some.mpr hv)
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    exact this.2.resolve_left hvz

/-- The least `N` with every basic variable and every key of every row below `N`. -/
def bound (d : Dict) : Nat :=
  d.toList.foldl
    (fun acc entry => max acc (max (entry.1 + 1) (entry.2.varMapSum.keys.foldl (fun a k => max a (k + 1)) 0)))
    0

/-- `Dict.VarsBelow N d` as a test. -/
def varsBelowB (N : Nat) (d : Dict) : Bool :=
  d.toList.all fun entry =>
    decide (entry.1 < N) && entry.2.varMapSum.keys.all fun w => decide (w < N)

/-- The test is sound: a dictionary that passes it has its variables below `N`. -/
theorem varsBelow_of_varsBelowB {N : Nat} {d : Dict} (h : varsBelowB N d = true) :
    d.VarsBelow N := by
  unfold varsBelowB at h
  rw [List.all_eq_true] at h
  intro v row hv
  have := h (v, row) (TreeMap.mem_toList_iff_getElem?_eq_some.mpr hv)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
  exact ⟨this.1, fun w hw => this.2 w (TreeMap.mem_keys.mpr hw)⟩

/-- **What the library theorem says of a dictionary that passes the three tests**: the run
with fuel `2 ^ N` answers. `Stats.run` below runs exactly this, on dictionaries that pass. -/
theorem answers_of_tests {z : Var} {d : Dict} {N : Nat} (hf : feasibleB z d = true)
    (hz : d.contains z = true) (hN : varsBelowB N d = true) :
    ∃ r, simplexPivot (2 ^ N) z d = .ok r :=
  simplexPivot_terminates_of_varsBelow (feasible_of_feasibleB hf)
    (TreeMap.mem_iff_contains.mpr hz) (varsBelow_of_varsBelowB hN)

/-- Does some row hold a basic variable as a key (necessarily with coefficient 0)? Such a
dictionary is `WellFormed` and not `WellFormedKeys`. -/
def hasBasicKey (d : Dict) : Bool :=
  d.toList.any fun entry => d.keys.any fun b => entry.2.varMapSum.contains b

/-! ## The loop, traced -/

/-- The loop of `simplexPivot`, returning the bases it visits and the number of ties the
ratio test broke as well. Outcome: 0 optimal, 1 unbounded, 2 out of fuel, 3 impossible. -/
def trace : Nat → Var → Dict → List (List Var) × Nat
  | 0, _, d => ([d.keys], 2)
  | fuel + 1, z, d =>
    match d[z]? with
    | none => ([d.keys], 3)
    | some rowz =>
      match (rowz.varMapSum.filter (fun _ c => c > 0)).minKey? with
      | none => ([d.keys], 0)
      | some e =>
        match simplexPivot.ratioTest z d e with
        | none => ([d.keys], 1)
        | some l =>
          match pivot l e d with
          | .error _ => ([d.keys], 3)
          | .ok d' =>
            let (bs, r) := trace fuel z d'
            (d.keys :: bs, r)

def outcomeOf : Except SolverError (Option Dict) → Nat
  | .ok (some _) => 0
  | .ok none => 1
  | .error .outOfFuel => 2
  | .error (.impossible _) => 3

def pairwiseDistinct : List (List Var) → Bool
  | [] => true
  | x :: xs => !xs.contains x && pairwiseDistinct xs

structure Stats where
  runs : Nat := 0
  skipped : Nat := 0
  optimal : Nat := 0
  unbounded : Nat := 0
  outOfFuel : Nat := 0
  impossible : Nat := 0
  repeated : Nat := 0
  disagree : Nat := 0
  tooLong : Nat := 0
  maxPivots : Nat := 0
  totalPivots : Nat := 0
  basicKeys : Nat := 0
  firstBad : Option (Var × List (Var × List (Var × SimplexNum) × SimplexNum)) := none
  deriving Repr

def dictData (d : Dict) : List (Var × List (Var × SimplexNum) × SimplexNum) :=
  d.toList.map fun entry => (entry.1, entry.2.varMapSum.toList, entry.2.constant)

/-- One run with fuel `2 ^ N`. A dictionary that does not pass the three tests of
`answers_of_tests` is counted as skipped and not run. -/
def Stats.run (s : Stats) (z : Var) (d : Dict) : Stats :=
  let n := bound d
  if !(feasibleB z d && d.contains z && varsBelowB n d) then { s with skipped := s.skipped + 1 } else
  let fuel := 2 ^ n
  let (bases, r) := trace fuel z d
  let pivots := bases.length - 1
  let r' := outcomeOf (simplexPivot fuel z d)
  let bad := r ≥ 2 || r' != r || !pairwiseDistinct bases || pivots ≥ 2 ^ n
  { runs := s.runs + 1
    skipped := s.skipped
    optimal := s.optimal + (if r == 0 then 1 else 0)
    unbounded := s.unbounded + (if r == 1 then 1 else 0)
    outOfFuel := s.outOfFuel + (if r == 2 then 1 else 0)
    impossible := s.impossible + (if r == 3 then 1 else 0)
    repeated := s.repeated + (if pairwiseDistinct bases then 0 else 1)
    disagree := s.disagree + (if r' == r then 0 else 1)
    tooLong := s.tooLong + (if pivots ≥ 2 ^ n then 1 else 0)
    maxPivots := max s.maxPivots pivots
    totalPivots := s.totalPivots + pivots
    basicKeys := s.basicKeys + (if hasBasicKey d then 1 else 0)
    firstBad := if bad && s.firstBad.isNone then some (z, dictData d) else s.firstBad }

/-! ## Family `hand`: one dictionary per awkward feature -/

def row (entries : List (Var × SimplexNum)) (constant : SimplexNum) : DictValue :=
  { varMapSum := TreeMap.ofList entries, constant := constant }

/-- Chvátal's cycling example as a dictionary, with the given objective variable, structural
variables `xs` (four) and slack variables `ss` (three). -/
def chvatal (z : Var) (xs ss : List Var) : Dict :=
  let x (i : Nat) : Var := xs.getD i 0
  let s (i : Nat) : Var := ss.getD i 0
  TreeMap.ofList
    [ (z, row [(x 0, 10), (x 1, -57), (x 2, -9), (x 3, -24)] 0)
    , (s 0, row [(x 0, -1/2), (x 1, 11/2), (x 2, 5/2), (x 3, -9)] 0)
    , (s 1, row [(x 0, -1/2), (x 1, 3/2), (x 2, 1/2), (x 3, -1)] 0)
    , (s 2, row [(x 0, -1)] 1) ]

/-- The same dictionary with every basic variable added to every row as a key with
coefficient 0, and one more zero key at a variable that occurs nowhere else. -/
def withZeroKeys (extra : Var) (d : Dict) : Dict :=
  d.map fun _ r =>
    { r with varMapSum := (d.keys ++ [extra]).foldl (fun m b => m.insert b 0) r.varMapSum }

def hand : List (String × Var × Dict) :=
  [ ("only the row of z, empty", 0, TreeMap.ofList [(0, row [] 0)])
  , ("only the row of z, with itself and id 40 as zero keys", 3,
      TreeMap.ofList [(3, row [(3, 0), (40, 0)] (-7))])
  , ("row of z with one positive coefficient and no other row: unbounded", 5,
      TreeMap.ofList [(5, row [(2, 1)] 0)])
  , ("chvatal, z smallest", 0, chvatal 0 [1, 2, 3, 4] [5, 6, 7])
  , ("chvatal, z largest", 8, chvatal 8 [1, 2, 3, 4] [5, 6, 7])
  , ("chvatal, z in the middle, slacks below the structural variables", 4,
      chvatal 4 [5, 6, 7, 8] [1, 2, 3])
  , ("chvatal, structural variables in reverse order, z smallest", 0,
      chvatal 0 [4, 3, 2, 1] [7, 6, 5])
  , ("chvatal, every basic variable a zero key of every row, zero key 9 nowhere else", 0,
      withZeroKeys 9 (chvatal 0 [1, 2, 3, 4] [5, 6, 7]))
  , ("chvatal with ids 10..16 and a zero key at id 20 (N = 21, fuel 2^21)", 17,
      withZeroKeys 20 (chvatal 17 [10, 11, 12, 13] [14, 15, 16]))
  , ("chvatal with a non-basic id 60 (N = 61, fuel 2^61)", 0,
      chvatal 0 [1, 2, 3, 60] [5, 6, 7])
  , ("three rows tied at ratio 0, leaving variables 9, 2, 5", 0,
      TreeMap.ofList
        [ (0, row [(1, 1), (3, 1)] 0), (9, row [(1, -1), (3, 1)] 0), (2, row [(1, -2), (3, -1)] 0)
        , (5, row [(1, -3)] 0) ])
  , ("tie between rows at a positive ratio", 7,
      TreeMap.ofList
        [ (7, row [(1, 1), (2, 1)] (-3)), (3, row [(1, -1), (2, -1)] 2)
        , (4, row [(1, -2), (2, 1)] 4), (6, row [(1, -1/2)] 1) ])
  , ("row of z has only non-positive coefficients, other rows degenerate", 2,
      TreeMap.ofList [(2, row [(0, -1), (1, 0)] 5), (3, row [(0, -1), (1, -1)] 0)])
  , ("a row with no entries and constant 0 next to a degenerate row", 1,
      TreeMap.ofList [(1, row [(0, 1)] 0), (2, row [] 0), (3, row [(0, -1)] 0)]) ]

/-! ## Families `small` and `wide`: every dictionary of a shape

Rows of `z` and of the other basic variables; one entry per row and non-basic variable, taken
from `-1`, absent, `1`; every constant 0, so every pivot is degenerate. -/

def entryOf : Nat → Option SimplexNum
  | 0 => none
  | 1 => some 1
  | _ => some (-1)

/-- The dictionary number `idx` of a shape: digit `i * k + j` of `idx` in base 3 is the
entry of row `i` at non-basic variable `j`. -/
def shaped (z : Var) (basics nonbasics : List Var) (idx : Nat) : Dict :=
  let rows := z :: basics
  let k := nonbasics.length
  TreeMap.ofList ((List.range rows.length).map fun i =>
    (rows.getD i 0,
      row ((List.range k).filterMap fun j =>
        (entryOf (idx / 3 ^ (i * k + j) % 3)).map fun c => (nonbasics.getD j 0, c)) 0))

/-- Every way to choose `k` elements of a list, in order. -/
def choose : Nat → List Var → List (List Var)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (choose k xs).map (x :: ·) ++ choose (k + 1) xs

/-- `small z`: ids 0..5, the objective variable `z`, every choice of two other basic
variables, every one of the `3 ^ 9` dictionaries. -/
def small (z : Var) : Stats := Id.run do
  let others := (List.range 6).filter (· != z)
  let mut s : Stats := {}
  for basics in choose 2 others do
    let nonbasics := others.filter (fun v => !basics.contains v)
    for idx in List.range (3 ^ 9) do
      s := s.run z (shaped z basics nonbasics idx)
  return s

/-- The layouts of `wide`: ids 0..6, two basic variables besides `z`, four non-basic. -/
def wideLayouts : List (Var × List Var) :=
  [ (0, [1, 2]), (0, [5, 6]), (0, [2, 5]), (3, [0, 1]), (3, [5, 6]), (3, [1, 5])
  , (6, [0, 1]), (6, [4, 5]), (6, [1, 4]) ]

/-- `wide layout part parts`: the dictionaries of one layout whose number is `part` modulo
`parts`, out of `3 ^ 12`. -/
def wide (layout part parts : Nat) : Stats := Id.run do
  let (z, basics) := wideLayouts.getD layout (0, [1, 2])
  let nonbasics := (List.range 7).filter (fun v => v != z && !basics.contains v)
  let mut s : Stats := {}
  let mut idx := part
  while idx < 3 ^ 12 do
    s := s.run z (shaped z basics nonbasics idx)
    idx := idx + parts
  return s

/-! ## Family `random` -/

def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616

def pick (s n : Nat) : Nat := (s / 4294967296) % n

/-- A random feasible dictionary: `m` rows besides the row of `z`, `n` non-basic variables,
the ids a random arrangement of `0 .. m + n` with a gap now and then; coefficients in
`-3 .. 3` with many zeros, some of them explicit; basic variables as zero keys now and then;
constants 0 three times out of four; the constant of the row of `z` of either sign. -/
def randomDict (seed m n : Nat) : Nat × Var × Dict := Id.run do
  let mut s := seed
  let mut ids : List Var := []
  for v in List.range (m + n + 1) do
    s := lcg s
    let pos := pick s (ids.length + 1)
    s := lcg s
    let v' := if pick s 6 == 0 then v + m + n + 1 else v
    ids := ids.take pos ++ [v'] ++ ids.drop pos
  let basics := ids.take (m + 1)
  let z := ids.getD 0 0
  let mut entries : List (Var × DictValue) := []
  for i in List.range (m + 1) do
    let mut cs : List (Var × SimplexNum) := []
    for j in List.range n do
      s := lcg s
      let r := pick s 10
      let c : SimplexNum :=
        if r < 4 then 0 else if r < 7 then (Int.ofNat (r - 3) : Int) else -(Int.ofNat (r - 6) : Int)
      s := lcg s
      if c != 0 || pick s 4 == 0 then cs := (ids.getD (m + 1 + j) 0, c) :: cs
    for b in basics do
      s := lcg s
      if pick s 5 == 0 then cs := (b, 0) :: cs
    s := lcg s
    let b : SimplexNum := if pick s 4 == 0 then (Int.ofNat (pick (lcg s) 3 + 1) : Int) else 0
    s := lcg s
    let bz : SimplexNum := (Int.ofNat (pick s 7) : Int) - 3
    entries := (ids.getD i 0, row cs (if i == 0 then bz else b)) :: entries
  return (s, z, TreeMap.ofList entries)

def random (seed count : Nat) : Stats := Id.run do
  let mut s := seed
  let mut acc : Stats := {}
  for i in List.range count do
    let (s', z, d) := randomDict s (2 + i % 3) (3 + i % 4)
    s := s'
    acc := acc.run z d
  return acc

end BlandReview

open BlandReview in
def main (args : List String) : IO Unit := do
  let num (i : Nat) (default : Nat) : Nat := (args[i]? >>= String.toNat?).getD default
  match args.head? with
  | some "hand" =>
    for (name, z, d) in hand do
      let s := ({} : Stats).run z d
      IO.println s!"{name}: N={bound d} feasible={feasibleB z d} basicKeys={hasBasicKey d} pivots={s.maxPivots} optimal={s.optimal} unbounded={s.unbounded} outOfFuel={s.outOfFuel} impossible={s.impossible} repeated={s.repeated} disagree={s.disagree} tooLong={s.tooLong} skipped={s.skipped}"
  | some "small" => IO.println s!"small z={num 1 0}: {repr (small (num 1 0))}"
  | some "wide" =>
    IO.println s!"wide layout={num 1 0} part={num 2 0}/{num 3 1}: {repr (wide (num 1 0) (num 2 0) (num 3 1))}"
  | some "random" =>
    IO.println s!"random seed={num 1 1} count={num 2 1000}: {repr (random (num 1 1) (num 2 1000))}"
  | _ => IO.println "usage: hand | small z | wide layout part parts | random seed count"
