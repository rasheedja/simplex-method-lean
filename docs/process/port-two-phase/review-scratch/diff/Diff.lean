import Linear.Simplex.Solver.TwoPhase

/-!
Reviewer scratch (round 1): the Lean half of the differential check. Prints
the same lines as `prelude.ghci` plus a driver, so the two outputs can be
compared with `cmp`. Run from the worktree root:

    nix develop -c lake env lean --run docs/process/port-two-phase/review-scratch/diff/Diff.lean <section> [count]

Scratch code: it uses `partial`, `for` and `!` freely. Nothing here is part of
the library.
-/

open Linear.Simplex

/-! ## Printing -/

def showQ (q : Rat) : String := s!"{q.num}/{q.den}"

def showM (m : VarLitMap) : String :=
  "[" ++ ",".intercalate (m.toList.map fun (k, v) => s!"{k}:{showQ v}") ++ "]"

def showVs (vs : List Var) : String := "(" ++ ",".intercalate (vs.map toString) ++ ")"

def showSet (s : Std.TreeSet Var) : String := "{" ++ ",".intercalate (s.toList.map toString) ++ "}"

def showC : PolyConstraint → String
  | .leq l r => "L" ++ showM l ++ showQ r
  | .geq l r => "G" ++ showM l ++ showQ r
  | .eq l r => "E" ++ showM l ++ showQ r

def showCs (cs : List PolyConstraint) : String := "<" ++ " ".intercalate (cs.map showC) ++ ">"

def showO : ObjectiveFunction → String
  | .max m => "Max" ++ showM m
  | .min m => "Min" ++ showM m

def showOs (os : List ObjectiveFunction) : String := "<" ++ " ".intercalate (os.map showO) ++ ">"

def showDV (v : DictValue) : String := showM v.varMapSum ++ "|" ++ showQ v.constant

def showD (d : Dict) : String :=
  "{" ++ ";".intercalate (d.toList.map fun (k, v) => s!"{k}=>{showDV v}") ++ "}"

def showMD : Option Dict → String
  | none => "Nothing"
  | some d => showD d

def showFS (fs : FeasibleSystem) : String :=
  "FS" ++ showD fs.dict ++ "S" ++ showVs fs.slackVars ++ "A" ++ showVs fs.artificialVars ++ "O"
    ++ toString fs.objectiveVar

def showMFS : Option FeasibleSystem → String
  | none => "Nothing"
  | some fs => showFS fs

def showOut : OptimisationOutcome → String
  | .optimal m => "Opt" ++ showM m
  | .unbounded => "Unb"

def showOR (r : ObjectiveResult) : String := showO r.objectiveFunction ++ "=" ++ showOut r.outcome

def showORs (rs : List ObjectiveResult) : String := "<" ++ ";".intercalate (rs.map showOR) ++ ">"

def showR (r : SimplexResult) : String := "R<" ++ showMFS r.feasibleSystem ++ ">" ++ showORs r.objectiveResults

def showTr : VarTransform → String
  | .addUpperBound v b => s!"AUB({v},{showQ b})"
  | .shift o s b => s!"Sh({o},{s},{showQ b})"
  | .split o p n => s!"Sp({o},{p},{n})"
  | .fix v x => s!"Fx({v},{showQ x})"

def showTrs (ts : List VarTransform) : String := "<" ++ " ".intercalate (ts.map showTr) ++ ">"

def showMQ : Option Rat → String
  | none => "-"
  | some q => showQ q

def showDom (d : VarDomain) : String := "(" ++ showMQ d.lowerBound ++ "," ++ showMQ d.upperBound ++ ")"

def showDM (dm : VarDomainMap) : String :=
  "{" ++ ";".intercalate (dm.unVarDomainMap.toList.map fun (k, d) => s!"{k}:{showDom d}") ++ "}"

def showB (b : Bool) : String := if b then "T" else "F"

/-! ## Generator -/

abbrev Gen := StateM Nat

def stepS (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616

def evalGen (sec i : Nat) (g : Gen α) : α := (g.run (stepS (stepS (sec * 1000003 + i * 7919 + 1)))).1

def raw : Gen Nat := modifyGet fun s => let s1 := stepS s; (s1 / 8589934592, s1)

def below (n : Nat) : Gen Nat := do
  let r ← raw
  pure (r % n)

def chance (p q : Nat) : Gen Bool := do
  let r ← below q
  pure (r < p)

def pick [Inhabited α] (xs : List α) : Gen α := do
  let i ← below xs.length
  pure xs[i]!

def times (n : Nat) (g : Gen α) : Gen (List α) := (List.range n).mapM fun _ => g

/-- `a - off` as a rational. -/
def qi (a off : Nat) : Rat := ((Int.ofNat a - Int.ofNat off : Int) : Rat)

def qn (a : Nat) : Rat := ((Int.ofNat a : Int) : Rat)

def absQ (q : Rat) : Rat := if q < 0 then -q else q

def genNum (kind : Nat) : Gen Rat :=
  match kind with
  | 0 => do let a ← below 7; pure (qi a 3)
  | 1 => do
    let a ← below 13
    let b ← below 4
    pure (qi a 6 / qn (b + 1))
  | 2 => do let a ← below 3; pure (qi a 1)
  | 3 => do
    let a ← below 2001
    let b ← below 7
    pure (qi a 1000 / qn (b + 1))
  | 5 => do let _ ← below 2; pure 0
  | _ => do let a ← below 5; pure (qn a)

def pools : List (List Var) :=
  [ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  , [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  , [1, 2, 4, 7, 11, 16, 22, 29, 37, 46]
  , [0, 3, 5, 100, 101, 250, 1000, 4096, 4097, 65536]
  , [9, 7, 5, 3, 1, 8, 6, 4, 2, 0] ]

def mkC (rel : Nat) (l : VarLitMapSum) (r : Rat) : PolyConstraint :=
  match rel with
  | 0 => .leq l r
  | 1 => .geq l r
  | _ => .eq l r

def ml (entries : List (Var × Rat)) : VarLitMapSum := Std.TreeMap.ofList entries

def genMap (vars : List Var) (dens kind : Nat) : Gen VarLitMapSum := do
  let entries ← vars.mapM fun v => do
    let keep ← chance dens 8
    let c ← genNum kind
    pure (if keep then [(v, c)] else [])
  pure (ml entries.flatten)

def genDomain (kind : Nat) : Gen (Option VarDomain × Rat) := do
  let shape ← below 10
  let l ← genNum kind
  let w ← below 5
  let t ← below 4
  pure <| match shape with
    | 0 => (none, l)
    | 1 => (some ⟨some 0, none⟩, qn t)
    | 2 => (some ⟨some l, none⟩, l + qn t)
    | 3 => (some ⟨none, some l⟩, l - qn t)
    | 4 => (some ⟨some l, some (l + qn w - 1)⟩, l)
    | 5 => (some ⟨some 0, some (qn w)⟩, 0)
    | 6 => (some ⟨none, none⟩, l)
    | 7 => (some ⟨some 0, none⟩, 0)
    | 8 => (some ⟨some 0, none⟩, qn t)
    | _ => (some ⟨some l, some l⟩, l)

def evalAt (pt : Std.TreeMap Var Rat) (m : VarLitMapSum) : Rat :=
  (m.toList.map fun (v, c) => c * pt.getD v 0).sum

def genConstraint (vars : List Var) (pt : Std.TreeMap Var Rat) (dens kind bias : Nat) :
    Gen PolyConstraint := do
  let lhs ← genMap vars dens kind
  let rel ← below 3
  let feas ← chance bias 8
  let r ← genNum kind
  let slack ← below 3
  let at_ := evalAt pt lhs
  let rhs :=
    if feas then
      match rel with
      | 0 => at_ + qn slack
      | 1 => at_ - qn slack
      | _ => at_
    else r
  pure (mkC rel lhs rhs)

def insertAt (i : Nat) (x : α) (xs : List α) : List α := xs.take i ++ [x] ++ xs.drop i

def noiseOp (pool : List Var) (kind : Nat) (cs : List PolyConstraint) : Gen (List PolyConstraint) := do
  let op ← below 6
  let i ← below (max 1 cs.length)
  let j ← below (max 1 cs.length)
  let rel ← below 3
  let pos ← below (cs.length + 1)
  let r ← genNum kind
  let zs ← genMap pool 2 5
  let sc ← pick [(2 : Rat), -1, 1 / 2, -3]
  let new : PolyConstraint :=
    match cs[i]?, cs[j]? with
    | some ci, some cj =>
      match op with
      | 0 => mkC rel ci.lhs ci.rhs
      | 1 => mkC rel (ci.lhs.map fun _ c => c * sc) (ci.rhs * sc)
      | 2 => mkC rel zs r
      | 3 => mkC 2 (combineVarLitMapSums ci.lhs cj.lhs) (ci.rhs + cj.rhs)
      | 4 => mkC rel ci.lhs r
      | _ => mkC rel zs (if rel == 0 then absQ r else if rel == 1 then -(absQ r) else 0)
    | _, _ => mkC rel zs r
  pure (insertAt pos new cs)

def genCase (maxVars maxCons maxObjs kind domMode bias noise : Nat) :
    Gen (VarDomainMap × List ObjectiveFunction × List PolyConstraint) := do
  let pool ← pick pools
  let nv ← below maxVars
  let vars := pool.take (nv + 1)
  let extra := (pool.drop (nv + 1)).take 2
  let doms ← vars.mapM fun v => do
    let (d, p) ← genDomain kind
    pure (v, d, p)
  let domEntries : List (Var × VarDomain) :=
    match domMode with
    | 0 => vars.map fun v => (v, nonNegative)
    | 2 => []
    | _ => doms.filterMap fun (v, d, _) => d.map fun d => (v, d)
  let pt : Std.TreeMap Var Rat :=
    match domMode with
    | 0 => Std.TreeMap.ofList (doms.map fun (v, _, p) => (v, absQ p))
    | _ => Std.TreeMap.ofList (doms.map fun (v, _, p) => (v, p))
  let extraDom ← chance 1 6
  let dens0 ← below 6
  let dens := dens0 + 3
  let nc ← below (maxCons + 1)
  let cs0 ← times nc (genConstraint vars pt dens kind bias)
  let nn ← if noise > 0 then below (noise + 1) else pure 0
  let cs ← (List.range nn).foldlM (fun acc _ => noiseOp (vars ++ extra) kind acc) cs0
  let no ← below (maxObjs + 1)
  let objs ← times no do
    let mx ← chance 1 2
    let wide ← chance 1 4
    let o ← genMap (if wide then vars ++ extra else vars) dens kind
    pure (if mx then ObjectiveFunction.max o else ObjectiveFunction.min o)
  let domEntries' := if extraDom then domEntries ++ [(extra.head!, boundedRange 1 2)] else domEntries
  pure (⟨Std.TreeMap.ofList domEntries'⟩, objs, cs)

/-! ## Running -/

/-- Gives "k=<least fuel that is enough> <result>", which is what the Haskell
side prints from its pivot numbers. The least fuel is found by trying 0, 1, 2,
… in turn, so every smaller fuel is seen to give `outOfFuel`; the result at
that fuel is also compared with the result at `cap`. -/
def withFuel (cap : Nat) (run : Nat → Except SolverError String) : String :=
  match run cap with
  | .error .outOfFuel => "NONTERM"
  | .error (.impossible m) => "EXC:" ++ m
  | .ok sCap =>
    let found := (List.range (cap + 1)).findSome? fun f =>
      match run f with
      | .error .outOfFuel => none
      | .error (.impossible m) => some s!"k={f} EXC-BELOW-CAP:{m}"
      | .ok s => some (s!"k={f} " ++ s ++ (if s == sCap then "" else " MONO-FAIL"))
    found.getD "NO-FUEL-FOUND"

def tpsLine (tag : String) (dm : VarDomainMap) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) : String :=
  tag ++ " " ++ showDM dm ++ " " ++ showOs objs ++ " " ++ showCs cs ++ " -> "
    ++ withFuel 2000 (fun f => (twoPhaseSimplex f dm objs cs).map showR)

/-! ## T: random systems -/

def tProfile (sec : Nat) : Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  match sec with
  | 1 => (4, 5, 3, 0, 1, 6, 2)
  | 2 => (4, 6, 2, 2, 0, 7, 3)
  | 3 => (5, 6, 2, 1, 1, 5, 2)
  | 4 => (8, 10, 2, 0, 0, 7, 2)
  | 5 => (7, 8, 2, 1, 1, 6, 3)
  | 6 => (4, 5, 2, 0, 2, 6, 2)
  | 7 => (5, 6, 2, 3, 1, 6, 2)
  | 8 => (4, 4, 2, 0, 1, 0, 3)
  | _ => (5, 6, 2, 4, 0, 4, 2)

def tSection (sec n : Nat) : IO Unit := do
  let (a, b, c, d, e, f, g) := tProfile sec
  for i in [0:n] do
    let (dm, objs, cs) := evalGen sec i (genCase a b c d e f g)
    IO.println (tpsLine s!"T{sec}.{i}" dm objs cs)

/-! ## X: exhaustive small systems -/

abbrev Case := VarDomainMap × List ObjectiveFunction × List PolyConstraint

def dmOf (entries : List (Var × VarDomain)) : VarDomainMap := ⟨Std.TreeMap.ofList entries⟩

def x1Cons : List PolyConstraint :=
  [ml [], ml [(0, -1)], ml [(0, 0)], ml [(0, 1)]].flatMap fun l =>
    [0, 1, 2].flatMap fun rel => [(-1 : Rat), 0, 1].map fun r => mkC rel l r

def x1All : List Case :=
  let doms : List (List (Var × VarDomain)) :=
    [ [], [(0, nonNegative)], [(0, lowerBoundOnly 1)], [(0, lowerBoundOnly (-1))]
    , [(0, upperBoundOnly 1)], [(0, boundedRange 0 1)], [(0, boundedRange 1 1)]
    , [(0, boundedRange 1 0)], [(0, unbounded)] ]
  let objs : List (List ObjectiveFunction) :=
    [ [], [.max (ml [(0, 1)]), .min (ml [(0, 1)])], [.max (ml [(0, 0)]), .max (ml [])]
    , [.min (ml [(0, -1), (5, 1)])] ]
  let systems : List (List PolyConstraint) :=
    [[]] ++ x1Cons.map (fun c => [c]) ++ x1Cons.flatMap fun c1 => x1Cons.map fun c2 => [c1, c2]
  doms.flatMap fun d => objs.flatMap fun o => systems.map fun s => (dmOf d, o, s)

def x2Cons : List PolyConstraint :=
  ([[], [((1 : Var), (-1 : Rat))], [(1, 1)]] : List (List (Var × Rat))).flatMap fun a =>
    ([[], [((3 : Var), (-1 : Rat))], [(3, 1)]] : List (List (Var × Rat))).flatMap fun b =>
      [0, 1, 2].flatMap fun rel => [(0 : Rat), 1].map fun r => mkC rel (ml (a ++ b)) r

def x2All : List Case :=
  let doms : List (List (Var × VarDomain)) :=
    [ [(1, nonNegative), (3, nonNegative)], [(3, lowerBoundOnly 1)]
    , [(1, boundedRange 0 2), (3, upperBoundOnly 1)] ]
  let objs : List (List ObjectiveFunction) :=
    [[.max (ml [(1, 1), (3, 1)])], [.min (ml [(1, 1), (3, -1)])]]
  doms.flatMap fun d => objs.flatMap fun o =>
    x2Cons.flatMap fun c1 => x2Cons.map fun c2 => (dmOf d, o, [c1, c2])

def x3Cons : List PolyConstraint :=
  [ml [(1, 1), (2, 1)], ml [(1, 1), (2, -1)], ml [(1, 1)], ml [(2, 1)]].flatMap fun l =>
    [0, 1, 2].map fun rel => mkC rel l 1

def x3All : List Case :=
  x3Cons.flatMap fun c1 => x3Cons.flatMap fun c2 => x3Cons.map fun c3 =>
    ( dmOf [(1, nonNegative), (2, nonNegative)]
    , [.max (ml [(1, 1), (2, 1)]), .min (ml [(1, 1)]), .max (ml [(1, -1), (2, 1)])]
    , [c1, c2, c3] )

def xSection (name : String) (cases : List Case) : IO Unit := do
  let mut i := 0
  for (dm, objs, cs) in cases do
    IO.println (tpsLine s!"{name}.{i}" dm objs cs)
    i := i + 1

/-! ## H: hand-made families -/

partial def perms [Inhabited α] (xs : List α) : List (List α) :=
  if xs.isEmpty then [[]]
  else (List.range xs.length).flatMap fun i =>
    (perms (xs.take i ++ xs.drop (i + 1))).map fun p => xs[i]! :: p

def relabel (ids : List Var) (m : VarLitMapSum) : VarLitMapSum :=
  ml (m.toList.map fun (k, v) => (ids[k - 1]!, v))

def cyclers : List (Bool × VarLitMapSum × List (VarLitMapSum × Rat)) :=
  [ (true, ml [(1, 10), (2, -57), (3, -9), (4, -24)],
      [ (ml [(1, 1 / 2), (2, -11 / 2), (3, -5 / 2), (4, 9)], 0)
      , (ml [(1, 1 / 2), (2, -3 / 2), (3, -1 / 2), (4, 1)], 0), (ml [(1, 1)], 1) ])
  , (false, ml [(1, -3 / 4), (2, 150), (3, -1 / 50), (4, 6)],
      [ (ml [(1, 1 / 4), (2, -60), (3, -1 / 25), (4, 9)], 0)
      , (ml [(1, 1 / 2), (2, -90), (3, -1 / 50), (4, 3)], 0), (ml [(3, 1)], 1) ])
  , (false, ml [(1, -2), (2, -3), (3, 1), (4, 12)],
      [ (ml [(1, -2), (2, -9), (3, 1), (4, 9)], 0)
      , (ml [(1, 1 / 3), (2, 1), (3, -1 / 3), (4, -2)], 0)
      , (ml [(1, 2), (2, 3), (3, -1), (4, -12)], 2) ]) ]

instance : Inhabited PolyConstraint := ⟨.eq ∅ 0⟩

def cycAll : List Case :=
  cyclers.flatMap fun (isMaxObj, obj, rows) =>
    ([[1, 2, 3, 4], [0, 5, 6, 90]] : List (List Var)).flatMap fun base =>
      (perms base).flatMap fun ids =>
        (perms [0, 1, 2]).flatMap fun rho =>
          [0, 1].map fun (variant : Nat) =>
            let obj' := relabel ids obj
            let rows' : List PolyConstraint := rows.map fun (l, r) =>
              if variant == 0 then .leq (relabel ids l) r
              else .geq ((relabel ids l).map fun _ c => -c) (-r)
            ( dmOf (ids.map fun v => (v, nonNegative))
            , [ if isMaxObj then .max obj' else .min obj'
              , if isMaxObj then .min obj' else .max obj' ]
            , rho.map fun r => rows'[r]! )

def kleeMinty (n : Nat) (rev : Bool) : Case :=
  let idOf (j : Nat) : Var := if rev then n + 1 - j else j
  ( dmOf ((List.range n).map fun v => (v + 1, nonNegative))
  , [.max (ml ((List.range n).map fun j0 => (idOf (j0 + 1), qn (2 ^ (n - (j0 + 1))))))]
  , (List.range n).map fun i0 =>
      let i := i0 + 1
      .leq (ml (((List.range (i - 1)).map fun j0 => (idOf (j0 + 1), qn (2 ^ (i - (j0 + 1) + 1))))
        ++ [(idOf i, 1)])) (qn (5 ^ i)) )

def kmAll : List Case :=
  (List.range 8).flatMap fun n0 => [false, true].map fun rev => kleeMinty (n0 + 1) rev

def assignCase : Gen Case := do
  let nn ← below 3
  let base ← below 2
  let ub ← below 3
  let n := nn + 2
  let costs ← times (n * n) (below 10)
  let var (i j : Nat) : Var := i * n + j + base
  let idx := List.range n
  let rowsC := idx.map fun i => mkC 2 (ml (idx.map fun j => (var i j, 1))) 1
  let colsC := idx.map fun j => mkC 2 (ml (idx.map fun i => (var i j, 1))) 1
  let costMap := ml (idx.flatMap fun i => idx.map fun j => (var i j, qn costs[i * n + j]!))
  let dom := if ub == 0 then boundedRange 0 1 else nonNegative
  pure
    ( dmOf (idx.flatMap fun i => idx.map fun j => (var i j, dom))
    , [.min costMap, .max costMap]
    , rowsC ++ colsC )

def haSection (n : Nat) : IO Unit := do
  for i in [0:n] do
    let (dm, objs, cs) := evalGen 50 i assignCase
    IO.println (tpsLine s!"HA.{i}" dm objs cs)

/-! ## F: the transform functions -/

def smallVar : Gen Var := below 7

def genTransform (kind : Nat) : Gen VarTransform := do
  let t ← below 4
  let a ← smallVar
  let b ← smallVar
  let c ← smallVar
  let q ← genNum kind
  pure <| match t with
    | 0 => .addUpperBound a q
    | 1 => .shift a b q
    | 2 => .split a b c
    | _ => .fix a q

def showOCs (p : ObjectiveFunction × List PolyConstraint) : String := showO p.1 ++ showCs p.2

def funcCase (kind : Nat) : Gen String := do
  let vars : List Var := List.range 7
  let mA ← genMap vars 4 kind
  let vals ← genMap vars 5 kind
  let a ← smallVar
  let b ← smallVar
  let c ← smallVar
  let q1 ← genNum kind
  let rel ← below 3
  let cl ← genMap vars 4 kind
  let cr ← genNum kind
  let c1 := mkC rel cl cr
  let nc ← below 5
  let cs ← times nc do
    let r ← below 3
    let l ← genMap vars 3 kind
    let x ← genNum kind
    pure (mkC r l x)
  let mx ← chance 1 2
  let ol ← genMap vars 4 kind
  let o2l ← genMap vars 3 kind
  let o1 : ObjectiveFunction := if mx then .max ol else .min ol
  let o2 : ObjectiveFunction := if mx then .min o2l else .max o2l
  let nt ← below 5
  let ts ← times nt (genTransform kind)
  let vsl ← vars.mapM fun v => do
    let keep ← chance 1 2
    pure (if keep then [v] else [])
  let doms ← vars.mapM fun v => do
    let (d, _) ← genDomain kind
    pure (v, d)
  let (dMaybe, _) ← genDomain kind
  let vs : Std.TreeSet Var := Std.TreeSet.ofList vsl.flatten
  let dm : Std.TreeMap Var VarDomain :=
    Std.TreeMap.ofList (doms.filterMap fun (v, d) => d.map fun d => (v, d))
  let dom := dMaybe.getD unbounded
  let shifted := shiftVarInMap a b q1 mA
  let got := getTransform a b dom
  let gen := generateTransform dm a (ts, b)
  let pre := preprocess vs [o1, o2] ⟨dm⟩ cs
  pure <| " ; ".intercalate
    [ showM mA, showM vals, toString a, toString b, toString c, showQ q1, showC c1, showCs cs
    , showO o1, showO o2, showTrs ts, showSet vs, showDM ⟨dm⟩, showDom dom
    , "#"
    , showM shifted.1 ++ showQ shifted.2
    , showM (splitVarInMap a b c mA)
    , showO (applyShiftToObjective a b q1 o1)
    , showC (applyShiftToConstraint a b q1 c1)
    , showO (applySplitToObjective a b c o1)
    , showC (applySplitToConstraint a b c c1)
    , showC (applyFixToConstraint a q1 c1)
    , showOs (ts.map fun t => applyTransformToObjective t o1)
    , "/".intercalate (ts.map fun t => showCs (applyTransformToConstraints t cs))
    , showOCs (applyTransforms ts o1 cs)
    , "/".intercalate (ts.map fun t => showOCs (applyTransform t (o1, cs)))
    , "/".intercalate (ts.map fun t => showM (unapplyTransformToVarMap t vals))
    , showM (unapplyTransformsToVarMap ts vals)
    , showTrs got.1 ++ toString got.2
    , showTrs gen.1 ++ toString gen.2
    , showOs pre.1 ++ showCs pre.2.1 ++ showTrs pre.2.2
    , showOut (postprocess vs ts (.optimal vals))
    , showOut (postprocess vs ts .unbounded)
    , showQ (computeObjective o1 vals)
    , showSet (collectAllVars [o1, o2] cs)
    , showB (isConstantConstraint c1) ++ showB (isContradiction c1)
    , showCs (contradictingConstantConstraints (c1 :: cs))
    , showC (withLhs mA c1)
    , showC (withRhs q1 c1) ]

def fSection (n : Nat) : IO Unit := do
  for i in [0:n] do
    IO.println (s!"F.{i} " ++ evalGen 60 i (funcCase (i % 3)))

/-! ## P: pivot -/

def genDict (basics cols : List Var) (dens kind : Nat) (nonNegConst : Bool) : Gen Dict := do
  let rows ← basics.mapM fun bv => do
    let m ← genMap cols dens kind
    let k ← genNum kind
    pure (bv, ({ varMapSum := m, constant := if nonNegConst then absQ k else k } : DictValue))
  pure (Std.TreeMap.ofList rows)

def pivotCase (kind : Nat) : Gen (Dict × Var × Var × Bool) := do
  let roles ← (List.range 8).mapM fun v => do
    let r ← below 3
    pure (v, r)
  let malformed ← chance 1 4
  let basics := roles.filterMap fun (v, r) => if r == 0 || (malformed && r == 2) then some v else none
  let cols := roles.filterMap fun (v, r) => if r == 1 || (malformed && r == 2) then some v else none
  let d ← genDict basics cols 5 kind false
  let valid ← chance 4 5
  let li ← below 8
  let ei ← below 8
  let rowsWith : List (Var × List Var) := d.toList.filterMap fun (bv, row) =>
    let es := row.varMapSum.toList.filterMap fun (e, c) => if c != 0 then some e else none
    if es.isEmpty then none else some (bv, es)
  let (l, e) : Var × Var :=
    if valid && !rowsWith.isEmpty then
      let (bv, es) := rowsWith[li % rowsWith.length]!
      (bv, es[ei % es.length]!)
    else (li, ei)
  let divZero :=
    match d[l]? with
    | some row => row.varMapSum[e]? == some 0
    | none => false
  pure (d, l, e, divZero)

def showExcept (r : Except SolverError String) : String :=
  match r with
  | .ok s => s
  | .error .outOfFuel => "FUEL"
  | .error (.impossible m) => "EXC:" ++ m

def pSection (n : Nat) : IO Unit := do
  for i in [0:n] do
    let (d, l, e, divZero) := evalGen 70 i (pivotCase (i % 4))
    let res := if divZero then "SKIPDIV0" else showExcept ((pivot l e d).map showD)
    IO.println (s!"P.{i} " ++ showD d ++ s!" {l} {e} -> " ++ res)

/-! ## S: simplexPivot -/

def spCase (kind : Nat) (malformed : Bool) : Gen (Var × Dict) := do
  let roles ← (List.range 9).mapM fun v => do
    let r ← below 3
    pure (v, r)
  let basics := roles.filterMap fun (v, r) => if r == 0 || (malformed && r == 2) then some v else none
  let cols := roles.filterMap fun (v, r) => if r ≥ 1 then some v else none
  let d0 ← genDict basics cols 5 kind (!malformed)
  let objRow ← genMap cols 6 kind
  let objConst ← genNum kind
  let ovChoice ← below 12
  let ins ← chance 5 6
  let ov : Var := if malformed then ovChoice else 20
  pure (ov, if !malformed || ins then d0.insert ov { varMapSum := objRow, constant := objConst } else d0)

def sSection (sec : Nat) (malformed : Bool) (n : Nat) : IO Unit := do
  for i in [0:n] do
    let (ov, d) := evalGen sec i (spCase (i % 4) malformed)
    let res := withFuel 300 (fun f => (simplexPivot f ov d).map showMD)
    IO.println (s!"S{sec}.{i} {ov} " ++ showD d ++ " -> " ++ res)

/-! ## PH: phase one, called directly -/

def phCase (kind : Nat) : Gen (Std.TreeSet Var × List PolyConstraint) := do
  let (_, _, cs) ← genCase 4 5 0 kind 0 6 3
  let nr ← below 4
  let rv ← times nr (pick [0, 1, 2, 9, 10, 11, 12, 50, 51, 1000, 70000])
  pure (Std.TreeSet.ofList rv, cs)

def phSection (n : Nat) : IO Unit := do
  for i in [0:n] do
    let (rv, cs) := evalGen 90 i (phCase ([0, 2, 1][i % 3]!))
    let r1 := withFuel 2000 (fun f => (runPhaseOne f rv cs).map showMFS)
    let r2 := withFuel 2000 (fun f => (findFeasibleSolutionReserving f rv cs).map showMFS)
    let r3 := withFuel 2000 (fun f => (findFeasibleSolution f cs).map showMFS)
    IO.println (s!"PH.{i} " ++ showSet rv ++ " " ++ showCs cs ++ " -> " ++ r1 ++ " ; " ++ r2 ++ " ; " ++ r3)

/-! ## O: phase two, called directly -/

def o2Case (kind : Nat) :
    Gen (FeasibleSystem × ObjectiveFunction × ObjectiveFunction × List VarTransform × Std.TreeSet Var) := do
  let (_, d) ← spCase kind false
  let keepObj ← chance 1 2
  let ns ← below 3
  let slack ← times ns (below 9)
  let na ← below 3
  let art ← times na (below 9)
  let ovc ← below 6
  let mx ← chance 1 2
  let ol ← genMap (List.range 9 ++ [20]) 4 kind
  let o2l ← genMap (List.range 9) 3 kind
  let nt ← below 3
  let ts ← times nt (genTransform kind)
  let vsl ← (List.range 9 ++ [20]).mapM fun v => do
    let keep ← chance 2 3
    pure (if keep then [v] else [])
  let dict := if keepObj then d else d.erase 20
  let ov : Var := if ovc == 0 then 5 else 20
  pure
    ( { dict := dict, slackVars := slack, artificialVars := art, objectiveVar := ov }
    , if mx then .max ol else .min ol
    , if mx then .min o2l else .max o2l
    , ts
    , Std.TreeSet.ofList vsl.flatten )

def o2Section (n : Nat) : IO Unit := do
  for i in [0:n] do
    let (fs, o1, o2, ts, vs) := evalGen 100 i (o2Case (i % 4))
    let r1 := withFuel 300 (fun f => (optimizeFeasibleSystem f o1 fs).map showOut)
    let r2 := withFuel 300 (fun f => (optimizeAllObjectives f vs ts fs [(o1, o2), (o2, o1)]).map showORs)
    IO.println (s!"O2.{i} " ++ showFS fs ++ " " ++ showO o1 ++ " " ++ showO o2 ++ " " ++ showTrs ts
      ++ " " ++ showSet vs ++ " -> " ++ r1 ++ " ; " ++ r2)

def o3Case (kind : Nat) : Gen (List PolyConstraint × ObjectiveFunction) := do
  let (_, _, cs) ← genCase 4 5 0 kind 0 7 2
  let mx ← chance 1 2
  let ol ← genMap (List.range 15) 3 kind
  pure (cs, if mx then .max ol else .min ol)

def o3Run (fuel : Nat) (obj : ObjectiveFunction) (cs : List PolyConstraint) : Except SolverError String := do
  let mfs ← findFeasibleSolution fuel cs
  match mfs with
  | none => pure "Nothing"
  | some fs => (optimizeFeasibleSystem fuel obj fs).map showOut

def o3Section (n : Nat) : IO Unit := do
  for i in [0:n] do
    let (cs, obj) := evalGen 110 i (o3Case ([0, 2, 1][i % 3]!))
    let res := withFuel 300 (fun f => o3Run f obj cs)
    IO.println (s!"O3.{i} " ++ showO obj ++ " " ++ showCs cs ++ " -> " ++ res)

/-! ## Driver -/

def main (args : List String) : IO Unit := do
  let n := (args[1]? >>= String.toNat?).getD 0
  let lim (xs : List Case) : List Case := if n == 0 then xs else xs.take n
  match args[0]? with
  | some "T1" => tSection 1 n
  | some "T2" => tSection 2 n
  | some "T3" => tSection 3 n
  | some "T4" => tSection 4 n
  | some "T5" => tSection 5 n
  | some "T6" => tSection 6 n
  | some "T7" => tSection 7 n
  | some "T8" => tSection 8 n
  | some "T9" => tSection 9 n
  | some "X1" => xSection "X1" (lim x1All)
  | some "X2" => xSection "X2" (lim x2All)
  | some "X3" => xSection "X3" (lim x3All)
  | some "HC" => xSection "HC" (lim cycAll)
  | some "HK" => xSection "HK" (lim kmAll)
  | some "HA" => haSection n
  | some "F" => fSection n
  | some "P" => pSection n
  | some "S80" => sSection 80 false n
  | some "S81" => sSection 81 true n
  | some "PH" => phSection n
  | some "O2" => o2Section n
  | some "O3" => o3Section n
  | _ => IO.eprintln "unknown section"
