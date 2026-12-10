import Linear.Simplex.Solver.TwoPhase

/-!
# Plan review, point 3: a wider random check with two oracles of the reviewer's own

Run from the worktree root:

    nix develop -c lake env lean docs/process/proof-transforms/review-scratch/Fuzz2.lean

Wider than the planner's `Fuzz.lean`: 1 to 5 variables, ids with random gaps
(id 0 included), half-integer bounds, 0 to 4 constraints, 1 to 3 objectives,
and domain entries for the ids just above the largest mentioned id (the ids
`preprocess` hands out as fresh).

Three checks per problem.

* `point`: every optimal answer is feasible for the caller's problem and has
  only mentioned keys.
* `translate`: the same problem after the change of variables `x = x' + k`
  (per variable: `k` is the lower bound when there is one, otherwise random)
  gets the same answer, with each optimal value moved by `Σ coeff * k`. In the
  translated problem every lower bound is 0, so it is solved with no `shift`
  and no `fix` of a nonzero value: the two runs go through different
  transforms.
* `byHand`: the problem with every variable written `p - n`, `p, n ≥ 0`, and
  every bound an explicit row gets the same answer. No transform is generated
  for it.

A test, not a proof.
-/

open Linear.Simplex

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

/-! ## The generator -/

def nextSeed (s : Nat) : Nat :=
  (s * 2862933555777941757 + 3037000493) % 18446744073709551616

def pick (s : Nat) (lo hi : Int) : Int × Nat :=
  let s' := nextSeed s
  (lo + ((s' / 4294967296) % (hi - lo + 1).toNat : Nat), s')

structure Problem where
  dm : VarDomainMap
  objs : List ObjectiveFunction
  cs : List PolyConstraint
  deriving Repr

def half (n : Int) : Rat := (n : Rat) / 2

def genDomain (s : Nat) : Option VarDomain × Nat :=
  let (kind, s1) := pick s 0 6
  let (l, s2) := pick s1 (-6) 6
  let (w, s3) := pick s2 (-2) 6
  match kind with
  | 0 => (none, s3)
  | 1 => (some ⟨some (half l), none⟩, s3)
  | 2 => (some ⟨none, some (half l)⟩, s3)
  | 3 => (some ⟨some 0, none⟩, s3)
  | 4 => (some ⟨some 0, some (half w)⟩, s3)             -- may be empty or `[0, 0]`
  | _ => (some ⟨some (half l), some (half (l + w))⟩, s3) -- may be empty or coincident

def genExpr (s : Nat) (vars : List Var) : VarLitMapSum × Nat :=
  vars.foldl (fun (acc : VarLitMapSum × Nat) v =>
    let (use, s1) := pick acc.2 0 2
    let (c, s2) := pick s1 (-3) 3
    if use == 0 then (acc.1, s2) else (acc.1.insert v (c : Rat), s2)) (∅, s)

def genProblem (seed : Nat) : Problem :=
  let (nv, s0) := pick (nextSeed (seed * 7919 + 13)) 1 5
  -- ids: start at 0 or more, gaps of 1 to 3
  let (start, s1) := pick s0 0 2
  let (vars, s2) := (List.range nv.toNat).foldl (fun (acc : List Var × Nat) _ =>
    let (gap, s') := pick acc.2 1 3
    let next := match acc.1 with
      | [] => start.toNat
      | v :: _ => v + gap.toNat
    (next :: acc.1, s')) ([], s1)
  let top := vars.head!
  -- domains of the variables, and of the four ids above the largest one
  let (domEntries, s3) := (vars ++ [top + 1, top + 2, top + 3, top + 4]).foldl
    (fun (acc : List (Var × VarDomain) × Nat) v =>
      let (d, s') := genDomain acc.2
      match d with
      | none => (acc.1, s')
      | some d => ((v, d) :: acc.1, s')) ([], s2)
  let (nc, s4) := pick s3 0 4
  let (cs, s5) := (List.range nc.toNat).foldl (fun (acc : List PolyConstraint × Nat) _ =>
    let (e, s') := genExpr acc.2 vars
    let (r, s'') := pick s' (-12) 12
    let (k, s''') := pick s'' 0 3
    let c : PolyConstraint :=
      match k with
      | 0 => .leq e (half r)
      | 1 => .geq e (half r)
      | 2 => .leq e (half r)
      | _ => .eq e (half r)
    (c :: acc.1, s''')) ([], s4)
  let (no, s6) := pick s5 1 3
  let (objs, _) := (List.range no.toNat).foldl (fun (acc : List ObjectiveFunction × Nat) _ =>
    let (e, s') := genExpr acc.2 vars
    let (k, s'') := pick s' 0 1
    ((if k == 0 then ObjectiveFunction.max e else .min e) :: acc.1, s'')) ([], s6)
  { dm := ⟨Std.TreeMap.ofList domEntries⟩, objs := objs, cs := cs }

/-! ## Answers -/

inductive Answer where
  | infeasible
  | results (rs : List (Option Rat))
  | error (e : String)
  deriving BEq, Repr

/-- The answer, with `adjust` added to each optimal value (one number per objective). -/
def answerOf (p : Problem) (adjust : List Rat) : Answer :=
  match twoPhaseSimplex 400 p.dm p.objs p.cs with
  | .error e => .error (toString (repr e))
  | .ok r =>
    match r.feasibleSystem with
    | none => .infeasible
    | some _ =>
      .results ((r.objectiveResults.zip adjust).map (fun (o, a) =>
        match o.outcome with
        | .unbounded => none
        | .optimal m => some (evalL o.objectiveFunction.objective m + a)))

def zeros (p : Problem) : List Rat := p.objs.map (fun _ => 0)

def pointOk (p : Problem) : Bool :=
  match twoPhaseSimplex 400 p.dm p.objs p.cs with
  | .error _ => false
  | .ok r =>
    r.objectiveResults.all (fun o =>
      match o.outcome with
      | .unbounded => true
      | .optimal m => checkPoint p.dm p.objs p.cs m)

/-! ## Oracle 1: translation `x = x' + k` -/

/-- The offset of each mentioned variable: its lower bound if it has one,
otherwise a number drawn from the seed. -/
def offsets (seed : Nat) (p : Problem) : Std.TreeMap Var Rat :=
  ((collectAllVars p.objs p.cs).toList.foldl (fun (acc : Std.TreeMap Var Rat × Nat) v =>
    let d := p.dm.unVarDomainMap.getD v unbounded
    let (r, s') := pick acc.2 (-5) 5
    match d.lowerBound with
    | some l => (acc.1.insert v l, s')
    | none => (acc.1.insert v (half r), s')) (∅, nextSeed (seed + 99991))).1

def dot (e : VarLitMapSum) (k : Std.TreeMap Var Rat) : Rat :=
  e.foldl (fun acc v c => acc + c * k.getD v 0) 0

def translateConstraint (k : Std.TreeMap Var Rat) : PolyConstraint → PolyConstraint
  | .leq l r => .leq l (r - dot l k)
  | .geq l r => .geq l (r - dot l k)
  | .eq l r => .eq l (r - dot l k)

def translate (k : Std.TreeMap Var Rat) (p : Problem) : Problem :=
  { dm := ⟨p.dm.unVarDomainMap.foldl (fun acc v d =>
      acc.insert v ⟨d.lowerBound.map (· - k.getD v 0), d.upperBound.map (· - k.getD v 0)⟩) ∅⟩
    objs := p.objs
    cs := p.cs.map (translateConstraint k) }

def translateOk (seed : Nat) (p : Problem) : Bool :=
  let k := offsets seed p
  let q := translate k p
  answerOf p (zeros p) == answerOf q (p.objs.map (fun o => dot o.objective k))

/-! ## Oracle 2: every variable split by hand, every bound a row -/

def splitExpr (e : VarLitMapSum) : VarLitMapSum :=
  e.foldl (fun acc v c => (acc.insert (2 * v + 1000) c).insert (2 * v + 1001) (-c)) ∅

def splitConstraint : PolyConstraint → PolyConstraint
  | .leq l r => .leq (splitExpr l) r
  | .geq l r => .geq (splitExpr l) r
  | .eq l r => .eq (splitExpr l) r

def splitObjective : ObjectiveFunction → ObjectiveFunction
  | .max o => .max (splitExpr o)
  | .min o => .min (splitExpr o)

def byHand (p : Problem) : Problem :=
  let vars := (collectAllVars p.objs p.cs).toList
  let single (v : Var) : VarLitMapSum := splitExpr ((∅ : VarLitMapSum).insert v 1)
  let boundRows : List PolyConstraint := vars.flatMap (fun v =>
    let d := p.dm.unVarDomainMap.getD v unbounded
    (match d.lowerBound with | none => [] | some l => [PolyConstraint.geq (single v) l]) ++
    (match d.upperBound with | none => [] | some u => [PolyConstraint.leq (single v) u]))
  { dm := ⟨Std.TreeMap.ofList (vars.flatMap (fun v =>
      [(2 * v + 1000, nonNegative), (2 * v + 1001, nonNegative)]))⟩
    objs := p.objs.map splitObjective
    cs := p.cs.map splitConstraint ++ boundRows }

def byHandOk (p : Problem) : Bool :=
  let q := byHand p
  (preprocess (collectAllVars q.objs q.cs) q.objs q.dm q.cs).2.2.isEmpty &&
  answerOf p (zeros p) == answerOf q (zeros p)

/-! ## The run -/

structure Tally where
  total : Nat := 0
  errors : Nat := 0
  infeasible : Nat := 0
  optimal : Nat := 0
  unbounded : Nat := 0
  shifts : Nat := 0
  splits : Nat := 0
  fixes : Nat := 0
  upperBounds : Nat := 0
  entryOnFreshId : Nat := 0
  pointFailures : List Nat := []
  translateFailures : List Nat := []
  byHandFailures : List Nat := []
  deriving Repr

def run (first count : Nat) : Tally :=
  (List.range count).foldl (fun (t : Tally) i =>
    let seed := first + i
    let p := genProblem seed
    let ans := answerOf p (zeros p)
    let vars := collectAllVars p.objs p.cs
    let ts := (preprocess vars p.objs p.dm p.cs).2.2
    let count (f : VarTransform → Bool) := (ts.filter f).length
    let top := vars.max?.getD 0
    let nFresh := count (fun | .shift .. => true | _ => false)
      + 2 * count (fun | .split .. => true | _ => false)
    { total := t.total + 1
      errors := t.errors + (match ans with | .error _ => 1 | _ => 0)
      infeasible := t.infeasible + (if ans == .infeasible then 1 else 0)
      optimal := t.optimal +
        (match ans with | .results rs => (rs.filter Option.isSome).length | _ => 0)
      unbounded := t.unbounded +
        (match ans with | .results rs => (rs.filter Option.isNone).length | _ => 0)
      shifts := t.shifts + count (fun | .shift .. => true | _ => false)
      splits := t.splits + count (fun | .split .. => true | _ => false)
      fixes := t.fixes + count (fun | .fix .. => true | _ => false)
      upperBounds := t.upperBounds + count (fun | .addUpperBound .. => true | _ => false)
      -- problems in which some id handed out as fresh has a domain entry
      entryOnFreshId := t.entryOnFreshId +
        (if (List.range nFresh).any (fun j => p.dm.unVarDomainMap.contains (top + 1 + j))
          then 1 else 0)
      pointFailures := if pointOk p then t.pointFailures else seed :: t.pointFailures
      translateFailures :=
        if translateOk seed p then t.translateFailures else seed :: t.translateFailures
      byHandFailures := if byHandOk p then t.byHandFailures else seed :: t.byHandFailures }) {}

#eval run 1 20000

/-! ## Controls: each oracle can fail -/

/-- `translate` that forgets to move the right-hand sides. -/
def translateWrong (k : Std.TreeMap Var Rat) (p : Problem) : Problem :=
  { translate k p with cs := p.cs }

def controlTranslate : Nat :=
  ((List.range 2000).filter (fun i =>
    let p := genProblem (1 + i)
    let k := offsets (1 + i) p
    answerOf p (zeros p)
      != answerOf (translateWrong k p) (p.objs.map (fun o => dot o.objective k)))).length

/-- `byHand` without the bound rows. -/
def controlByHand : Nat :=
  ((List.range 2000).filter (fun i =>
    let p := genProblem (1 + i)
    let q := byHand p
    answerOf p (zeros p) != answerOf { q with cs := p.cs.map splitConstraint } (zeros p))).length

/-- `point` against a solver that is given no domains. -/
def controlPoint : Nat :=
  ((List.range 2000).filter (fun i =>
    let p := genProblem (1 + i)
    match twoPhaseSimplex 400 ⟨∅⟩ p.objs p.cs with
    | .error _ => false
    | .ok r => !r.objectiveResults.all (fun o =>
        match o.outcome with
        | .unbounded => true
        | .optimal m => checkPoint p.dm p.objs p.cs m))).length

#eval (controlTranslate, controlByHand, controlPoint)
