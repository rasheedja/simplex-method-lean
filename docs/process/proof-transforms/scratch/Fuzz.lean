import Linear.Simplex.Solver.TwoPhase

/-!
# Scratch: random problems with domains

Run with `nix develop -c lake env lean docs/process/proof-transforms/scratch/Fuzz.lean`.

For each random small problem (1 to 3 variables, 0 to 3 constraints, 1 or 2
objectives, a random domain per variable, zero coefficients and empty and
coincident domains included) three things are checked.

* `point`: every optimal answer of `twoPhaseSimplex` is a feasible point of the
  caller's problem, and its keys are mentioned variables.
* `interface`: what the plan assumes the phase branches can prove. The pipeline
  is run by hand (`preprocess`, `findFeasibleSolutionReserving`,
  `optimizeFeasibleSystem`); every optimal map `m` it gives for the transformed
  problem satisfies the transformed constraints and is `≥ 0` on every variable
  the transformed objectives and constraints mention. (The map also holds the
  objective variable, which may be negative; it is not mentioned.)
* `differential`: the same problem encoded by hand with no transform at all
  (every variable `x` written `p - n` with `p, n ≥ 0`, every bound an explicit
  row) gets the same answer: infeasible or not, and per objective unbounded or
  the same optimal value.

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

def nextSeed (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616

/-- A number in `[lo, hi]` and the next seed. -/
def pick (s : Nat) (lo hi : Int) : Int × Nat :=
  let s' := nextSeed s
  (lo + ((s' / 65536) % (hi - lo + 1).toNat : Nat), s')

structure Problem where
  dm : VarDomainMap
  objs : List ObjectiveFunction
  cs : List PolyConstraint
  deriving Repr

def genExpr (s : Nat) (vars : List Var) : VarLitMapSum × Nat :=
  vars.foldl (fun (acc : VarLitMapSum × Nat) v =>
    let (use, s1) := pick acc.2 0 3
    let (c, s2) := pick s1 (-3) 3
    -- a variable is left out one time in four; a coefficient may be 0
    if use == 0 then (acc.1, s2) else (acc.1.insert v (c : Rat), s2)) (∅, s)

def genDomain (s : Nat) : Option VarDomain × Nat :=
  let (kind, s1) := pick s 0 5
  let (l, s2) := pick s1 (-3) 3
  let (u, s3) := pick s2 (-3) 4
  match kind with
  | 0 => (none, s3)                                    -- no entry: unbounded
  | 1 => (some ⟨some (l : Rat), none⟩, s3)
  | 2 => (some ⟨none, some (u : Rat)⟩, s3)
  | 3 => (some ⟨some 0, none⟩, s3)                     -- the plain non-negative variable
  | _ => (some ⟨some (l : Rat), some (u : Rat)⟩, s3)   -- may be empty or coincident

def genProblem (seed : Nat) : Problem :=
  let (nv, s0) := pick seed 1 3
  let (sparse, s1) := pick s0 0 1
  let vars : List Var := (List.range nv.toNat).map (fun i => if sparse == 0 then i + 1 else 3 * i + 2)
  let (doms, s2) := vars.foldl (fun (acc : List (Var × VarDomain) × Nat) v =>
    let (d, s') := genDomain acc.2
    match d with
    | none => (acc.1, s')
    | some d => ((v, d) :: acc.1, s')) ([], s1)
  let (nc, s3) := pick s2 0 3
  let (cs, s4) := (List.range nc.toNat).foldl (fun (acc : List PolyConstraint × Nat) _ =>
    let (e, s') := genExpr acc.2 vars
    let (r, s'') := pick s' (-6) 6
    let (k, s''') := pick s'' 0 2
    let c : PolyConstraint :=
      match k with
      | 0 => .leq e r
      | 1 => .geq e r
      | _ => .eq e r
    (c :: acc.1, s''')) ([], s3)
  let (no, s5) := pick s4 1 2
  let (objs, _) := (List.range no.toNat).foldl (fun (acc : List ObjectiveFunction × Nat) _ =>
    let (e, s') := genExpr acc.2 vars
    let (k, s'') := pick s' 0 1
    ((if k == 0 then ObjectiveFunction.max e else .min e) :: acc.1, s'')) ([], s5)
  { dm := ⟨Std.TreeMap.ofList doms⟩, objs := objs, cs := cs }

/-! ## The three checks -/

inductive Answer where
  | infeasible
  | results (rs : List (Option Rat))   -- per objective: `none` is unbounded, `some` the optimal value
  | error (e : String)
  deriving BEq, Repr

def answerOf (dm : VarDomainMap) (objs : List ObjectiveFunction) (cs : List PolyConstraint)
    (origObjs : List ObjectiveFunction) (decodeMap : VarLitMap → VarLitMap) : Answer :=
  match twoPhaseSimplex 200 dm objs cs with
  | .error e => .error (toString (repr e))
  | .ok r =>
    match r.feasibleSystem with
    | none => .infeasible
    | some _ =>
      .results ((r.objectiveResults.zip origObjs).map (fun (o, orig) =>
        match o.outcome with
        | .unbounded => none
        | .optimal m => some (evalL orig.objective (decodeMap m))))

def pointOk (p : Problem) : Bool :=
  match twoPhaseSimplex 200 p.dm p.objs p.cs with
  | .error _ => false
  | .ok r =>
    r.objectiveResults.all (fun o =>
      match o.outcome with
      | .unbounded => true
      | .optimal m => checkPoint p.dm p.objs p.cs m)

def interfaceOk (p : Problem) : Bool :=
  let (tObjs, tCs, ts) := preprocess (collectAllVars p.objs p.cs) p.objs p.dm p.cs
  let reserved :=
    unions (tObjs.map (fun obj => keysSet obj.objective)) ∪
      Std.TreeSet.ofList (ts.filterMap (fun | .fix v _ => some v | _ => none))
  let mentioned := collectAllVars tObjs tCs
  match findFeasibleSolutionReserving 200 reserved tCs with
  | .error _ => false
  | .ok none => true
  | .ok (some fs) =>
    tObjs.all (fun tObj =>
      match optimizeFeasibleSystem 200 tObj fs with
      | .error _ => false
      | .ok .unbounded => true
      | .ok (.optimal m) =>
        tCs.all (holdsB m) && mentioned.toList.all (fun v => m.getD v 0 ≥ 0))

/-- `x = p - n` with `p = 2x + 100`, `n = 2x + 101`. -/
def splitExpr (e : VarLitMapSum) : VarLitMapSum :=
  e.foldl (fun acc v c => (acc.insert (2 * v + 100) c).insert (2 * v + 101) (-c)) ∅

def splitConstraint : PolyConstraint → PolyConstraint
  | .leq l r => .leq (splitExpr l) r
  | .geq l r => .geq (splitExpr l) r
  | .eq l r => .eq (splitExpr l) r

def splitObjective : ObjectiveFunction → ObjectiveFunction
  | .max o => .max (splitExpr o)
  | .min o => .min (splitExpr o)

/-- The problem with every variable split by hand and every bound a row, so
that `preprocess` generates no transform. -/
def byHand (p : Problem) : Problem :=
  let vars := (collectAllVars p.objs p.cs).toList
  let single (v : Var) : VarLitMapSum := splitExpr ((∅ : VarLitMapSum).insert v 1)
  let boundRows : List PolyConstraint := vars.flatMap (fun v =>
    let d := p.dm.unVarDomainMap.getD v unbounded
    (match d.lowerBound with | none => [] | some l => [PolyConstraint.geq (single v) l]) ++
    (match d.upperBound with | none => [] | some u => [PolyConstraint.leq (single v) u]))
  { dm := ⟨Std.TreeMap.ofList (vars.flatMap (fun v =>
      [(2 * v + 100, nonNegative), (2 * v + 101, nonNegative)]))⟩
    objs := p.objs.map splitObjective
    cs := boundRows ++ p.cs.map splitConstraint }

def differentialOk (p : Problem) : Bool :=
  let q := byHand p
  -- no transform is generated for the hand encoding
  (preprocess (collectAllVars q.objs q.cs) q.objs q.dm q.cs).2.2.isEmpty &&
  answerOf p.dm p.objs p.cs p.objs id == answerOf q.dm q.objs q.cs q.objs id

structure Tally where
  total : Nat := 0
  infeasible : Nat := 0
  optimal : Nat := 0
  unbounded : Nat := 0
  withTransforms : Nat := 0
  pointFailures : List Nat := []
  interfaceFailures : List Nat := []
  differentialFailures : List Nat := []
  deriving Repr

def run (first count : Nat) : Tally :=
  (List.range count).foldl (fun (t : Tally) i =>
    let seed := first + i
    let p := genProblem seed
    let ans := answerOf p.dm p.objs p.cs p.objs id
    let ts := (preprocess (collectAllVars p.objs p.cs) p.objs p.dm p.cs).2.2
    { total := t.total + 1
      infeasible := t.infeasible + (if ans == .infeasible then 1 else 0)
      optimal := t.optimal +
        (match ans with | .results rs => (rs.filter Option.isSome).length | _ => 0)
      unbounded := t.unbounded +
        (match ans with | .results rs => (rs.filter Option.isNone).length | _ => 0)
      withTransforms := t.withTransforms + (if ts.isEmpty then 0 else 1)
      pointFailures := if pointOk p then t.pointFailures else seed :: t.pointFailures
      interfaceFailures := if interfaceOk p then t.interfaceFailures else seed :: t.interfaceFailures
      differentialFailures :=
        if differentialOk p then t.differentialFailures else seed :: t.differentialFailures }) {}

#eval run 1 30000

/-! ## Controls: the checks can fail

Each control breaks one thing and counts the problems, among the first 3000,
on which the matching check notices. All three counts must be positive. -/

/-- The hand encoding without the upper-bound rows. -/
def byHandNoUpper (p : Problem) : Problem :=
  let q := byHand p
  { q with cs := q.cs.filter (fun c =>
      match c with
      | .leq l _ => !(l.size == 2 && l.keys.all (fun k => k ≥ 100) &&
          (l.toList.map (·.2)) == [1, -1] && !(p.cs.map splitConstraint).any (fun c' =>
            c'.lhs.toList == l.toList))
      | _ => true) }

def controlDifferential : Nat :=
  ((List.range 3000).filter (fun i =>
    let p := genProblem (1 + i)
    let q := byHandNoUpper p
    answerOf p.dm p.objs p.cs p.objs id != answerOf q.dm q.objs q.cs q.objs id)).length

/-- `point` against a solver that forgets the domains. -/
def controlPoint : Nat :=
  ((List.range 3000).filter (fun i =>
    let p := genProblem (1 + i)
    match twoPhaseSimplex 200 ⟨∅⟩ p.objs p.cs with
    | .error _ => false
    | .ok r => !r.objectiveResults.all (fun o =>
        match o.outcome with
        | .unbounded => true
        | .optimal m => checkPoint p.dm p.objs p.cs m))).length

/-- `interface` when the transformed constraints are checked against the map
of the caller's problem instead of the transformed one. -/
def controlInterface : Nat :=
  ((List.range 3000).filter (fun i =>
    let p := genProblem (1 + i)
    let (_, tCs, _) := preprocess (collectAllVars p.objs p.cs) p.objs p.dm p.cs
    match twoPhaseSimplex 200 p.dm p.objs p.cs with
    | .error _ => false
    | .ok r => !r.objectiveResults.all (fun o =>
        match o.outcome with
        | .unbounded => true
        | .optimal m => tCs.all (holdsB m)))).length

#eval (controlDifferential, controlPoint, controlInterface)
