import Linear
import Test.Support

/-!
# Final review, point 3: inputs of my own through the total solver

Two parts.

* Ten problems written by hand, with the answer I expect worked out on paper: the total
  solver's answer is compared with that, and with `solve` and `twoPhaseSimplex` given fuel
  1,000,000.
* Problems generated from a seed (a linear congruential generator, so the run repeats):
  for each, `twoPhaseSimplexTotal` against `solve` and `twoPhaseSimplex` with fuel 100,000,
  and what can be checked of the answer by direct evaluation: one result per objective in
  order, every reported optimal point satisfies every constraint and the domain of every
  mentioned variable, and assigns values to mentioned variables only.

Needs `lake build Test` (for the `BEq` instances and literal helpers of `Test/Support.lean`).

    nix develop -c lake env lean docs/process/proof-total/review-scratch/OwnRuns.lean
-/

open Linear.Simplex Linear.Simplex.Test

namespace FinalReview

/-! ## What can be checked by evaluation -/

/-- The value of a linear expression at a reported point (absent variables are 0). -/
def valueAt (point : VarLitMap) (expr : VarLitMapSum) : Rat :=
  expr.foldl (fun acc var coeff => acc + coeff * point.getD var 0) 0

def holdsAt (point : VarLitMap) : PolyConstraint → Bool
  | .leq lhs rhs => valueAt point lhs ≤ rhs
  | .geq lhs rhs => valueAt point lhs ≥ rhs
  | .eq lhs rhs => valueAt point lhs == rhs

def mentioned (objs : List ObjectiveFunction) (cs : List PolyConstraint) : List Var :=
  (objs.flatMap (·.objective.keys) ++ cs.flatMap (·.lhs.keys)).eraseDups

def inDomain (dm : VarDomainMap) (point : VarLitMap) (var : Var) : Bool :=
  let d := dm.unVarDomainMap.getD var unbounded
  let x := point.getD var 0
  (match d.lowerBound with | some l => decide (l ≤ x) | none => true) &&
  (match d.upperBound with | some u => decide (x ≤ u) | none => true)

/-- The point is feasible in the sense of `Feasible` of `Spec.lean`, by evaluation. -/
def feasibleAt (dm : VarDomainMap) (objs : List ObjectiveFunction) (cs : List PolyConstraint)
    (point : VarLitMap) : Bool :=
  cs.all (holdsAt point) && (mentioned objs cs).all (inDomain dm point)

/-- The checks on one answer that need no second solver. -/
def answerChecks (dm : VarDomainMap) (objs : List ObjectiveFunction) (cs : List PolyConstraint)
    (r : SimplexResult) : Bool :=
  match r.feasibleSystem with
  | none => r.objectiveResults.isEmpty
  | some _ =>
    r.objectiveResults.map (·.objectiveFunction) == objs &&
    r.objectiveResults.all (fun o =>
      match o.outcome with
      | .unbounded => true
      | .optimal point =>
        feasibleAt dm objs cs point && point.keys.all (fun v => (mentioned objs cs).contains v))

/-- The total solver's answer is the fueled solver's, through `solve` and through
`twoPhaseSimplex`. -/
def agrees (fuel : Nat) (dm : VarDomainMap) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) : Bool :=
  let t := twoPhaseSimplexTotal dm objs cs
  solve fuel dm objs cs == some t && twoPhaseSimplex fuel dm objs cs == .ok t

/-- The objective values of the optimal results, `none` for an unbounded one. -/
def values (r : SimplexResult) : List (Option Rat) :=
  r.objectiveResults.map (fun o =>
    match o.outcome with
    | .optimal point => some (valueAt point o.objectiveFunction.objective)
    | .unbounded => none)

def nonNeg (vars : List Var) : VarDomainMap := varDomainMap (vars.map (·, nonNegative))

/-! ## Ten problems written by hand -/

-- 1. Klee-Minty, three variables: max 4x1 + 2x2 + x3 with x1 ≤ 5, 4x1 + x2 ≤ 25,
--    8x1 + 4x2 + x3 ≤ 125. Optimum 125 at (0, 0, 125).
def km : List PolyConstraint :=
  [ .leq (varLitMap [(1, 1)]) 5, .leq (varLitMap [(1, 4), (2, 1)]) 25
  , .leq (varLitMap [(1, 8), (2, 4), (3, 1)]) 125 ]
def kmObj : List ObjectiveFunction := [.max (varLitMap [(1, 4), (2, 2), (3, 1)])]
#guard values (twoPhaseSimplexTotal (nonNeg [1, 2, 3]) kmObj km) == [some 125]
#guard agrees 1000000 (nonNeg [1, 2, 3]) kmObj km
#guard answerChecks (nonNeg [1, 2, 3]) kmObj km (twoPhaseSimplexTotal (nonNeg [1, 2, 3]) kmObj km)

-- 2. Beale's cycling example: max 3/4 x1 - 20 x2 + 1/2 x3 - 6 x4 with
--    1/4 x1 - 8 x2 - x3 + 9 x4 ≤ 0, 1/2 x1 - 12 x2 - 1/2 x3 + 3 x4 ≤ 0, x3 ≤ 1.
--    Optimum 5/4 at x1 = 1, x3 = 1. As a minimum of the negated objective: -5/4.
def beale : List PolyConstraint :=
  [ .leq (varLitMap [(1, 1 / 4), (2, -8), (3, -1), (4, 9)]) 0
  , .leq (varLitMap [(1, 1 / 2), (2, -12), (3, -1 / 2), (4, 3)]) 0
  , .leq (varLitMap [(3, 1)]) 1 ]
def bealeObjs : List ObjectiveFunction :=
  [ .max (varLitMap [(1, 3 / 4), (2, -20), (3, 1 / 2), (4, -6)])
  , .min (varLitMap [(1, -3 / 4), (2, 20), (3, -1 / 2), (4, 6)]) ]
#guard values (twoPhaseSimplexTotal (nonNeg [1, 2, 3, 4]) bealeObjs beale) == [some (5 / 4), some (-5 / 4)]
#guard agrees 1000000 (nonNeg [1, 2, 3, 4]) bealeObjs beale
#guard answerChecks (nonNeg [1, 2, 3, 4]) bealeObjs beale
  (twoPhaseSimplexTotal (nonNeg [1, 2, 3, 4]) bealeObjs beale)

-- 3. A mentioned variable with an empty domain, 3 ≤ x1 ≤ 1: infeasible.
def emptyDomain : VarDomainMap := varDomainMap [(1, ⟨some 3, some 1⟩)]
#guard (twoPhaseSimplexTotal emptyDomain [.max (varLitMap [(1, 1)])] []).feasibleSystem.isNone
#guard agrees 1000000 emptyDomain [.max (varLitMap [(1, 1)])] []

-- 4. The same empty domain on a variable the problem does not mention (variable 7): the
--    specification ignores it, so max x1 with x1 ≤ 4, x1 ≥ 0 is feasible with optimum 4.
def unmentioned : VarDomainMap := varDomainMap [(1, nonNegative), (7, ⟨some 3, some 1⟩)]
#guard values (twoPhaseSimplexTotal unmentioned [.max (varLitMap [(1, 1)])]
  [.leq (varLitMap [(1, 1)]) 4]) == [some 4]
#guard agrees 1000000 unmentioned [.max (varLitMap [(1, 1)])] [.leq (varLitMap [(1, 1)]) 4]

-- 5. A free variable and no constraint: min x1 and max x1 are both unbounded; the empty
--    domain map leaves x1 without bounds.
#guard values (twoPhaseSimplexTotal (varDomainMap []) [.min (varLitMap [(1, 1)]),
  .max (varLitMap [(1, 1)])] []) == [none, none]
#guard agrees 1000000 (varDomainMap []) [.min (varLitMap [(1, 1)]), .max (varLitMap [(1, 1)])] []

-- 6. Redundant equalities: x1 + x2 = 2 and 2x1 + 2x2 = 4, x ≥ 0. max x1 is 2, min x1 is 0,
--    max x1 - x2 is 2, min x1 - x2 is -2.
def redundant : List PolyConstraint :=
  [.eq (varLitMap [(1, 1), (2, 1)]) 2, .eq (varLitMap [(1, 2), (2, 2)]) 4]
def redundantObjs : List ObjectiveFunction :=
  [ .max (varLitMap [(1, 1)]), .min (varLitMap [(1, 1)])
  , .max (varLitMap [(1, 1), (2, -1)]), .min (varLitMap [(1, 1), (2, -1)]) ]
#guard values (twoPhaseSimplexTotal (nonNeg [1, 2]) redundantObjs redundant)
  == [some 2, some 0, some 2, some (-2)]
#guard agrees 1000000 (nonNeg [1, 2]) redundantObjs redundant
#guard answerChecks (nonNeg [1, 2]) redundantObjs redundant
  (twoPhaseSimplexTotal (nonNeg [1, 2]) redundantObjs redundant)

-- 7. A variable that only an objective mentions, with a bound: max x5 with x5 ≤ 7 from its
--    domain, and a constraint on x1 only. Optimum 7. Without the bound: unbounded.
def objOnly : VarDomainMap := varDomainMap [(1, nonNegative), (5, ⟨some 0, some 7⟩)]
#guard values (twoPhaseSimplexTotal objOnly [.max (varLitMap [(5, 1)])]
  [.leq (varLitMap [(1, 1)]) 3]) == [some 7]
#guard values (twoPhaseSimplexTotal (nonNeg [1, 5]) [.max (varLitMap [(5, 1)])]
  [.leq (varLitMap [(1, 1)]) 3]) == [none]
#guard agrees 1000000 objOnly [.max (varLitMap [(5, 1)])] [.leq (varLitMap [(1, 1)]) 3]

-- 8. No objective and contradicting constraints: x1 ≥ 2 and x1 ≤ 1. Infeasible, no results.
#guard twoPhaseSimplexTotal (nonNeg [1]) []
    [.geq (varLitMap [(1, 1)]) 2, .leq (varLitMap [(1, 1)]) 1]
  == { feasibleSystem := none, objectiveResults := [] }
#guard agrees 1000000 (nonNeg [1]) [] [.geq (varLitMap [(1, 1)]) 2, .leq (varLitMap [(1, 1)]) 1]

-- 9. Constant constraints. `0 ≤ -1` alone makes the problem infeasible; `0 ≥ -1` is a
--    tautology and changes nothing (max x1, x1 ≤ 6: optimum 6).
#guard (twoPhaseSimplexTotal (nonNeg [1]) [.max (varLitMap [(1, 1)])]
  [.leq (varLitMap [(1, 1)]) 6, .leq (varLitMap []) (-1)]).feasibleSystem.isNone
#guard values (twoPhaseSimplexTotal (nonNeg [1]) [.max (varLitMap [(1, 1)])]
  [.leq (varLitMap [(1, 1)]) 6, .geq (varLitMap []) (-1)]) == [some 6]
#guard agrees 1000000 (nonNeg [1]) [.max (varLitMap [(1, 1)])]
  [.leq (varLitMap [(1, 1)]) 6, .geq (varLitMap []) (-1)]

-- 10. An explicit zero coefficient makes a variable "mentioned": x2 has key 2 with
--     coefficient 0 in the constraint and domain 3 ≤ x2 ≤ 1, so the problem is infeasible;
--     without that key it is feasible.
def zeroKey : VarDomainMap := varDomainMap [(1, nonNegative), (2, ⟨some 3, some 1⟩)]
#guard (twoPhaseSimplexTotal zeroKey [.max (varLitMap [(1, 1)])]
  [.leq (varLitMap [(1, 1), (2, 0)]) 4]).feasibleSystem.isNone
#guard values (twoPhaseSimplexTotal zeroKey [.max (varLitMap [(1, 1)])]
  [.leq (varLitMap [(1, 1)]) 4]) == [some 4]
#guard agrees 1000000 zeroKey [.max (varLitMap [(1, 1)])] [.leq (varLitMap [(1, 1), (2, 0)]) 4]

/-! ## Generated problems -/

def step (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- A number in `[lo, hi]` and the next state. The high bits are used. -/
def pick (s : Nat) (lo hi : Int) : Int × Nat :=
  let s' := step s
  (lo + ((s' / 2 ^ 33) % (hi - lo + 1).toNat : Nat), s')

def genExpr (s : Nat) (nVars : Nat) : VarLitMapSum × Nat := Id.run do
  let mut s := s
  let mut m : VarLitMapSum := ∅
  for v in [1:nVars + 1] do
    let (kind, s1) := pick s 0 5
    let (c, s2) := pick s1 (-3) 3
    s := s2
    -- kind 0 and 1: the variable is absent; kind 2: any coefficient, also an explicit 0
    if kind ≥ 2 then
      if kind == 2 || c != 0 then m := m.insert v (c : Rat)
  return (m, s)

def genDomain (s : Nat) : Option VarDomain × Nat :=
  let (kind, s1) := pick s 0 7
  let (a, s2) := pick s1 (-3) 3
  let (b, s3) := pick s2 (-3) 6
  let (den, s4) := pick s3 1 2
  let l : Rat := (a : Rat) / (den : Rat)
  let u : Rat := (b : Rat)
  match kind with
  | 0 => (none, s4)                       -- not in the domain map
  | 1 => (some unbounded, s4)
  | 2 | 3 => (some nonNegative, s4)
  | 4 => (some (lowerBoundOnly l), s4)
  | 5 => (some (upperBoundOnly u), s4)
  | 6 => (some (boundedRange l u), s4)    -- may be empty, or a single point
  | _ => (some (boundedRange u u), s4)

structure Problem where
  dm : VarDomainMap
  objs : List ObjectiveFunction
  cs : List PolyConstraint

def genProblem (seed : Nat) : Problem := Id.run do
  let mut s := step (step seed)
  let (nVars, s1) := pick s 1 4
  let (nCs, s2) := pick s1 0 5
  let (nObjs, s3) := pick s2 0 3
  s := s3
  let mut doms : List (Var × VarDomain) := []
  for v in [1:nVars.toNat + 2] do   -- one variable more than the expressions use
    let (d, s') := genDomain s
    s := s'
    if let some d := d then doms := (v, d) :: doms
  let mut cs : List PolyConstraint := []
  for _ in [0:nCs.toNat] do
    let (e, s') := genExpr s nVars.toNat
    let (rel, s'') := pick s' 0 3
    let (rhs, s''') := pick s'' (-4) 9
    s := s'''
    let c := match rel with
      | 0 | 1 => PolyConstraint.leq e (rhs : Rat)
      | 2 => PolyConstraint.geq e (rhs : Rat)
      | _ => PolyConstraint.eq e (rhs : Rat)
    cs := c :: cs
  let mut objs : List ObjectiveFunction := []
  for _ in [0:nObjs.toNat] do
    let (e, s') := genExpr s (nVars.toNat + 1)
    let (dir, s'') := pick s' 0 1
    s := s''
    objs := (if dir == 0 then ObjectiveFunction.max e else ObjectiveFunction.min e) :: objs
  return { dm := varDomainMap doms, objs := objs, cs := cs }

structure Tally where
  problems : Nat := 0
  disagree : Nat := 0
  failedChecks : Nat := 0
  infeasible : Nat := 0
  feasible : Nat := 0
  optimal : Nat := 0
  unbounded : Nat := 0
  withArtificial : Nat := 0
  /-- Problems for which fuel 1 does not answer, so the doubling search restarts. -/
  restarted : Nat := 0
  /-- The largest `k` such that fuel `2 ^ k` was the first to answer. -/
  maxDoublings : Nat := 0
  deriving Repr

def firstPower (p : Problem) : Nat := Id.run do
  for k in [0:40] do
    if (solve (2 ^ k) p.dm p.objs p.cs).isSome then return k
  return 40

def run (firstSeed count : Nat) : Tally := Id.run do
  let mut t : Tally := {}
  for seed in [firstSeed:firstSeed + count] do
    let p := genProblem seed
    let r := twoPhaseSimplexTotal p.dm p.objs p.cs
    let k := firstPower p
    t := { t with
      problems := t.problems + 1
      disagree := t.disagree + (if agrees 100000 p.dm p.objs p.cs then 0 else 1)
      failedChecks := t.failedChecks + (if answerChecks p.dm p.objs p.cs r then 0 else 1)
      infeasible := t.infeasible + (if r.feasibleSystem.isNone then 1 else 0)
      feasible := t.feasible + (if r.feasibleSystem.isSome then 1 else 0)
      optimal := t.optimal + (r.objectiveResults.filter (fun o =>
        match o.outcome with | .optimal _ => true | .unbounded => false)).length
      unbounded := t.unbounded + (r.objectiveResults.filter (fun o =>
        match o.outcome with | .optimal _ => false | .unbounded => true)).length
      withArtificial := t.withArtificial +
        (match r.feasibleSystem with | some fs => (if fs.artificialVars.isEmpty then 0 else 1) | none => 0)
      restarted := t.restarted + (if k > 0 then 1 else 0)
      maxDoublings := max t.maxDoublings k }
  return t

-- One generated problem, to show what the generator writes.
#eval (genProblem 7).objs
#eval (genProblem 7).cs
#eval (genProblem 7).dm

#eval run 1 20000

end FinalReview
