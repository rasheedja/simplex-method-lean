import Linear.Simplex.Solver.TwoPhase

/-!
# Termination spec, review round 1: does the port answer, and how?

Runs the port's `twoPhaseSimplex` on random small problems with a fixed fuel
and counts the three possible outcomes: an answer, `outOfFuel`, `impossible`.
`Terminates` says the second can always be avoided with enough fuel and the
third never stands in the way. This is evidence for it, not a proof.

The generator is the one of `spec-review/scratch/haskell/Fuzz.hs`, restated in
Lean: zero coefficients, empty left-hand sides, all-zero constraints, every
domain shape including empty ones, domain entries for unmentioned variables,
sparse ids and id 0.

Run, from the root of a worktree that has the port (after `lake build`):
`nix develop -c lake env lean --run <path to this file> <seed> <count> <fuel>`
-/

open Linear.Simplex

namespace PortFuzz

abbrev Gen := StateM UInt64

def nextWord : Gen UInt64 := do
  let s ← get
  let s' := s + 0x9e3779b97f4a7c15
  set s'
  let z1 := (s' ^^^ (s' >>> 30)) * 0xbf58476d1ce4e5b9
  let z2 := (z1 ^^^ (z1 >>> 27)) * 0x94d049bb133111eb
  pure (z2 ^^^ (z2 >>> 31))

/-- A number in `lo..hi`, both included. -/
def range (lo hi : Nat) : Gen Nat := do
  let w ← nextWord
  pure (lo + w.toNat % (hi - lo + 1))

def pick {α : Type} [Inhabited α] (xs : List α) : Gen α := do
  let i ← range 0 (xs.length - 1)
  pure (xs.getD i default)

def chance (percent : Nat) : Gen Bool := do
  let n ← range 1 100
  pure (n ≤ percent)

def subsetOf {α : Type} (percent : Nat) (xs : List α) : Gen (List α) :=
  xs.filterM (fun _ => chance percent)

def replicate {α : Type} (n : Nat) (g : Gen α) : Gen (List α) :=
  (List.range n).mapM (fun _ => g)

/-- Mostly integers in -4..4, sometimes halves. -/
def genRational : Gen SimplexNum := do
  let halves ← chance 14
  if halves then
    let n ← range 0 10
    pure (((n : Int) - 5 : Int) / 2)
  else
    let n ← range 0 8
    pure (((n : Int) - 4 : Int))

def genCoeff : Gen SimplexNum := do
  let zero ← chance 20
  if zero then pure 0 else genRational

def absRat (r : SimplexNum) : SimplexNum := if r < 0 then -r else r

def genDomain : Gen VarDomain := do
  let k ← range 1 29
  let l ← genRational
  let u ← genRational
  if k ≤ 4 then pure ⟨none, none⟩
  else if k ≤ 12 then pure ⟨some 0, none⟩
  else if k ≤ 17 then pure ⟨some l, none⟩
  else if k ≤ 21 then pure ⟨none, some u⟩
  else if k ≤ 26 then pure ⟨some l, some (l + absRat u)⟩
  else if k ≤ 28 then pure ⟨some l, some l⟩
  else pure ⟨some l, some u⟩

def genLhs (vars : List Var) : Gen VarLitMapSum := do
  let chosen ← subsetOf 60 vars
  let zeroRow ← chance 20
  let entries ← chosen.mapM (fun v => do
    let c ← if zeroRow then pure 0 else genCoeff
    pure (v, c))
  pure (Std.TreeMap.ofList entries)

def evalAt (point : Std.TreeMap Var SimplexNum) (coeffs : VarLitMapSum) : SimplexNum :=
  (coeffs.toList.map (fun (v, c) => c * point.getD v 0)).sum

def genConstraint (witness : Std.TreeMap Var SimplexNum) (vars : List Var) : Gen PolyConstraint := do
  let l ← genLhs vars
  let r ← genRational
  let consistent ← chance 75
  let at_ := evalAt witness l
  let k ← range 0 4
  if consistent then
    pure (match k with
      | 0 => .leq l (at_ + absRat r)
      | 1 => .geq l (at_ - absRat r)
      | 2 => .eq l at_
      | 3 => .leq l at_
      | _ => .geq l at_)
  else
    pure (match k % 3 with
      | 0 => .leq l r
      | 1 => .geq l r
      | _ => .eq l r)

def genWitness (dom : Option VarDomain) : Gen SimplexNum := do
  let r ← genRational
  pure (match dom with
    | some ⟨some l, some u⟩ => max l (min u r)
    | some ⟨some l, none⟩ => max l r
    | some ⟨none, some u⟩ => min u r
    | _ => r)

def genZeroConstraint (ghosts : List Var) : Gen PolyConstraint := do
  let chosen ← subsetOf 70 ghosts
  let l : VarLitMapSum := Std.TreeMap.ofList (chosen.map (fun g => (g, (0 : SimplexNum))))
  let r ← genRational
  let tautology ← chance 85
  let k ← range 0 2
  if tautology then
    pure (match k with
      | 0 => .leq l (absRat r)
      | 1 => .geq l (-(absRat r))
      | _ => .eq l 0)
  else
    pure (match k with
      | 0 => .leq l r
      | 1 => .geq l r
      | _ => .eq l r)

def genObjective (vars : List Var) : Gen ObjectiveFunction := do
  let l ← genLhs vars
  let isMax ← chance 50
  pure (if isMax then .max l else .min l)

def pools : List (List Var) :=
  [[1, 2, 3], [0, 1, 2], [1, 2, 3, 4], [1, 2, 3, 4, 5], [1, 2, 3, 4, 5, 6], [1, 2, 3, 4, 5, 6, 7, 8],
    [2, 5, 9], [0, 3, 4, 8], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]]

def genProblem (maxVars maxCons : Nat) :
    Gen (VarDomainMap × List ObjectiveFunction × List PolyConstraint) := do
  let pool ← pick pools
  let vars := (← subsetOf 60 pool).take maxVars
  let ghosts := (← subsetOf 30 pool).take 2
  let domVars ← subsetOf 70 pool
  let doms ← domVars.mapM (fun v => do pure (v, ← genDomain))
  let domMap : Std.TreeMap Var VarDomain := Std.TreeMap.ofList doms
  let witness : Std.TreeMap Var SimplexNum :=
    Std.TreeMap.ofList (← pool.mapM (fun v => do pure (v, ← genWitness domMap[v]?)))
  let nC ← range 0 maxCons
  let cons ← replicate nC (genConstraint witness vars)
  let nZ ← range 0 2
  let zeroCons ← replicate nZ (genZeroConstraint ghosts)
  let zerosFirst ← chance 50
  let nO ← range 0 3
  let objs ← replicate nO (genObjective vars)
  pure (⟨domMap⟩, objs, if zerosFirst then zeroCons ++ cons else cons ++ zeroCons)

/-- The least fuel in `1, 2, 4, ...` up to `limit` that yields an answer. -/
def enoughFuel (limit : Nat) (domainMap : VarDomainMap) (objs : List ObjectiveFunction)
    (constraints : List PolyConstraint) : Nat := Id.run do
  let mut fuel := 1
  while fuel < limit do
    if (twoPhaseSimplex fuel domainMap objs constraints).toOption.isSome then return fuel
    fuel := fuel * 2
  return limit

end PortFuzz

open PortFuzz in
def main (args : List String) : IO UInt32 := do
  let (seed, count, fuel, maxVars, maxCons) :=
    match args.map String.toNat! with
    | [s, n, f] => (s, n, f, 4, 5)
    | [s, n, f, v, c] => (s, n, f, v, c)
    | _ => (1, 2000, 200, 4, 5)
  let mut answers := 0
  let mut feasible := 0
  let mut outOfFuel := 0
  let mut impossible := 0
  let mut fuelHistogram : Std.TreeMap Nat Nat := ∅
  for i in [0:count] do
    let ((domainMap, objs, constraints), _) :=
      (genProblem maxVars maxCons).run (UInt64.ofNat (seed * 1000003 + i))
    match twoPhaseSimplex fuel domainMap objs constraints with
    | .ok result =>
      answers := answers + 1
      if result.feasibleSystem.isSome then feasible := feasible + 1
      let enough := enoughFuel fuel domainMap objs constraints
      fuelHistogram := fuelHistogram.insert enough (fuelHistogram.getD enough 0 + 1)
    | .error .outOfFuel =>
      outOfFuel := outOfFuel + 1
      if outOfFuel ≤ 3 then
        IO.println s!"[outOfFuel] case {i}: {repr domainMap} {repr objs} {repr constraints}"
    | .error (.impossible message) =>
      impossible := impossible + 1
      if impossible ≤ 3 then
        IO.println s!"[impossible: {message}] case {i}: {repr domainMap} {repr objs} {repr constraints}"
  IO.println s!"cases: {count}, seed: {seed}, fuel: {fuel}, up to {maxVars} variables and {maxCons + 2} constraints"
  IO.println s!"  answered: {answers} (feasible: {feasible}, infeasible: {answers - feasible})"
  IO.println s!"  out of fuel: {outOfFuel}"
  IO.println s!"  impossible: {impossible}"
  IO.println s!"  least power of two of fuel that was enough, with how many cases: {fuelHistogram.toList}"
  pure (if outOfFuel + impossible = 0 then 0 else 1)
