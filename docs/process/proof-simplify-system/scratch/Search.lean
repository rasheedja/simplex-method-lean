import Linear.Simplex.Solver.TwoPhase
import Linear.Simplex.Spec

/-!
Plan-review scratch (round 1): search for a counterexample to items 1, 4, 5
and 6 of the plan by evaluating `simplifySystem` on small inputs. Run from the
worktree root:

    nix develop -c lake env lean docs/process/proof-simplify-system/scratch/Search.lean

`Holds` is decided at a grid of assignments, so a `0` in a "failures" line means
"no counterexample on this grid", not a proof. Output: `search.out`; the run
takes about 7 minutes.
-/

open Linear.Simplex Std

/-- `PolyConstraint.Holds`, decided. -/
def holdsB (x : Assignment) : PolyConstraint → Bool
  | .leq l r => decide (evalLinear l x ≤ r)
  | .geq l r => decide (evalLinear l x ≥ r)
  | .eq l r => decide (evalLinear l x = r)

example (x : Assignment) (c : PolyConstraint) : holdsB x c = true ↔ c.Holds x := by
  cases c <;> simp [holdsB, PolyConstraint.Holds]

def allHold (x : Assignment) (cs : List PolyConstraint) : Bool := cs.all (holdsB x)

/-- Assignments: `x 1` and `x 2` range over values on both sides of every
right-hand side used below (and of their differences); other variables are 0. -/
def grid : List Assignment :=
  let vals : List SimplexNum := [-2, -1, 0, 1/2, 4, 5, 6]
  vals.flatMap fun a => vals.map fun b => fun v => if v = 1 then a else if v = 2 then b else 0

def mk (rel : Nat) (l : VarLitMapSum) (r : SimplexNum) : PolyConstraint :=
  match rel with
  | 0 => .leq l r
  | 1 => .geq l r
  | _ => .eq l r

def showC (c : PolyConstraint) : String :=
  let k := match c with | .leq .. => "leq" | .geq .. => "geq" | .eq .. => "eq"
  s!"{k} {repr c.lhs.toList} {c.rhs}"

/-- All lists of length exactly `n` over `alphabet`. -/
def listsOfLength (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => (listsOfLength alphabet n).flatMap fun l => alphabet.map (· :: l)

def listsUpTo (alphabet : List α) (n : Nat) : List (List α) :=
  (List.range (n + 1)).flatMap (listsOfLength alphabet)

def variableConstraints (cs : List PolyConstraint) : List PolyConstraint :=
  (simplifySystem cs).filter (fun c => !isConstantConstraint c)

/-- Item 1 on the grid. -/
def item1 (cs : List PolyConstraint) : Bool :=
  grid.all fun x => allHold x (simplifySystem cs) == allHold x cs

/-- Item 4 on the grid. -/
def item4 (cs : List PolyConstraint) : Bool :=
  (contradictingConstantConstraints cs).isEmpty || grid.all fun x => !allHold x cs

/-- Item 5 on the grid. -/
def item5 (cs : List PolyConstraint) : Bool :=
  !(contradictingConstantConstraints cs).isEmpty
    || grid.all fun x => allHold x (variableConstraints cs) == allHold x cs

/-- Item 6: a surviving constraint has a nonzero coefficient. -/
def item6 (cs : List PolyConstraint) : Bool :=
  (variableConstraints cs).all fun c => c.lhs.toList.any fun e => e.2 != 0

/-- Item 3, second part, on the grid: for a constant constraint,
`isContradiction` is the negation of `Holds`. -/
def item3 (c : PolyConstraint) : Bool :=
  !isConstantConstraint c || grid.all fun x => isContradiction c == !holdsB x c

structure Tally where
  cases : Nat := 0
  reduced : Nat := 0
  fail1 : Nat := 0
  fail4 : Nat := 0
  fail5 : Nat := 0
  fail6 : Nat := 0
  withContradiction : Nat := 0
  firstFailure : Option String := none
  deriving Repr

def run (inputs : List (List PolyConstraint)) : Tally :=
  inputs.foldl
    (fun t cs =>
      let ok1 := item1 cs
      let ok4 := item4 cs
      let ok5 := item5 cs
      let ok6 := item6 cs
      { cases := t.cases + 1
        reduced := t.reduced + (if (simplifySystem cs).length < cs.length then 1 else 0)
        fail1 := t.fail1 + (if ok1 then 0 else 1)
        fail4 := t.fail4 + (if ok4 then 0 else 1)
        fail5 := t.fail5 + (if ok5 then 0 else 1)
        fail6 := t.fail6 + (if ok6 then 0 else 1)
        withContradiction :=
          t.withContradiction + (if (contradictingConstantConstraints cs).isEmpty then 0 else 1)
        firstFailure :=
          if t.firstFailure.isSome || (ok1 && ok4 && ok5 && ok6) then t.firstFailure
          else some (toString (cs.map showC)) })
    {}

/-! ## Left-hand sides -/

def lEmpty : VarLitMapSum := ∅
def lZero1 : VarLitMapSum := TreeMap.ofList ([(1, 0)] : List (Var × SimplexNum))
def lZero12 : VarLitMapSum := TreeMap.ofList ([(1, 0), (2, 0)] : List (Var × SimplexNum))
def lX : VarLitMapSum := TreeMap.ofList ([(1, 1)] : List (Var × SimplexNum))
/-- `lX` with an explicit zero: another key, the same value. -/
def lXZero : VarLitMapSum := TreeMap.ofList ([(1, 1), (2, 0)] : List (Var × SimplexNum))
/-- Equal to `lXZero` as a list, built in another order through another tree. -/
def lXZero' : VarLitMapSum := (((∅ : VarLitMapSum).insert 3 7).insert 2 0).insert 1 1 |>.erase 3
def lXY : VarLitMapSum := TreeMap.ofList ([(1, 1), (2, 1)] : List (Var × SimplexNum))
def lXmY : VarLitMapSum := TreeMap.ofList ([(1, 2), (2, -1)] : List (Var × SimplexNum))

/-- The key at the root of the tree behind a map. -/
def rootKey (m : VarLitMapSum) : Option Var :=
  match m.inner.inner with
  | .inner _ k _ _ _ => some k
  | .leaf => none

-- `lXZero` and `lXZero'` are different trees (the roots differ) and one key.
#eval (rootKey lXZero, rootKey lXZero')
#eval (lXZero.toList == lXZero'.toList,
       compare (constraintKey (.leq lXZero 5)) (constraintKey (.geq lXZero' 5)))

/-! ## The documented corner, and the cases the brief names -/

#eval (simplifySystem [.leq lX 5, .geq lX 5, .leq lX 5]).map showC
#eval (simplifySystem [.leq lXZero 5, .geq lXZero' 5, .leq lX 5, .eq lX 5]).map showC
#eval (simplifySystem [.leq lEmpty 0, .geq lEmpty 0, .leq lZero1 (-1), .geq lEmpty 1]).map showC
#eval (contradictingConstantConstraints
        [.leq lEmpty 0, .geq lEmpty 0, .leq lZero1 (-1), .geq lEmpty 1]).map showC
#eval (variableConstraints [.leq lEmpty 0, .geq lZero12 0, .leq lX 5, .leq lXZero 5]).map showC

/-! ## E1: every list of length 0 to 8 over the three relations at one key -/

#eval run (listsUpTo [mk 0 lX 5, mk 1 lX 5, mk 2 lX 5] 8)

/-! ## E1c: the same at a constant key, for right-hand sides 0, 1 and -1 -/

#eval run (listsUpTo [mk 0 lZero1 0, mk 1 lZero1 0, mk 2 lZero1 0] 7)
#eval run (listsUpTo [mk 0 lEmpty 1, mk 1 lEmpty 1, mk 2 lEmpty 1] 7)
#eval run (listsUpTo [mk 0 lZero12 (-1), mk 1 lZero12 (-1), mk 2 lZero12 (-1)] 7)

/-! ## E2: three relations, keys that differ only by an explicit zero, and a
map equal to one of them as a list: length 0 to 5 over nine constraints -/

#eval run (listsUpTo
  ((List.range 3).flatMap fun rel => [mk rel lX 5, mk rel lXZero 5, mk rel lXZero' 5]) 5)

/-! ## E3: three relations, eight left-hand sides, three right-hand sides:
length 0 to 2 over 72 constraints, and length 3 over the 48 with `rhs ≠ 5` -/

def lhss : List VarLitMapSum := [lEmpty, lZero1, lZero12, lX, lXZero, lXZero', lXY, lXmY]

def alphabet3 (rhss : List SimplexNum) : List PolyConstraint :=
  (List.range 3).flatMap fun rel => lhss.flatMap fun l => rhss.map fun r => mk rel l r

#eval run (listsUpTo (alphabet3 [0, 5, -1]) 2)
#eval run (listsOfLength (alphabet3 [0, -1]) 3)

/-! ## E4: constant and variable constraints mixed, length 0 to 4 over 18 -/

#eval run (listsUpTo
  ((List.range 3).flatMap fun rel =>
    [mk rel lEmpty 0, mk rel lZero1 0, mk rel lEmpty 1, mk rel lZero1 (-1), mk rel lX 5,
      mk rel lXY 5]) 4)

/-! ## Item 3 on every constraint of the alphabet -/

#eval ((alphabet3 [0, 5, -1, 1/2]).all item3, (alphabet3 [0, 5, -1, 1/2]).length)
