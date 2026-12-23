import Std.Data.TreeMap
import Std.Data.TreeSet
import Linear.Simplex.Types

/-!
# Util

Mirrors `Linear.Simplex.Util` of the Haskell `simplex-method` library, without
the logging helpers, and adds the stand-ins for the `Data.Map`, `Data.Set` and
`Prelude` functions the solver uses that Lean's `Std` does not provide. A
Haskell `where` helper `h` of a function `f` is the definition `f.h`, with the
variables it captures as leading parameters.

The stand-ins are deliberately built from `alter`, `filter`, `foldl`, `ofList`
and `∪`, which `Std` has lemmas for. Do not replace them with shorter `Std`
functions that have none.
-/

namespace Linear.Simplex

/-! ## Stand-ins for `Data.Map`, `Data.Set` and `Prelude` -/

/-- `M.insertWith`: `f new old`. -/
def insertWith {α β} {cmp : α → α → Ordering} (f : β → β → β) (k : α) (new : β)
    (m : Std.TreeMap α β cmp) : Std.TreeMap α β cmp :=
  m.alter k (fun | none => some new | some old => some (f new old))

/-- `M.withoutKeys`. -/
def withoutKeys  (m : Std.TreeMap α β cmp) (ks : Std.TreeSet α cmp) := m.filter (fun k _ => !ks.contains k)

/-- `M.restrictKeys`. -/
def restrictKeys (m : Std.TreeMap α β cmp) (ks : Std.TreeSet α cmp) := m.filter (fun k _ => ks.contains k)

/-- `M.keysSet`. -/
def keysSet (m : Std.TreeMap Var β) : Std.TreeSet Var :=
  Std.TreeSet.ofList m.keys

/-- `Set.unions`. -/
def unions (ss : List (Std.TreeSet Var)) : Std.TreeSet Var :=
  ss.foldl (fun acc s => acc ∪ s) ∅

/-- `Prelude.signum`: -1, 0 or 1. -/
def signum (q : SimplexNum) : SimplexNum :=
  if q < 0 then -1 else if q = 0 then 0 else 1

/-- `minimum` under the strict order `lt`: `none` on `[]`, and the first
minimum wins. -/
def minimumBy (lt : α → α → Bool) : List α → Option α
  | [] => none
  | x :: xs => some (xs.foldl (fun best y => if lt y best then y else best) x)

/-- `Data.List.mapAccumL`: left to right. -/
def mapAccumL (f : σ → α → σ × β) (s : σ) (xs : List α) : σ × List β :=
  match xs with
  | [] => (s, [])
  | x :: xs =>
    let (s', y) := f s x
    let (s'', ys) := mapAccumL f s' xs
    (s'', y :: ys)

/-- `mapAccumL` for a step that can fail: left to right, stopping at the first
failure. -/
def mapAccumLM [Monad m] (f : σ → α → m (σ × β)) (s : σ) (xs : List α) : m (σ × List β) :=
  match xs with
  | [] => pure (s, [])
  | x :: xs => do
    let (s', y) ← f s x
    let (s'', ys) ← mapAccumLM f s' xs
    pure (s'', y :: ys)

/-! ## `Linear.Simplex.Util` -/

/-- Is the given `ObjectiveFunction` to be maximised? -/
def isMax : ObjectiveFunction → Bool
  | .max _ => true
  | .min _ => false

/-- The relation of a `PolyConstraint`. `simplifySystem` groups constraints by
relation, so it needs to talk about the relation on its own. -/
inductive RelationKind where
  | relationLeq
  | relationGeq
  | relationEq
  deriving DecidableEq, Repr

/-- Everything `simplifySystem` needs to know about all the constraints that
share one `(lhs, rhs)` key before it can decide what that key reduces to. -/
structure RelationSummary where
  /-- The relation of the first constraint carrying the key. -/
  firstKind : RelationKind
  /-- Does a constraint with a different relation carry the key too? -/
  otherKindPresent : Bool
  /-- How many constraints with `firstKind` carry the key, counted up to 2. -/
  firstKindCount : Nat
  deriving Repr

/-- The `(lhs, rhs)` pair that `simplifySystem` groups `PolyConstraint`s by.
The Haskell key holds the map itself, and `Data.Map` compares maps as ascending
lists; here the key is that list, so that equal keys are equal terms. -/
abbrev ConstraintKey := List (Var × SimplexNum) × SimplexNum

/-! The order on `ConstraintKey`. The instances are `scoped`: only code that
opens `Linear.Simplex` sees an `Ord Rat` from this library. -/

scoped instance : Ord Rat := ⟨fun a b => compareOfLessAndEq a b⟩
scoped instance : Ord (Var × SimplexNum) := lexOrd
scoped instance : Ord ConstraintKey := lexOrd

example : Std.TransCmp (compare : ConstraintKey → ConstraintKey → Ordering) := inferInstance
example : Std.LawfulEqCmp (compare : ConstraintKey → ConstraintKey → Ordering) := inferInstance

def constraintKey (constraint : PolyConstraint) : ConstraintKey :=
  (constraint.lhs.toList, constraint.rhs)

def constraintKind : PolyConstraint → RelationKind
  | .leq _ _ => .relationLeq
  | .geq _ _ => .relationGeq
  | .eq _ _ => .relationEq

/-- The summary of a key carried by a single constraint with the given relation. -/
def singleRelationSummary (kind : RelationKind) : RelationSummary :=
  { firstKind := kind, otherKindPresent := false, firstKindCount := 1 }

/-- Add another constraint carrying the same key to the key's summary, keeping
the relation of the constraint that was seen first. -/
def mergeRelationSummary (new older : RelationSummary) : RelationSummary :=
  { firstKind := older.firstKind
    otherKindPresent := older.otherKindPresent || new.firstKind != older.firstKind
    firstKindCount :=
      if new.firstKind == older.firstKind
        then min 2 (older.firstKindCount + 1)
        else older.firstKindCount }

/-- `M.fromListWith mergeRelationSummary` over the constraints, left to right. -/
def simplifySystem.summaries (constraints : List PolyConstraint) :
    Std.TreeMap ConstraintKey RelationSummary :=
  constraints.foldl
    (fun acc constraint =>
      insertWith mergeRelationSummary (constraintKey constraint)
        (singleRelationSummary (constraintKind constraint)) acc)
    ∅

/-- The first constraint of a key becomes an `eq` when the group holds another
relation as well, and is otherwise kept as it is. -/
def simplifySystem.firstOccurrence (summary : RelationSummary) (constraint : PolyConstraint) :
    PolyConstraint :=
  if summary.otherKindPresent || summary.firstKind == .relationEq
    then .eq constraint.lhs constraint.rhs
    else constraint

/-- A second constraint of the key's first relation survives when the reduction
absorbed a constraint of another relation. -/
def simplifySystem.repeatsFirstKind (summary : RelationSummary) : Bool :=
  summary.otherKindPresent && summary.firstKind != .relationEq && summary.firstKindCount > 1

def simplifySystem.emitted (summary : RelationSummary) (seenFirstKind : Nat)
    (constraint : PolyConstraint) : List PolyConstraint :=
  if constraintKind constraint != summary.firstKind then []
  else if seenFirstKind == 0 then [simplifySystem.firstOccurrence summary constraint]
  else if seenFirstKind == 1 && simplifySystem.repeatsFirstKind summary then [constraint]
  else []

/-- Emit a constraint only where the reduction keeps one. The accumulator counts
how many constraints of each key's first relation have been emitted so far. -/
def simplifySystem.emitAtKey (summaries : Std.TreeMap ConstraintKey RelationSummary)
    (seen : Std.TreeMap ConstraintKey Nat) (constraint : PolyConstraint) :
    Std.TreeMap ConstraintKey Nat × List PolyConstraint :=
  let key := constraintKey constraint
  let summary := summaries.getD key (singleRelationSummary (constraintKind constraint))
  let seenFirstKind := seen.getD key 0
  let seen' :=
    if constraintKind constraint == summary.firstKind
      then seen.insert key (seenFirstKind + 1)
      else seen
  (seen', simplifySystem.emitted summary seenFirstKind constraint)

/-- Simplifies a system of `PolyConstraint`s by grouping the constraints that
share a `(lhs, rhs)` key and reducing each group.

For each key, let `k` be the relation of the first constraint that carries it.
The group reduces to one `eq lhs rhs` when the group holds a constraint of
another relation as well or `k` is `eq` already, and to the single relation `k`
otherwise.

One corner is not fully reduced: `[leq l r, geq l r, leq l r]` is
`[eq l r, leq l r]` and not `[eq l r]`.

Every surviving constraint is emitted at the position of the constraint it is
derived from, so the first-occurrence order of the input is kept. -/
def simplifySystem (constraints : List PolyConstraint) : List PolyConstraint :=
  (mapAccumL (simplifySystem.emitAtKey (simplifySystem.summaries constraints)) ∅ constraints).2.flatten

/-- Converts a `Tableau` to a `Dict` by isolating the basic variable on the
left-hand side. A row whose left-hand side does not hold its basic variable is
read as having coefficient 1 there. A row whose basic variable has coefficient
0 becomes a row of zeros here (in Lean `c / 0 = 0`), where the Haskell throws. -/
def tableauInDictionaryForm (t : Tableau) : Dict :=
  t.map (fun basicVar row =>
    let basicVarCoeff := (row.lhs[basicVar]?).getD 1
    { varMapSum := (row.lhs.erase basicVar).map (fun _ c => (-c) / basicVarCoeff)
      constant := row.rhs / basicVarCoeff })

/-- `M.unionWith (+)`: combines two `VarLitMapSum`s by summing values with
matching keys. -/
def combineVarLitMapSums (a b : VarLitMapSum) : VarLitMapSum :=
  b.foldl (fun acc k v => acc.alter k (fun | none => some v | some old => some (old + v))) a

/-- `M.unionsWith (+)`: sums coefficient maps, treating an empty list as the
zero expression. -/
def foldVarLitMap (ms : List VarLitMap) : VarLitMap := ms.foldl combineVarLitMapSums ∅

end Linear.Simplex
