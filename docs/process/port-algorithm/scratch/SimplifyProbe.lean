-- Types.lean inlined (Var := Nat) so the probe needs no build output.
import Std.Data.TreeMap

/-!
# Types

Mirrors `Linear.Simplex.Types` of the Haskell `simplex-method` library.
Haskell constructors `LEQ`/`GEQ`/`EQ`, `Max`/`Min` and so on keep their names,
in lower camel case.
-/

namespace Linear.Simplex

/-- Variable identifier. -/
abbrev Var := Nat

/-- Numeric type used in this library. -/
abbrev SimplexNum := Rat

/-- Mapping from variable id to its numeric value/coefficient. -/
abbrev VarLitMap := Std.TreeMap Var SimplexNum

/-- A linear expression: the sum of `coefficient * variable` over the entries. -/
abbrev VarLitMapSum := VarLitMap

/-- A constraint `lhs ≤ rhs`, `lhs ≥ rhs` or `lhs = rhs`. -/
inductive PolyConstraint where
  | leq (lhs : VarLitMapSum) (rhs : SimplexNum)
  | geq (lhs : VarLitMapSum) (rhs : SimplexNum)
  | eq (lhs : VarLitMapSum) (rhs : SimplexNum)
  deriving Repr

def PolyConstraint.lhs : PolyConstraint → VarLitMapSum
  | .leq l _ | .geq l _ | .eq l _ => l

def PolyConstraint.rhs : PolyConstraint → SimplexNum
  | .leq _ r | .geq _ r | .eq _ r => r

/-- An objective: maximise or minimise a linear expression. -/
inductive ObjectiveFunction where
  | max (objective : VarLitMapSum)
  | min (objective : VarLitMapSum)
  deriving Repr

def ObjectiveFunction.objective : ObjectiveFunction → VarLitMapSum
  | .max o | .min o => o

/-- Value for `Tableau`. `lhs = rhs`. -/
structure TableauRow where
  lhs : VarLitMapSum
  rhs : SimplexNum
  deriving Repr

/-- A simplex tableau of equations, keyed by basic variable. -/
abbrev Tableau := Std.TreeMap Var TableauRow

/-- Value for `Dict`: `basicVar = constant + varMapSum`. -/
structure DictValue where
  varMapSum : VarLitMapSum
  constant : SimplexNum
  deriving Repr

/-- A simplex dictionary, keyed by basic variable. -/
abbrev Dict := Std.TreeMap Var DictValue

/-- A feasible system, typically produced by phase one. -/
structure FeasibleSystem where
  dict : Dict
  slackVars : List Var
  artificialVars : List Var
  objectiveVar : Var
  deriving Repr

/-- The outcome of optimising a single objective function. -/
inductive OptimisationOutcome where
  | optimal (varValMap : VarLitMap)
  | unbounded
  deriving Repr

/-- Result for a single objective function. -/
structure ObjectiveResult where
  objectiveFunction : ObjectiveFunction
  outcome : OptimisationOutcome
  deriving Repr

/-- Complete result of the two-phase simplex method. -/
structure SimplexResult where
  /-- The feasible system (`none` if infeasible). -/
  feasibleSystem : Option FeasibleSystem
  /-- Results for each objective (empty if infeasible). -/
  objectiveResults : List ObjectiveResult
  deriving Repr

/-- A variable's bounds. `none` means no bound on that side. -/
structure VarDomain where
  lowerBound : Option SimplexNum
  upperBound : Option SimplexNum
  deriving Repr

def unbounded : VarDomain := ⟨none, none⟩
def nonNegative : VarDomain := ⟨some 0, none⟩
def lowerBoundOnly (l : SimplexNum) : VarDomain := ⟨some l, none⟩
def upperBoundOnly (u : SimplexNum) : VarDomain := ⟨none, some u⟩
def boundedRange (l u : SimplexNum) : VarDomain := ⟨some l, some u⟩

/-- Map from variables to their domains. Variables not in the map are unbounded. -/
structure VarDomainMap where
  unVarDomainMap : Std.TreeMap Var VarDomain
  deriving Repr

/-- Transformations applied to variables so that every variable is non-negative. -/
inductive VarTransform where
  /-- `var ≤ bound`, added as a `leq` constraint. -/
  | addUpperBound (var : Var) (bound : SimplexNum)
  /-- `originalVar = shiftedVar + shiftBy`. -/
  | shift (originalVar shiftedVar : Var) (shiftBy : SimplexNum)
  /-- `originalVar = posVar - negVar`. -/
  | split (originalVar posVar negVar : Var)
  /-- `var = value`. -/
  | fix (var : Var) (value : SimplexNum)
  deriving Repr

end Linear.Simplex

/-! Probe: two ways to port `simplifySystem`'s `Map (VarLitMapSum, SimplexNum) _`. -/
namespace Probe
open Linear.Simplex Std

/-- `Data.Map`'s `Eq`/`Ord` compare `toAscList`, so the key is the ascending list. -/
abbrev ConstraintKey := List (Var × SimplexNum) × SimplexNum
#synth DecidableEq ConstraintKey

-- Option A (the plan): TreeMap keyed through an order. Needs Ord Rat and Ord on pairs first.
instance : Ord Rat := ⟨fun a b => compareOfLessAndEq a b⟩
instance : Ord (Var × SimplexNum) := lexOrd
instance : Ord ConstraintKey := lexOrd
#eval compare (([(1, (2:Rat))], (3:Rat)) : ConstraintKey) ([(1, 2)], 3)
-- Are the lawfulness classes TreeMap lemmas need found automatically?
#synth Std.TransOrd Rat
#synth Std.LawfulEqOrd Rat
#synth Std.TransOrd (Var × SimplexNum)
#synth Std.TransOrd ConstraintKey
#synth Std.LawfulEqOrd ConstraintKey

-- Option B: association list keyed by decidable equality; no order at all.
inductive RelationKind where | leq | geq | eq deriving DecidableEq, Repr
structure RelationSummary where
  firstKind : RelationKind
  otherKindPresent : Bool
  firstKindCount : Nat
def constraintKey (c : PolyConstraint) : ConstraintKey := (c.lhs.toList, c.rhs)
def constraintKind : PolyConstraint → RelationKind
  | .leq .. => .leq | .geq .. => .geq | .eq .. => .eq
def singleRelationSummary (k : RelationKind) : RelationSummary := ⟨k, false, 1⟩
def mergeRelationSummary (new older : RelationSummary) : RelationSummary :=
  { firstKind := older.firstKind
    otherKindPresent := older.otherKindPresent || new.firstKind != older.firstKind
    firstKindCount := if new.firstKind = older.firstKind then min 2 (older.firstKindCount + 1) else older.firstKindCount }
/-- `Map.insertWith f k new` on an association list (`f new old`). -/
def assocInsertWith [DecidableEq κ] (f : β → β → β) (k : κ) (new : β) : List (κ × β) → List (κ × β)
  | [] => [(k, new)]
  | (k', old) :: rest => if k = k' then (k', f new old) :: rest else (k', old) :: assocInsertWith f k new rest
def assocLookup [DecidableEq κ] (k : κ) : List (κ × β) → Option β
  | [] => none
  | (k', v) :: rest => if k = k' then some v else assocLookup k rest
def mapAccumL (f : σ → α → σ × β) (s : σ) : List α → σ × List β
  | [] => (s, [])
  | x :: xs => let (s', y) := f s x; let (s'', ys) := mapAccumL f s' xs; (s'', y :: ys)
def firstOccurrence (summary : RelationSummary) (c : PolyConstraint) : PolyConstraint :=
  if summary.otherKindPresent || summary.firstKind = .eq then .eq c.lhs c.rhs else c
def repeatsFirstKind (s : RelationSummary) : Bool := s.otherKindPresent && s.firstKind != .eq && s.firstKindCount > 1
def emitted (summary : RelationSummary) (seenFirstKind : Nat) (c : PolyConstraint) : List PolyConstraint :=
  if constraintKind c ≠ summary.firstKind then []
  else if seenFirstKind = 0 then [firstOccurrence summary c]
  else if seenFirstKind = 1 && repeatsFirstKind summary then [c]
  else []
def summaries (cs : List PolyConstraint) : List (ConstraintKey × RelationSummary) :=
  cs.foldl (fun acc c => assocInsertWith mergeRelationSummary (constraintKey c) (singleRelationSummary (constraintKind c)) acc) []
def emitAtKey (sums : List (ConstraintKey × RelationSummary)) (seen : List (ConstraintKey × Nat)) (c : PolyConstraint) :
    List (ConstraintKey × Nat) × List PolyConstraint :=
  let key := constraintKey c
  let summary := (assocLookup key sums).getD (singleRelationSummary (constraintKind c))
  let seenFirstKind := (assocLookup key seen).getD 0
  let seen' := if constraintKind c = summary.firstKind then assocInsertWith (fun new _ => new) key (seenFirstKind + 1) seen else seen
  (seen', emitted summary seenFirstKind c)
def simplifySystem (cs : List PolyConstraint) : List PolyConstraint :=
  (mapAccumL (emitAtKey (summaries cs)) [] cs).2.flatten

def vm (l : List (Var × SimplexNum)) : VarLitMapSum := TreeMap.ofList l
deriving instance BEq for PolyConstraint
def l := vm [(1, 1), (2, 3)]
-- the documented corner: [LEQ l r, GEQ l r, LEQ l r] ==> [EQ l r, LEQ l r]
#guard simplifySystem [.leq l 5, .geq l 5, .leq l 5] == [.eq l 5, .leq l 5]
#guard simplifySystem [.leq l 5, .leq l 5, .leq l 5] == [.leq l 5]
#guard simplifySystem [.geq l 5, .leq (vm [(2, 3), (1, 1)]) 5] == [.eq l 5]
#guard simplifySystem [.leq l 5, .leq l 6, .eq l 6] == [.leq l 5, .eq l 6]
#print axioms simplifySystem
end Probe
