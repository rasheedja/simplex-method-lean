-- Types.lean inlined (with Var := Nat as the plan's rule 2 prescribes) so the probe needs no build output.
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
/-! Probe: how `Except` definitions written under the plan's rules unfold, and
whether fuel recursion is structural. Types are inlined above. -/
open Std
namespace Probe
open Linear.Simplex

inductive SolverError where
  | outOfFuel
  | impossible (message : String)
  deriving Repr, DecidableEq

-- (a) a `pivot`-shaped function: two lookups that `error`, pure body.
def pivotCore (leaving entering : Var) (row : DictValue) (coeff : SimplexNum) (dict : Dict) : Dict :=
  (dict.erase leaving).insert entering ⟨(row.varMapSum.erase entering).map fun _ c => c / (-coeff), row.constant / (-coeff)⟩

def pivot (leaving entering : Var) (dict : Dict) : Except SolverError Dict :=
  match dict.get? leaving with
  | none => throw (.impossible "pivot: Basic variable not found in Dict")
  | some row =>
    match row.varMapSum.get? entering with
    | none => throw (.impossible "pivot: non basic variable not found in basic row")
    | some coeff => pure (pivotCore leaving entering row coeff dict)

-- do-notation version with `unless` in the middle, as rule 4 would produce for line 187 of TwoPhase.hs
def checkDo (c : SimplexNum) : Except SolverError (Option Nat) := do
  unless c < 0 do
    throw (.impossible "positive")
  pure none

def checkPlain (c : SimplexNum) : Except SolverError (Option Nat) :=
  if c < 0 then pure none else throw (.impossible "positive")

set_option pp.proofs false in
#print checkDo
#print checkPlain

-- (b) fold of pivot, as in removeArtificialBasics
def removeBasic (dict : Dict) (a : Var) : Except SolverError Dict :=
  match dict.get? a with
  | none => pure dict
  | some row =>
    if row.constant ≠ 0 then throw (.impossible "nonzero") else
    match (row.varMapSum.filter fun _ c => c ≠ 0).minKey? with
    | none => pure (dict.erase a)
    | some e => pivot a e dict

def removeAll (dict : Dict) (as : List Var) : Except SolverError Dict := as.foldlM removeBasic dict

-- the unfolding lemmas a proof would start from: do they hold by `rfl`/`simp`?
example (d : Dict) : removeAll d [] = .ok d := rfl
example (d : Dict) (a : Var) (as : List Var) :
    removeAll d (a :: as) = removeBasic d a >>= fun d' => removeAll d' as := by
  simp [removeAll, List.foldlM_cons]
example (l e : Var) (d d' : Dict) (h : pivot l e d = .ok d') :
    ∃ row coeff, d.get? l = some row ∧ row.varMapSum.get? e = some coeff ∧ d' = pivotCore l e row coeff d := by
  unfold pivot at h
  split at h
  · cases h
  · rename_i row hrow
    split at h
    · cases h
    · rename_i coeff hcoeff
      refine ⟨row, coeff, hrow, hcoeff, ?_⟩
      cases h; rfl

-- (c) fuel: structural recursion, `match fuel` first.
def loop (step : Dict → Option Dict) : Nat → Dict → Except SolverError (Option Dict)
  | 0, _ => throw .outOfFuel
  | fuel + 1, d =>
    match step d with
    | none => pure (some d)
    | some d' => loop step fuel d'

#print axioms loop
example (step) (d : Dict) : loop step 0 d = .error .outOfFuel := rfl
example (step) (d : Dict) (n : Nat) (h : step d = none) : loop step (n+1) d = .ok (some d) := by
  simp [loop, h]; rfl

-- (d) lexicographic minimum of (ratio, var) pairs without an `Ord` on pairs
def ratioLt (a b : SimplexNum × Var) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
def minimumBy (lt : α → α → Bool) : List α → Option α
  | [] => none
  | x :: xs => some (xs.foldl (fun best y => if lt y best then y else best) x)
#eval minimumBy ratioLt [((3:Rat)/2, (5:Var)), (1, 7), (1, 4), (2, 1)]

-- (e) deriving BEq for result types in a test file
deriving instance BEq for DictValue, FeasibleSystem, PolyConstraint, ObjectiveFunction, OptimisationOutcome, ObjectiveResult, SimplexResult, VarTransform, TableauRow
#eval (SimplexResult.mk none []) == (SimplexResult.mk none [])
deriving instance DecidableEq for VarTransform
end Probe
