-- Round 2 probe. Types.lean inlined (Var := Nat) so no build output is needed.
import Std.Data.TreeMap
import Std.Data.TreeSet  -- Types.lean imports only TreeMap; Util.lean needs this too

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

/-! Round 2 probe: (1) the shared definitions of plan revision 2, copied verbatim;
(2) `scoped` Ord instances: lawfulness, and no leak outside the namespace;
(3) what `Test/Support.lean` needs to `#guard` on `Except` values; (4) rule 10's `solve`. -/
namespace Linear.Simplex

inductive SolverError where
  | outOfFuel
  | impossible (message : String)

-- (1) verbatim from plan.md revision 2, "Shared definitions"
def insertWith {α β} {cmp : α → α → Ordering} (f : β → β → β) (k : α) (new : β)
    (m : Std.TreeMap α β cmp) : Std.TreeMap α β cmp :=
  m.alter k (fun | none => some new | some old => some (f new old))

def combineVarLitMapSums (a b : VarLitMapSum) : VarLitMapSum :=
  b.foldl (fun acc k v => acc.alter k (fun | none => some v | some old => some (old + v))) a

def foldVarLitMap (ms : List VarLitMap) : VarLitMap := ms.foldl combineVarLitMapSums ∅

def withoutKeys  (m : Std.TreeMap α β cmp) (ks : Std.TreeSet α cmp) := m.filter (fun k _ => !ks.contains k)
def restrictKeys (m : Std.TreeMap α β cmp) (ks : Std.TreeSet α cmp) := m.filter (fun k _ => ks.contains k)

-- (2) scoped instances, as the plan's `simplifySystem` section asks
abbrev ConstraintKey := List (Var × SimplexNum) × SimplexNum
scoped instance : Ord Rat := ⟨fun a b => compareOfLessAndEq a b⟩
scoped instance : Ord (Var × SimplexNum) := lexOrd
scoped instance : Ord ConstraintKey := lexOrd
example : Std.TransCmp (compare : ConstraintKey → ConstraintKey → Ordering) := inferInstance
example : Std.LawfulEqCmp (compare : ConstraintKey → ConstraintKey → Ordering) := inferInstance

/-- Stand-in for a definition whose *type* mentions the scoped order. -/
def summaries (keys : List ConstraintKey) : Std.TreeMap ConstraintKey Nat :=
  keys.foldl (fun acc k => insertWith (fun new old => new + old) k 1 acc) ∅

-- (4) rule 10
abbrev Solver := VarDomainMap → List ObjectiveFunction → List PolyConstraint → Option SimplexResult
def twoPhaseSimplexStub (_fuel : Nat) (_ : VarDomainMap) (_ : List ObjectiveFunction)
    (_ : List PolyConstraint) : Except SolverError SimplexResult := throw .outOfFuel
def solve (fuel : Nat) : Solver := fun domainMap objs constraints =>
  (twoPhaseSimplexStub fuel domainMap objs constraints).toOption
end Linear.Simplex

-- Outside the namespace, as a downstream user who has not opened it:
section Downstream
#synth Ord Rat                                  -- expected: fails (no leak)
#eval (Linear.Simplex.summaries [([(1, 2)], 3), ([(1, 2)], 3), ([], 0)]).toList   -- still runs
-- a proof file must be able to use TreeMap lemmas at this key without opening anything:
example (ks : List Linear.Simplex.ConstraintKey) (k : Linear.Simplex.ConstraintKey) :
    ((Linear.Simplex.summaries ks).insert k 7)[k]? = some 7 := by simp
end Downstream

section ProofFile
open Linear.Simplex
#synth Ord Rat                                  -- expected: found once the namespace is open
example (ks : List ConstraintKey) (k : ConstraintKey) : ((summaries ks).insert k 7)[k]? = some 7 := by simp
end ProofFile

-- (3) Test/Support.lean: can `#guard` compare `Except SolverError _` results?
section TestSupport
open Linear.Simplex
#synth BEq (Except SolverError Nat)             -- is there a core instance?
deriving instance BEq for SolverError
deriving instance BEq for Except
#guard (throw .outOfFuel : Except SolverError Nat) == .error .outOfFuel
#guard (pure 3 : Except SolverError Nat) == .ok 3
end TestSupport
