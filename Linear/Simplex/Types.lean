import Std.Data.TreeMap

/-!
# Types

Mirrors `Linear.Simplex.Types` of the Haskell `simplex-method` library.
Haskell constructors `LEQ`/`GEQ`/`EQ`, `Max`/`Min` and so on keep their names,
in lower camel case.
-/

namespace Linear.Simplex

/-- Variable identifier. -/
abbrev Var := Int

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
