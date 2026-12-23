import Linear.Simplex.Util

/-!
# Test support

Shared by every test file. Test-only: nothing here is part of the library.

* `BEq` instances, so that `#guard` can compare results. They are derived once,
  here; deriving one again in a test file fails as soon as `Test.lean` imports
  both files. `Std.TreeMap`'s own `BEq` is extensional, so maps built in
  different insertion orders compare equal.
* Literal helpers. `Std.TreeMap.ofList [(3, 1)]` against an expected
  `Std.TreeMap Nat Rat` elaborates the literals as `Nat` and fails; the helpers
  fix the entry type first.
-/

namespace Linear.Simplex

deriving instance BEq for
  PolyConstraint, ObjectiveFunction, TableauRow, DictValue, FeasibleSystem,
  OptimisationOutcome, ObjectiveResult, VarDomain, VarDomainMap, VarTransform,
  SimplexResult, FurtherObjectiveError, SolverError, RelationSummary

end Linear.Simplex

deriving instance BEq for Except

namespace Linear.Simplex.Test

/-- `M.fromList` at a `Var` key: the last entry for a key wins. -/
def mapOf (entries : List (Var × β)) : Std.TreeMap Var β := Std.TreeMap.ofList entries

/-- A `VarLitMap` (or `VarLitMapSum`) literal. -/
def varLitMap (entries : List (Var × SimplexNum)) : VarLitMap := mapOf entries

/-- A `Dict` literal. -/
def dict (entries : List (Var × DictValue)) : Dict := mapOf entries

/-- A `Tableau` literal. -/
def tableau (entries : List (Var × TableauRow)) : Tableau := mapOf entries

/-- A `VarDomainMap` literal. -/
def varDomainMap (entries : List (Var × VarDomain)) : VarDomainMap := ⟨mapOf entries⟩

/-- `Set.fromList` at `Var`. -/
def varSet (vars : List Var) : Std.TreeSet Var := Std.TreeSet.ofList vars

end Linear.Simplex.Test
