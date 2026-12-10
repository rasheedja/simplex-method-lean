import Linear

/-!
Plan review round 1 (proof/pivot), point 2: `d.Sat x` is found by dot notation only when the
term's type is written `Dict`. The solver's `dict.insert _ _` (`TwoPhase.lean:332`, `:441`),
`dict.erase _` (`:192`) and `dict.map _` (`:204`) have type `TreeMap Var DictValue compare`.

    nix develop -c lake env lean docs/process/proof-pivot/scratch/Notation.lean

Expected: no errors; three `#check_failure` messages ("does not contain `Std.TreeMap.Sat`").
-/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Linear.Simplex
open Std
def DictValue.value (row : DictValue) (x : Assignment) : SimplexNum :=
  row.constant + evalLinear row.varMapSum x
def Dict.Sat (dict : Dict) (x : Assignment) : Prop :=
  ∀ var row, dict[var]? = some row → x var = row.value x

-- a `Dict`-typed term: fine
example (d : Dict) (x : Assignment) : Prop := d.Sat x
example (l e : Var) (d : Dict) (p : DictValue) (x : Assignment) : Prop :=
  (pivot.updatedRows l e d p).Sat x
-- the result of a `TreeMap` operation
#check_failure fun (d : Dict) (v : Var) (row : DictValue) (x : Assignment) => (d.insert v row).Sat x
#check_failure fun (d : Dict) (v : Var) (x : Assignment) => (d.erase v).Sat x
example (d : Dict) (v : Var) (row : DictValue) (x : Assignment) : Prop := Dict.Sat (d.insert v row) x
#check_failure fun (d : Dict) (v : Var) (row : DictValue) (x : Assignment) =>
  (d.insert v row : Dict).Sat x
example (fs : FeasibleSystem) (x : Assignment) : Prop := fs.dict.Sat x
end Linear.Simplex
