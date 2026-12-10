import Linear

/-!
Plan review round 1 (proof/pivot), point 2: the plan's four definitions copied
character for character from `plan.md:17-36`.

    nix develop -c lake env lean docs/process/proof-pivot/scratch/Verbatim.lean

Expected: ONE error, at `Dict.WellFormed` ("Type of row is not known"). The
other three elaborate.
-/

set_option autoImplicit false

namespace Linear.Simplex

/-- The right-hand side of a row at `x`: `constant + varMapSum(x)`. -/
def DictValue.value (row : DictValue) (x : Assignment) : SimplexNum :=
  row.constant + evalLinear row.varMapSum x

/-- `x` satisfies every equation `basicVar = row` of the dictionary. -/
def Dict.Sat (dict : Dict) (x : Assignment) : Prop :=
  ∀ var row, dict[var]? = some row → x var = row.value x

/-- No basic variable has a nonzero coefficient in any row. -/
def Dict.WellFormed (dict : Dict) : Prop :=
  ∀ var row, dict[var]? = some row → ∀ basic, basic ∈ dict → coeff row.varMapSum basic = 0

/-- Extend a choice of values for the non-basic variables to all variables by
reading each basic variable off its row. -/
def Dict.extend (dict : Dict) (y : Assignment) : Assignment :=
  fun var => match dict[var]? with
    | some row => row.value y
    | none => y var

end Linear.Simplex
