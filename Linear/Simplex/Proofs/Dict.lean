import Linear.Simplex.Proofs.LinearExpr

/-!
# Dictionaries: what one means

A `Dict` maps each basic variable to a row `constant + varMapSum`, and stands
for the system of equations `basicVar = constant + varMapSum`, one per row.
This file gives that reading a definition and proves what follows from it
without looking at the solver. `Proofs/Pivot.lean` then proves that `pivot`
does not change the solutions.

## The definitions

* `DictValue.value row x`: the right-hand side of a row at the assignment `x`.
* `Dict.Sat d x`: `x` satisfies every equation of `d`.
* `Dict.WellFormed d`: no basic variable has a nonzero coefficient in any row.
* `Dict.extend d y`: the assignment that agrees with `y` on the non-basic
  variables and reads each basic variable off its row.

These four appear in the statements of the later theorems (optimality,
unboundedness, phase one, termination), so they are part of what a reader of
those theorems has to trust. `Dict.WellFormedKeys` is a fifth, used only to
record that the solver maintains more than `WellFormed` asks.

## Design decisions

* **Coefficients, not keys.** `WellFormed` says the coefficient of a basic
  variable is 0, not that the variable is absent from the row. The solver in
  fact maintains the stronger key-based property `WellFormedKeys` (`pivot`
  erases the entering variable from every row it touches), but every consumer
  reads coefficients, and the coefficient form is what `evalLinear_congr`
  takes. Rows may still hold zero coefficients at non-basic variables.
  `Dict.WellFormedKeys.wellFormed` goes from the key form to the coefficient
  form.
* **All assignments.** `Sat` has no sign condition. Feasibility
  (non-negativity) is a later, separate predicate: Bland's termination
  argument evaluates the equations at points that are not feasible.
* **The objective row is an ordinary row.** Nothing here mentions an objective
  variable.

## Contents

* `DictValue.value`: at the zero assignment, along a direction, under a change
  at one variable, under a change of assignment (`value_congr`), and its sign
  against the row's constant (`value_le_constant`, `constant_le_value`).
* `Dict.WellFormed`: what it says about the row's own variable and about a
  variable with a nonzero coefficient; `Dict.WellFormedKeys`.
* `Dict.extend`: its two defining equations; under `WellFormed` it is a
  solution, and it is the only solution with the given non-basic values
  (`sat_iff_eq_extend`, `eq_of_sat_of_agree`).
* The basic solution `d.extend (fun _ => 0)` and the points on the ray of one
  non-basic variable.
* A `WellFormed` dictionary is determined by its basis and its solutions
  (`extend_eq_of_sat_iff`, `row_eq_of_sat_iff`).
* `Sat` and `WellFormed` under `insert` and `erase`: the rows of the new
  dictionary (`getElem?_insert_eq_some_iff`, `getElem?_erase_eq_some_iff`),
  its solutions (`sat_insert_iff`, `sat_erase_iff`), when it is still well
  formed, and the solution that a new row at a fresh variable gives
  (`sat_insert_update`).

## Conventions

* **Notation.** `d.Sat x` is found by dot notation only on a term whose type is
  written `Dict`: a variable `d : Dict`, `pivot.updatedRows …`, `fs.dict`. The
  result of a map operation has type `TreeMap Var DictValue compare`, and Lean
  then looks for `Std.TreeMap.Sat`. On such a term write
  `Dict.Sat (d.insert v row) x`. The same holds for `WellFormed`,
  `WellFormedKeys` and `extend`.
* No lemma of this file is `@[simp]`: each either has a hypothesis or rewrites
  an assignment, and is used by name.
* An argument that a hypothesis determines is implicit, as in
  `coeff_of_getElem?_eq_some`.
* Arithmetic on `Rat` is closed by `grind` or by a named `Rat.*` lemma, as in
  `Proofs/LinearExpr.lean`.
-/

namespace Linear.Simplex

set_option autoImplicit false

open Std

/-! ## The definitions -/

/-- The right-hand side of a row at `x`: `constant + varMapSum(x)`. -/
def DictValue.value (row : DictValue) (x : Assignment) : SimplexNum :=
  row.constant + evalLinear row.varMapSum x

/-- `x` satisfies every equation `basicVar = row` of the dictionary. -/
def Dict.Sat (dict : Dict) (x : Assignment) : Prop :=
  ∀ (var : Var) (row : DictValue), dict[var]? = some row → x var = row.value x

/-- No basic variable has a nonzero coefficient in any row. -/
def Dict.WellFormed (dict : Dict) : Prop :=
  ∀ (var : Var) (row : DictValue), dict[var]? = some row →
    ∀ basic, basic ∈ dict → coeff row.varMapSum basic = 0

/-- Extend a choice of values for the non-basic variables to all variables by
reading each basic variable off its row. -/
def Dict.extend (dict : Dict) (y : Assignment) : Assignment :=
  fun var => match dict[var]? with
    | some row => row.value y
    | none => y var

/-- No basic variable is a key of any row. This is the key-based form of
`Dict.WellFormed`, and the stronger of the two (`Dict.WellFormedKeys.wellFormed`).
`pivot` preserves it (`pivot_wellFormedKeys`), but no theorem about solutions
needs more than `WellFormed`. -/
def Dict.WellFormedKeys (dict : Dict) : Prop :=
  ∀ (var : Var) (row : DictValue), dict[var]? = some row →
    ∀ basic, basic ∈ dict → basic ∉ row.varMapSum

/-! ## `DictValue.value`

The value of a row is the row's constant plus the value of its expression, so
each lemma here is the matching `evalLinear` lemma with the constant carried
along. A later proof should use these rather than unfold `DictValue.value`. -/

section Value

/-- The value of a row depends on the assignment only at the variables with a
nonzero coefficient in the row. -/
theorem DictValue.value_congr (row : DictValue) (x y : Assignment)
    (h : ∀ v, coeff row.varMapSum v ≠ 0 → x v = y v) : row.value x = row.value y := by
  rw [DictValue.value, DictValue.value, evalLinear_congr row.varMapSum x y h]

/-- At the zero assignment a row has the value of its constant. This is why the
basic solution reads the constants. -/
theorem DictValue.value_zero (row : DictValue) : row.value (fun _ => 0) = row.constant := by
  rw [DictValue.value, evalLinear_zero, Rat.add_zero]

/-- The value of a row is affine in the assignment: moving from `x` by `t`
times the direction `w` moves the value by `t` times the value of the row's
expression at `w`. For the ray of the unboundedness proof and for Bland's
identity between two objective rows. -/
theorem DictValue.value_add_mul (row : DictValue) (x w : Assignment) (t : SimplexNum) :
    row.value (fun v => x v + t * w v) = row.value x + t * evalLinear row.varMapSum w := by
  rw [DictValue.value, DictValue.value, evalLinear_add_mul, Rat.add_assoc]

/-- Changing the assignment at one variable `w` changes the value of a row by
the coefficient of `w` times the change. -/
theorem DictValue.value_update (row : DictValue) (x : Assignment) (w : Var) (a : SimplexNum) :
    row.value (fun v => if v = w then a else x v)
      = row.value x + coeff row.varMapSum w * (a - x w) := by
  rw [DictValue.value, DictValue.value, evalLinear_update, Rat.add_assoc]

/-- Changing the assignment at a variable the row does not read (coefficient
0) does not change the value of the row. For setting the objective variable,
which no row reads, to a value of one's choice. -/
theorem DictValue.value_update_of_coeff_eq_zero (row : DictValue) (x : Assignment) (w : Var)
    (a : SimplexNum) (h : coeff row.varMapSum w = 0) :
    row.value (fun v => if v = w then a else x v) = row.value x := by
  rw [DictValue.value_update, h, Rat.zero_mul, Rat.add_zero]

/-- The value of a row along the ray of one variable: at the assignment that is
`t` at `e` and 0 elsewhere, it is the constant plus `t` times the coefficient
of `e`. With `t = 0` this is `DictValue.value_zero`. -/
theorem DictValue.value_single (row : DictValue) (e : Var) (t : SimplexNum) :
    row.value (fun v => if v = e then t else 0) = row.constant + coeff row.varMapSum e * t := by
  rw [DictValue.value_update row (fun _ => 0) e t, DictValue.value_zero]
  grind

/-- A row's value is at most its constant when every term of the row is
non-positive. With "no positive objective coefficient" this is the optimality
bound. -/
theorem DictValue.value_le_constant (row : DictValue) (x : Assignment)
    (h : ∀ v, coeff row.varMapSum v * x v ≤ 0) : row.value x ≤ row.constant := by
  have hle := evalLinear_nonpos row.varMapSum x h
  rw [DictValue.value]
  grind

/-- A row's value is at least its constant when every term of the row is
non-negative. -/
theorem DictValue.constant_le_value (row : DictValue) (x : Assignment)
    (h : ∀ v, 0 ≤ coeff row.varMapSum v * x v) : row.constant ≤ row.value x := by
  have hle := evalLinear_nonneg row.varMapSum x h
  rw [DictValue.value]
  grind

end Value

/-! ## `Dict.WellFormed` and `Dict.WellFormedKeys` -/

section WellFormed

variable {d : Dict}

/-- In a well-formed dictionary a basic variable has coefficient 0 in its own
row. This is the hypothesis `hl` of `pivot_sat_iff`, for the leaving
variable. -/
theorem Dict.WellFormed.coeff_self (hwf : d.WellFormed) {v : Var} {row : DictValue}
    (hrow : d[v]? = some row) : coeff row.varMapSum v = 0 :=
  hwf v row hrow v (mem_of_getElem?_eq_some hrow)

/-- In a well-formed dictionary a variable with a nonzero coefficient in some
row is not basic. -/
theorem Dict.WellFormed.not_mem_of_coeff_ne_zero (hwf : d.WellFormed) {v e : Var}
    {row : DictValue} (hrow : d[v]? = some row) (h : coeff row.varMapSum e ≠ 0) : e ∉ d :=
  fun he => h (hwf v row hrow e he)

/-- The same, from the lookup the solver makes: a variable found in a row with
a nonzero coefficient is not basic. This is the hypothesis `he` of
`pivot_sat_iff`, for the entering variable; the solver never tests it. -/
theorem Dict.WellFormed.not_mem_of_getElem?_eq_some (hwf : d.WellFormed) {l e : Var}
    {row : DictValue} {c : SimplexNum} (hrow : d[l]? = some row)
    (hc : row.varMapSum[e]? = some c) (hc0 : c ≠ 0) : e ∉ d :=
  hwf.not_mem_of_coeff_ne_zero hrow (by rw [coeff_of_getElem?_eq_some hc]; exact hc0)

/-- The key-based invariant implies the coefficient-based one: a variable that
is not a key has coefficient 0. The converse fails, because a row may hold a
basic variable as a key with coefficient 0. -/
theorem Dict.WellFormedKeys.wellFormed (h : d.WellFormedKeys) : d.WellFormed :=
  fun v row hv b hb => coeff_of_not_mem (h v row hv b hb)

end WellFormed

/-! ## `Dict.extend`

`d.extend y` keeps `y` on the non-basic variables and computes each basic
variable from its row at `y`. Under `WellFormed` a row reads only non-basic
variables, so `d.extend y` is a solution of `d`, and every solution arises this
way from its own non-basic values. The solutions of a well-formed dictionary
are therefore parametrised by the values of the non-basic variables. -/

section Extend

/-- `extend` at a basic variable: the value of its row at the given
assignment. -/
theorem Dict.extend_of_getElem?_eq_some (d : Dict) (y : Assignment) {v : Var} {row : DictValue}
    (h : d[v]? = some row) : d.extend y v = row.value y := by
  simp only [Dict.extend, h]

/-- `extend` at a variable whose lookup fails: the given assignment. -/
theorem Dict.extend_of_getElem?_eq_none (d : Dict) (y : Assignment) {v : Var}
    (h : d[v]? = none) : d.extend y v = y v := by
  simp only [Dict.extend, h]

/-- `extend` does not change the non-basic variables. -/
theorem Dict.extend_of_not_mem (d : Dict) (y : Assignment) {v : Var} (hv : v ∉ d) :
    d.extend y v = y v :=
  d.extend_of_getElem?_eq_none y (TreeMap.getElem?_eq_none hv)

/-- In a well-formed dictionary a row only reads non-basic variables, so its
value at `d.extend y` is its value at `y`. -/
theorem Dict.value_extend {d : Dict} (hwf : d.WellFormed) (y : Assignment) {v : Var}
    {row : DictValue} (h : d[v]? = some row) : row.value (d.extend y) = row.value y :=
  row.value_congr (d.extend y) y fun _ hw =>
    d.extend_of_not_mem y (hwf.not_mem_of_coeff_ne_zero h hw)

/-- `d.extend y` is a solution of a well-formed dictionary, for every choice
`y` of the non-basic values. `WellFormed` is needed: the dictionary
`x0 = x0 + 1` has no solution at all. -/
theorem Dict.sat_extend {d : Dict} (hwf : d.WellFormed) (y : Assignment) :
    d.Sat (d.extend y) := by
  intro v row h
  rw [Dict.value_extend hwf y h, d.extend_of_getElem?_eq_some y h]

/-- A solution is its own extension. No `WellFormed` is needed. -/
theorem Dict.extend_eq_self_of_sat {d : Dict} {x : Assignment} (hs : d.Sat x) :
    d.extend x = x := by
  funext v
  cases h : d[v]? with
  | none => exact d.extend_of_getElem?_eq_none x h
  | some row =>
    rw [d.extend_of_getElem?_eq_some x h]
    exact (hs v row h).symm

/-- The solutions of a well-formed dictionary are exactly the fixed points of
`extend`. -/
theorem Dict.sat_iff_eq_extend {d : Dict} (hwf : d.WellFormed) (x : Assignment) :
    d.Sat x ↔ x = d.extend x :=
  ⟨fun hs => (Dict.extend_eq_self_of_sat hs).symm, fun h => h ▸ Dict.sat_extend hwf x⟩

/-- In a well-formed dictionary `extend` depends on the assignment only at the
non-basic variables. -/
theorem Dict.extend_congr {d : Dict} (hwf : d.WellFormed) (x y : Assignment)
    (h : ∀ v, v ∉ d → x v = y v) : d.extend x = d.extend y := by
  funext v
  cases hv : d[v]? with
  | none =>
    rw [d.extend_of_getElem?_eq_none x hv, d.extend_of_getElem?_eq_none y hv]
    exact h v (not_mem_of_getElem?_eq_none hv)
  | some row =>
    rw [d.extend_of_getElem?_eq_some x hv, d.extend_of_getElem?_eq_some y hv]
    exact row.value_congr x y fun w hw => h w (hwf.not_mem_of_coeff_ne_zero hv hw)

/-- Two solutions of a well-formed dictionary that agree on the non-basic
variables are equal. -/
theorem Dict.eq_of_sat_of_agree {d : Dict} (hwf : d.WellFormed) {x y : Assignment}
    (hx : d.Sat x) (hy : d.Sat y) (h : ∀ v, v ∉ d → x v = y v) : x = y := by
  rw [← Dict.extend_eq_self_of_sat hx, ← Dict.extend_eq_self_of_sat hy]
  exact Dict.extend_congr hwf x y h

end Extend

/-! ## The basic solution and the ray of one variable

The basic solution of a dictionary sets every non-basic variable to 0; it is
`d.extend (fun _ => 0)`. The ray of a non-basic variable `e` sets `e` to `t`
and the other non-basic variables to 0. Neither needs `WellFormed` to compute;
`Dict.sat_extend` is what says they are solutions. -/

section BasicSolution

/-- The basic solution at a basic variable: the constant of its row. -/
theorem Dict.extend_zero_of_getElem?_eq_some (d : Dict) {v : Var} {row : DictValue}
    (h : d[v]? = some row) : d.extend (fun _ => 0) v = row.constant := by
  rw [d.extend_of_getElem?_eq_some _ h, DictValue.value_zero]

/-- The basic solution at a non-basic variable: 0. -/
theorem Dict.extend_zero_of_not_mem (d : Dict) {v : Var} (hv : v ∉ d) :
    d.extend (fun _ => 0) v = 0 :=
  d.extend_of_not_mem _ hv

/-- The basic solution: the row's constant at a basic variable and 0 elsewhere.
The two lemmas before this one are the same statement in a form `rw` can use
when the lookup is known. -/
theorem Dict.extend_zero (d : Dict) (v : Var) :
    d.extend (fun _ => 0) v = match d[v]? with
      | some row => row.constant
      | none => 0 := by
  cases h : d[v]? with
  | none => exact d.extend_of_getElem?_eq_none _ h
  | some row => exact d.extend_zero_of_getElem?_eq_some h

/-- The point on the ray of the variable `e`, at a basic variable: the row's
constant plus `t` times the coefficient of `e` in the row. With
`Dict.sat_extend` this is the ray of the unboundedness proof, apart from the
signs. -/
theorem Dict.extend_single_of_getElem?_eq_some (d : Dict) (e : Var) (t : SimplexNum) {v : Var}
    {row : DictValue} (h : d[v]? = some row) :
    d.extend (fun w => if w = e then t else 0) v = row.constant + coeff row.varMapSum e * t := by
  rw [d.extend_of_getElem?_eq_some _ h, DictValue.value_single]

end BasicSolution

/-! ## A well-formed dictionary is determined by its basis and its solutions

Two well-formed dictionaries with the same basic variables and the same
solutions have the same `extend`, hence the same constants and the same
coefficients row by row. Bland's termination argument compares two
dictionaries of one run this way. -/

section Determined

variable {d₁ d₂ : Dict}

/-- Well-formed dictionaries with the same basis and the same solutions extend
every assignment in the same way. -/
theorem Dict.extend_eq_of_sat_iff (h₁ : d₁.WellFormed) (h₂ : d₂.WellFormed)
    (hkeys : ∀ v, v ∈ d₁ ↔ v ∈ d₂) (hsat : ∀ x, d₁.Sat x ↔ d₂.Sat x) (y : Assignment) :
    d₁.extend y = d₂.extend y :=
  Dict.eq_of_sat_of_agree h₂ ((hsat _).mp (Dict.sat_extend h₁ y)) (Dict.sat_extend h₂ y)
    fun v hv => by
      rw [d₂.extend_of_not_mem y hv, d₁.extend_of_not_mem y (fun h => hv ((hkeys v).mp h))]

/-- The same, row by row: the rows of a basic variable in the two dictionaries
have equal constants and equal coefficients. The rows need not be equal as
maps: a key with coefficient 0 on one side may be absent on the other. So a
termination argument has to count bases, not dictionaries. -/
theorem Dict.row_eq_of_sat_iff (h₁ : d₁.WellFormed) (h₂ : d₂.WellFormed)
    (hkeys : ∀ v, v ∈ d₁ ↔ v ∈ d₂) (hsat : ∀ x, d₁.Sat x ↔ d₂.Sat x)
    {v : Var} {r₁ r₂ : DictValue} (hr₁ : d₁[v]? = some r₁) (hr₂ : d₂[v]? = some r₂) :
    r₁.constant = r₂.constant ∧ ∀ j, coeff r₁.varMapSum j = coeff r₂.varMapSum j := by
  -- the two dictionaries agree at every point of the ray of every variable `j`
  have hray : ∀ (j : Var) (t : SimplexNum),
      r₁.constant + coeff r₁.varMapSum j * t = r₂.constant + coeff r₂.varMapSum j * t := by
    intro j t
    have h := congrFun
      (Dict.extend_eq_of_sat_iff h₁ h₂ hkeys hsat (fun w => if w = j then t else 0)) v
    rw [d₁.extend_single_of_getElem?_eq_some j t hr₁,
      d₂.extend_single_of_getElem?_eq_some j t hr₂] at h
    exact h
  -- `t = 0` gives the constants, and then `t = 1` gives the coefficients
  have hconst : r₁.constant = r₂.constant := by
    have h := hray 0 0
    rw [Rat.mul_zero, Rat.mul_zero, Rat.add_zero, Rat.add_zero] at h
    exact h
  refine ⟨hconst, fun j => ?_⟩
  have h := hray j 1
  rw [Rat.mul_one, Rat.mul_one, hconst] at h
  grind

end Determined

/-! ## `Sat` and `WellFormed` under `insert` and `erase`

Phase one changes a dictionary with the two map operations: it inserts the
objective row under a fresh variable, and it erases the row of an artificial
variable that no longer says anything. The two lookup lemmas say which rows
the new dictionary has; the rest say what that does to the solutions and to
`WellFormed`. A later proof should use these rather than case on
`TreeMap.getElem?_insert` or `TreeMap.getElem?_erase`. -/

section InsertErase

variable {d : Dict} {v w : Var} {row r : DictValue} {x : Assignment}

/-- The rows of `d.erase v` are the rows of `d` at the other variables. -/
theorem Dict.getElem?_erase_eq_some_iff :
    (d.erase v)[w]? = some r ↔ w ≠ v ∧ d[w]? = some r := by
  rw [TreeMap.getElem?_erase]
  by_cases hvw : v = w
  · simp only [compare_eq_iff_eq, hvw, ↓reduceIte, reduceCtorEq, ne_eq, not_true_eq_false,
      false_and]
  · simp only [compare_eq_iff_eq, hvw, ↓reduceIte, ne_eq, Ne.symm hvw, not_false_eq_true,
      true_and]

/-- The rows of `d.insert v row` are `row` at `v` and the rows of `d` at the
other variables. A row that `d` had at `v` is replaced. -/
theorem Dict.getElem?_insert_eq_some_iff :
    (d.insert v row)[w]? = some r ↔ (w = v ∧ r = row) ∨ (w ≠ v ∧ d[w]? = some r) := by
  rw [TreeMap.getElem?_insert]
  by_cases hvw : v = w
  · subst hvw
    simp only [compare_eq_iff_eq, ↓reduceIte, Option.some.injEq, true_and, ne_eq,
      not_true_eq_false, false_and, or_false]
    exact eq_comm
  · simp only [compare_eq_iff_eq, hvw, ↓reduceIte, Ne.symm hvw, false_and, ne_eq,
      not_false_eq_true, true_and, false_or]

/-- The solutions of `d.erase v` satisfy every equation of `d` other than the
one of `v`. -/
theorem Dict.sat_erase_iff (d : Dict) (v : Var) (x : Assignment) :
    Dict.Sat (d.erase v) x ↔
      ∀ (w : Var) (r : DictValue), d[w]? = some r → w ≠ v → x w = r.value x := by
  constructor
  · intro hs w r hw hwv
    exact hs w r (Dict.getElem?_erase_eq_some_iff.mpr ⟨hwv, hw⟩)
  · intro h w r hw
    obtain ⟨hwv, hw⟩ := Dict.getElem?_erase_eq_some_iff.mp hw
    exact h w r hw hwv

/-- The solutions of `d.insert v row` satisfy the new equation `v = row` and
every equation of `d` other than the one of `v`. With `v` the objective
variable this separates the objective row from the rest of a dictionary. -/
theorem Dict.sat_insert_iff (d : Dict) (v : Var) (row : DictValue) (x : Assignment) :
    Dict.Sat (d.insert v row) x ↔ x v = row.value x ∧ Dict.Sat (d.erase v) x := by
  rw [Dict.sat_erase_iff]
  constructor
  · intro hs
    exact ⟨hs v row TreeMap.getElem?_insert_self, fun w r hw hwv =>
      hs w r (Dict.getElem?_insert_eq_some_iff.mpr (Or.inr ⟨hwv, hw⟩))⟩
  · rintro ⟨hv, hs⟩ w r hw
    rcases Dict.getElem?_insert_eq_some_iff.mp hw with ⟨rfl, rfl⟩ | ⟨hwv, hw⟩
    · exact hv
    · exact hs w r hw hwv

/-- Erasing a row loses no solution. The converse fails: the erased equation
need not hold. -/
theorem Dict.Sat.erase (hs : d.Sat x) (v : Var) : Dict.Sat (d.erase v) x :=
  (Dict.sat_erase_iff d v x).mpr fun w r hw _ => hs w r hw

/-- Erasing a variable that has no row changes no solution. -/
theorem Dict.sat_erase_of_not_mem (hv : v ∉ d) (x : Assignment) :
    Dict.Sat (d.erase v) x ↔ d.Sat x := by
  rw [Dict.sat_erase_iff]
  exact ⟨fun h w r hw => h w r hw fun hwv => hv (hwv ▸ mem_of_getElem?_eq_some hw),
    fun h w r hw _ => h w r hw⟩

/-- Erasing a row keeps `WellFormed`: there are fewer rows and fewer basic
variables. -/
theorem Dict.WellFormed.erase (hwf : d.WellFormed) (v : Var) : Dict.WellFormed (d.erase v) :=
  fun w r hw b hb =>
    hwf w r (Dict.getElem?_erase_eq_some_iff.mp hw).2 b (TreeMap.mem_erase.mp hb).2

/-- Inserting a row keeps `WellFormed` when the new row reads neither a basic
variable nor its own variable, and no old row reads the new variable. -/
theorem Dict.WellFormed.insert (hwf : d.WellFormed)
    (hrow : ∀ b, b ∈ d → coeff row.varMapSum b = 0) (hself : coeff row.varMapSum v = 0)
    (hold : ∀ (w : Var) (r : DictValue), d[w]? = some r → coeff r.varMapSum v = 0) :
    Dict.WellFormed (d.insert v row) := by
  intro w r hw b hb
  have hb' : b = v ∨ b ∈ d :=
    (TreeMap.mem_insert.mp hb).imp_left fun h => (compare_eq_iff_eq.mp h).symm
  rcases Dict.getElem?_insert_eq_some_iff.mp hw with ⟨-, rfl⟩ | ⟨-, hr⟩
  · rcases hb' with rfl | hb'
    · exact hself
    · exact hrow b hb'
  · rcases hb' with rfl | hb'
    · exact hold w r hr
    · exact hwf w r hr b hb'

/-- Setting a variable that the dictionary neither has nor reads to the value
of a row: a solution of the dictionary with that row inserted. This is how a
solution of a dictionary without an objective row becomes a solution of the
dictionary with one. -/
theorem Dict.sat_insert_update {d : Dict} {z : Var} {row : DictValue} {x : Assignment}
    (hz : z ∉ d) (hkey : ∀ (v : Var) (r : DictValue), d[v]? = some r → coeff r.varMapSum z = 0)
    (hself : coeff row.varMapSum z = 0) (hs : d.Sat x) :
    Dict.Sat (d.insert z row) (fun v => if v = z then row.value x else x v) := by
  rw [Dict.sat_insert_iff, Dict.sat_erase_of_not_mem hz]
  refine ⟨?_, fun w r hw => ?_⟩
  · rw [DictValue.value_update_of_coeff_eq_zero row x z _ hself]
    simp only [↓reduceIte]
  · have hwz : w ≠ z := fun h => hz (h ▸ mem_of_getElem?_eq_some hw)
    rw [DictValue.value_update_of_coeff_eq_zero r x z _ (hkey w r hw)]
    simp only [hwz, ↓reduceIte]
    exact hs w r hw

end InsertErase

end Linear.Simplex
