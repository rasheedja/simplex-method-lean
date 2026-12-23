import Linear.Simplex.Proofs.Dict

/-!
# Feasible dictionaries and what their certificates mean

`Proofs/Dict.lean` reads a dictionary as a system of equations, with no sign
condition. The simplex loop works on dictionaries whose basic solution is
non-negative, and its two answers are statements about the non-negative
solutions. This file adds the sign conditions: a predicate on dictionaries,
`Dict.Feasible`, a predicate on points, `Dict.FeasiblePoint`, and what the two
certificates of the loop say about the feasible points.

Nothing here mentions `pivot` or `simplexPivot`; the file imports
`Proofs/Dict.lean` only. `Proofs/SimplexPivot.lean` proves that the loop keeps
`Feasible` and ends in one of the two certificates.

## The definitions

Both take the objective variable `z` as their first argument. The row of `z`
is the objective, and neither its constant nor the value of `z` has a sign
condition: that value is the objective value.

* `Dict.Feasible z d`: `d` is well formed, and every row other than the row of
  `z` has a non-negative constant. This is the invariant of the simplex loop.
* `Dict.FeasiblePoint z d x`: `x` solves `d`, and `x` is non-negative at every
  variable other than `z`.

These two appear in the statements of `simplexPivot_optimal` and
`simplexPivot_unbounded` and in the theorems about the two phases, so they are
part of what a reader of those theorems has to trust.

## Design decisions

* **`Feasible` does not say that `z` has a row.** The dictionary phase one
  returns has no objective row when there are no artificial variables, and it
  must be `Feasible` all the same: phase two inserts its objective row into
  it, and its basic solution is the witness that the system is feasible
  (`Sound.feasible`). A theorem that needs the row of `z` takes
  `d[z]? = some rowz` or `z ∈ d` as a hypothesis of its own.
* **`FeasiblePoint` constrains every variable other than `z`**, including
  variables the dictionary does not mention. The points this file builds are 0
  or `t ≥ 0` at every non-basic variable, so they meet the condition with no
  work. A point handed to `Dict.FeasiblePoint.le_constant` must meet it too:
  a caller that starts from a solution of a problem with other variables sets
  those to 0 first, which changes no equation of the dictionary
  (`DictValue.value_congr`).

## Contents

* The two definitions, the two parts of a `FeasiblePoint`, and
  `Dict.feasiblePoint_congr`: dictionaries with the same solutions have the
  same feasible points.
* The basic solution: it is a feasible point of every `Feasible` dictionary
  (`Dict.Feasible.feasiblePoint_extend_zero`), and when no coefficient of the
  objective row is positive no feasible point has a larger objective value
  than the constant of that row (`Dict.FeasiblePoint.le_constant`). Together
  these say what the optimality certificate means.
* The ray of one variable: when no row other than the objective's has a
  negative coefficient at `e`, every point of the ray of `e` is feasible
  (`Dict.Feasible.feasiblePoint_extend_single`), and when the objective row
  has a positive coefficient at `e` the objective value passes every bound
  (`Dict.Feasible.exists_feasiblePoint_gt`). This is what the unboundedness
  certificate means.
* `Feasible` under `insert` and `erase`: erasing a row keeps it
  (`Dict.Feasible.erase`), and so does inserting an objective row that reads
  no basic variable (`Dict.Feasible.insert_objective`).

The values of the two points at a basic variable, in particular at `z`, are
`Dict.extend_zero_of_getElem?_eq_some` and
`Dict.extend_single_of_getElem?_eq_some` of `Proofs/Dict.lean`.

## Conventions

As in `Proofs/Dict.lean`: no lemma is `@[simp]`, an argument that a hypothesis
determines is implicit, `Rat` arithmetic is closed by `grind` or a named
`Rat.*` lemma, and on the result of a map operation the predicates are written
`Dict.Feasible z (d.insert v row)`, not with dot notation.
-/

namespace Linear.Simplex

set_option autoImplicit false

open Std

/-! ## The definitions -/

/-- The invariant of the simplex loop, for the objective variable `z`: the
dictionary is well formed, and every row other than the row of `z` has a
non-negative constant. So the basic solution is non-negative at every variable
other than `z` (`Dict.Feasible.feasiblePoint_extend_zero`).

Whether `z` has a row is not part of it: the dictionary phase one returns has
none when there are no artificial variables. -/
structure Dict.Feasible (z : Var) (dict : Dict) : Prop where
  /-- No basic variable has a nonzero coefficient in any row. -/
  wellFormed : dict.WellFormed
  /-- Every row other than the row of `z` has a non-negative constant. -/
  constant_nonneg : ∀ (var : Var) (row : DictValue), dict[var]? = some row → var ≠ z →
    0 ≤ row.constant

/-- `x` solves the dictionary and every variable other than the objective
variable `z` is non-negative. The value of `z` is the objective value and has
no sign condition.

A point handed to a theorem about feasible points must be non-negative at
every variable other than `z`, including variables the dictionary does not
mention; set those to 0. -/
def Dict.FeasiblePoint (z : Var) (dict : Dict) (x : Assignment) : Prop :=
  Dict.Sat dict x ∧ ∀ var, var ≠ z → 0 ≤ x var

/-! ## Feasible points

The two parts of a `FeasiblePoint` by name, and the lemma that carries a
feasible point from one dictionary of a run to another. -/

section FeasiblePoint

variable {z : Var} {d d' : Dict} {x : Assignment}

/-- A feasible point solves the dictionary. -/
theorem Dict.FeasiblePoint.sat (h : d.FeasiblePoint z x) : d.Sat x :=
  h.1

/-- A feasible point is non-negative at every variable other than the
objective variable. -/
theorem Dict.FeasiblePoint.nonneg (h : d.FeasiblePoint z x) {v : Var} (hvz : v ≠ z) : 0 ≤ x v :=
  h.2 v hvz

/-- Dictionaries with the same solutions have the same feasible points. A
pivot does not change the solutions (`pivot_sat_iff_of_wellFormed`), so a
statement about the feasible points of the last dictionary of a run is a
statement about those of the first. -/
theorem Dict.feasiblePoint_congr (h : ∀ x, d'.Sat x ↔ d.Sat x) (x : Assignment) :
    d'.FeasiblePoint z x ↔ d.FeasiblePoint z x :=
  and_congr_left fun _ => h x

end FeasiblePoint

/-! ## The basic solution: what the optimality certificate means

The basic solution `d.extend (fun _ => 0)` of a `Feasible` dictionary is a
feasible point, and its value at a basic variable is the constant of the row
(`Dict.extend_zero_of_getElem?_eq_some`). If no coefficient of the objective
row is positive, no feasible point does better. -/

section BasicSolution

variable {z : Var} {d : Dict}

/-- **The basic solution of a feasible dictionary is a feasible point.** It
needs no certificate and no objective row, so it also applies to the
dictionary phase one returns: that dictionary has a feasible point. -/
theorem Dict.Feasible.feasiblePoint_extend_zero (hf : d.Feasible z) :
    d.FeasiblePoint z (d.extend (fun _ => 0)) := by
  refine ⟨Dict.sat_extend hf.wellFormed _, fun v hvz => ?_⟩
  cases hv : d[v]? with
  | none =>
    rw [d.extend_of_getElem?_eq_none _ hv]
    exact Rat.le_refl
  | some row =>
    rw [d.extend_zero_of_getElem?_eq_some hv]
    exact hf.constant_nonneg v row hv hvz

/-- **The optimality bound.** When no coefficient of the objective row is
positive, the objective value of every feasible point is at most the constant
of that row, which is the objective value of the basic solution. Of `Feasible`
it uses `WellFormed` only: the constants of the other rows play no part. -/
theorem Dict.FeasiblePoint.le_constant {rowz : DictValue} (hwf : d.WellFormed)
    (hz : d[z]? = some rowz) (hopt : ∀ v, coeff rowz.varMapSum v ≤ 0) {y : Assignment}
    (hy : d.FeasiblePoint z y) : y z ≤ rowz.constant := by
  rw [hy.sat z rowz hz]
  refine rowz.value_le_constant y fun v => ?_
  by_cases hvz : v = z
  · rw [hvz, hwf.coeff_self hz, Rat.zero_mul]
    exact Rat.le_refl
  · have hcoeff := hopt v
    have hterm := Rat.mul_nonneg (a := -coeff rowz.varMapSum v) (by grind) (hy.nonneg hvz)
    grind

end BasicSolution

/-! ## The ray of one variable: what the unboundedness certificate means

The point `d.extend (fun w => if w = e then t else 0)` sets the variable `e`
to `t` and every other non-basic variable to 0. Its value at a basic variable
is the row's constant plus `t` times the row's coefficient of `e`
(`Dict.extend_single_of_getElem?_eq_some`). If no row other than the
objective's has a negative coefficient at `e`, the point is feasible for every
`t ≥ 0`; if the objective row has a positive one, its objective value grows
without bound. -/

section Ray

variable {z e : Var} {d : Dict}

/-- A line with a positive slope passes every bound at some non-negative
point: the arithmetic of "unbounded". -/
theorem exists_nonneg_lt_add_mul (k c bound : SimplexNum) (hc : 0 < c) :
    ∃ t, 0 ≤ t ∧ bound < k + c * t := by
  by_cases hb : bound < k
  · exact ⟨0, Rat.le_refl, by grind⟩
  · have hquot : 0 ≤ (bound - k) / c := div_nonneg_of_pos (by grind) hc
    have hcancel : c * ((bound - k) / c) = bound - k := by
      rw [Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt hc)]
    exact ⟨(bound - k) / c + 1, by grind, by grind⟩

/-- **Every point of the ray of `e` is feasible** when no row other than the
objective's has a negative coefficient at `e`: no basic variable decreases
along the ray. It does not ask for the objective row, or for the sign of its
coefficient at `e`. -/
theorem Dict.Feasible.feasiblePoint_extend_single (hf : d.Feasible z)
    (hray : ∀ (v : Var) (r : DictValue), v ≠ z → d[v]? = some r → 0 ≤ coeff r.varMapSum e)
    {t : SimplexNum} (ht : 0 ≤ t) :
    d.FeasiblePoint z (d.extend (fun w => if w = e then t else 0)) := by
  refine ⟨Dict.sat_extend hf.wellFormed _, fun v hvz => ?_⟩
  cases hv : d[v]? with
  | none =>
    rw [d.extend_of_getElem?_eq_none _ hv]
    by_cases hve : v = e
    · rw [ite_eq_left hve]
      exact ht
    · rw [ite_eq_right hve]
      exact Rat.le_refl
  | some row =>
    rw [d.extend_single_of_getElem?_eq_some e t hv]
    exact Rat.add_nonneg (hf.constant_nonneg v row hv hvz)
      (Rat.mul_nonneg (hray v row hvz hv) ht)

/-- **The objective is unbounded** on the feasible points when the objective
row has a positive coefficient at `e` and no other row has a negative one: the
points of the ray of `e` are feasible and their objective value
`rowz.constant + coeff rowz.varMapSum e * t` passes every bound. -/
theorem Dict.Feasible.exists_feasiblePoint_gt {rowz : DictValue} (hf : d.Feasible z)
    (hz : d[z]? = some rowz) (hpos : 0 < coeff rowz.varMapSum e)
    (hray : ∀ (v : Var) (r : DictValue), v ≠ z → d[v]? = some r → 0 ≤ coeff r.varMapSum e)
    (bound : SimplexNum) : ∃ y, d.FeasiblePoint z y ∧ bound < y z := by
  obtain ⟨t, ht, hlt⟩ := exists_nonneg_lt_add_mul rowz.constant _ bound hpos
  refine ⟨_, hf.feasiblePoint_extend_single hray ht, ?_⟩
  rw [d.extend_single_of_getElem?_eq_some e t hz]
  exact hlt

end Ray

/-! ## `Feasible` under `insert` and `erase`

Each phase starts the loop on a feasible dictionary into which it has inserted
its objective row, and phase one erases rows afterwards. Both keep `Feasible`;
the lemmas about `WellFormed` and about the rows are in `Proofs/Dict.lean`. -/

section InsertErase

variable {z : Var} {d : Dict} {row : DictValue}

/-- Erasing a row keeps `Feasible`. With `v` the objective variable this is
the dictionary without its objective row. -/
theorem Dict.Feasible.erase (hf : d.Feasible z) (v : Var) : Dict.Feasible z (d.erase v) :=
  ⟨hf.wellFormed.erase v, fun w r hw hwz =>
    hf.constant_nonneg w r (Dict.getElem?_erase_eq_some_iff.mp hw).2 hwz⟩

/-- Inserting an objective row keeps `Feasible`: the objective row has no sign
condition, so only `WellFormed` is asked of it. The new row must read neither
a basic variable nor the objective variable, and no old row may read the
objective variable. A row that the dictionary already had at `z` is
replaced. -/
theorem Dict.Feasible.insert_objective (hf : d.Feasible z)
    (hrow : ∀ b, b ∈ d → coeff row.varMapSum b = 0) (hself : coeff row.varMapSum z = 0)
    (hold : ∀ (w : Var) (r : DictValue), d[w]? = some r → coeff r.varMapSum z = 0) :
    Dict.Feasible z (d.insert z row) := by
  refine ⟨hf.wellFormed.insert hrow hself hold, fun w r hw hwz => ?_⟩
  rcases Dict.getElem?_insert_eq_some_iff.mp hw with ⟨hwz', -⟩ | ⟨-, hw⟩
  · exact absurd hwz' hwz
  · exact hf.constant_nonneg w r hw hwz

end InsertErase

end Linear.Simplex
