import Linear

/-!
Review round 1 (proof/pivot): the lemmas the review proposes, proved from the library, and the
checks behind two of its remarks.

    nix develop -c lake env lean docs/process/proof-pivot/review-scratch/Proposals.lean

Expected: no errors, no warnings, no output.
-/

set_option autoImplicit false

namespace Linear.Simplex

open Std

/-! ## Finding 1: the sign of a row's value

`Proofs/Dict.lean:134-136` says a later proof should not unfold `DictValue.value`. The
optimality bound has to, because no `value` lemma speaks of a sign
(`NextStep.lean`, `objective_le_constant`). These two are the `value` forms of
`evalLinear_nonpos` and `evalLinear_nonneg`. -/

/-- A row's value is at most its constant when every term of the row is non-positive. With
"no positive objective coefficient" this is the optimality bound. -/
theorem DictValue.value_le_constant (row : DictValue) (x : Assignment)
    (h : ∀ v, coeff row.varMapSum v * x v ≤ 0) : row.value x ≤ row.constant := by
  have hle := evalLinear_nonpos row.varMapSum x h
  rw [DictValue.value]
  grind

/-- A row's value is at least its constant when every term of the row is non-negative. Along
the ray of the unboundedness proof, this keeps a basic variable non-negative. -/
theorem DictValue.constant_le_value (row : DictValue) (x : Assignment)
    (h : ∀ v, 0 ≤ coeff row.varMapSum v * x v) : row.constant ≤ row.value x := by
  have hle := evalLinear_nonneg row.varMapSum x h
  rw [DictValue.value]
  grind

/-- The optimality bound with the first of them: `DictValue.value` stays folded. -/
example {z : Var} {d : Dict} {zrow : DictValue} (hwf : d.WellFormed) (hz : d[z]? = some zrow)
    (hnone : (zrow.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? = none)
    (x : Assignment) (hx : d.Sat x) (hnn : ∀ v, v ≠ z → 0 ≤ x v) : x z ≤ zrow.constant := by
  rw [hx z zrow hz]
  apply zrow.value_le_constant
  intro v
  by_cases hvz : v = z
  · rw [hvz, hwf.coeff_self hz, Rat.zero_mul]
    exact Rat.le_refl
  · have h1 := coeff_eq_zero_of_minKey?_filter_eq_none zrow.varMapSum _ hnone v
    have h2 := Rat.mul_nonneg (a := -coeff zrow.varMapSum v) (by grind) (hnn v hvz)
    grind

/-! ## Note for the next plan: order and division on `Rat`

The ratio test compares `constant / (-coeff)` (`TwoPhase.lean:110`). Core has the strict
`Rat.lt_div_iff` and `Rat.div_lt_iff` and no `≤` form, and no `div_nonneg`. Not this branch's
subject; `NextStep.lean` proves them locally. -/

theorem le_div_iff_mul_le {a b c : SimplexNum} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  rw [← Rat.not_lt, ← Rat.not_lt, Rat.div_lt_iff hc]

theorem div_nonneg_of_pos {a b : SimplexNum} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

/-! ## Remark on `@[simp]`: the lookups are better left without it

With `getElem?_updatedRows` and `mem_updatedRows` both `simp`, a lookup at a variable that
`simp` can prove basic is rewritten by core's `getElem?_pos` first and gets stuck at
`(pivot.updatedRows l e d p)[v]`, about which there is no lemma. The same thing the lemma
library's review found for `withoutKeys`. -/

section SimpLookups

attribute [local simp] getElem?_updatedRows mem_updatedRows

/-- `simp` stops at `(pivot.updatedRows l e d p)[v] = pivot.substitute e p d[v]`. (`hv` is used
only inside `fail_if_success`, which the unused-variable linter does not see.) -/
example (l e v : Var) (d : Dict) (p : DictValue) (hv : v ∈ d) (hve : v ≠ e) (hvl : v ≠ l) :
    (pivot.updatedRows l e d p)[v]? = d[v]?.map (pivot.substitute e p) := by
  fail_if_success (simp [hv, hve, hvl]; done)
  have _ := hv
  rw [getElem?_updatedRows, ite_eq_right hve, ite_eq_right hvl]

end SimpLookups

/-! ## Finding 3: `x ∈ m` from a successful lookup, for any map

`Proofs/Dict.lean:120-130` has these for `TreeMap Var β`. Stated like the other lemmas of
`Proofs/MapLemmas.lean` they cover the result maps and `simplifySystem`'s maps as well. -/

section Lookups

universe u v

variable {α : Type u} {β : Type v} {cmp : α → α → Ordering} [TransCmp cmp]

theorem mem_of_getElem?_eq_some' {m : TreeMap α β cmp} {k : α} {b : β} (h : m[k]? = some b) :
    k ∈ m :=
  TreeMap.mem_iff_isSome_getElem?.mpr (by rw [h]; rfl)

theorem not_mem_of_getElem?_eq_none' {m : TreeMap α β cmp} {k : α} (h : m[k]? = none) :
    k ∉ m := by
  intro hm
  rw [TreeMap.mem_iff_isSome_getElem?, h] at hm
  exact Bool.false_ne_true hm

/-- They apply where the library versions are used now. -/
example {d : Dict} {v : Var} {row : DictValue} (h : d[v]? = some row) : v ∈ d :=
  mem_of_getElem?_eq_some' h

end Lookups

end Linear.Simplex
