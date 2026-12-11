import Linear.Simplex.Solver.TwoPhase
import Linear.Simplex.Proofs.Fuel
import Linear.Simplex.Proofs.Pivot
import Linear.Simplex.Proofs.Feasible

/-!
# `simplexPivot` gives true answers about its dictionary

`simplexPivot fuel z d` returns `.ok (some d')` ("optimal, and `d'` is the
last dictionary"), `.ok none` ("unbounded") or an error. This file proves
that, started on a feasible dictionary, the first two answers are true
statements about the feasible points of `d`, and that the only error is
running out of fuel. Everything is about dictionaries: nothing here mentions
constraints, phases or transforms. Phase one and phase two each apply these
theorems once.

## The main theorems

```
theorem simplexPivot_optimal (hf : d.Feasible z) (h : simplexPivot fuel z d = .ok (some d')) :
    ∃ rowz', d'[z]? = some rowz' ∧ d'.Feasible z ∧ (∀ x, d'.Sat x ↔ d.Sat x) ∧
      d.FeasiblePoint z (d'.extend (fun _ => 0)) ∧
      d'.extend (fun _ => 0) z = rowz'.constant ∧
      ∀ y, d.FeasiblePoint z y → y z ≤ rowz'.constant

theorem simplexPivot_unbounded (hf : d.Feasible z) (h : simplexPivot fuel z d = .ok none) :
    ∀ bound, ∃ y, d.FeasiblePoint z y ∧ bound < y z

theorem simplexPivot_error (hf : d.Feasible z) (hz : z ∈ d)
    (h : simplexPivot fuel z d = .error err) : err = .outOfFuel
```

`Dict.Feasible` and `Dict.FeasiblePoint` are defined in `Proofs/Feasible.lean`.
`Feasible` does not say that the objective variable `z` has a row. The first
two theorems do not need to be told: a run that answers started with one
(`exists_objectiveRow_of_simplexPivot_eq_ok`). The third does, because on a
dictionary without the row of `z` a run with fuel reports the "impossible"
error.

## How the proofs are organised

Throughout, `z` is the objective variable and `rowz` its row, `e` the entering
variable, `l` the leaving variable, `row` the row of `l`.

1. **The ratio test** (`ratioTest_eq_some`, `ratioTest_eq_none`): what the
   answer of `simplexPivot.ratioTest` says about the rows, stated with `coeff`.
   Both come from `mem_ratios`, the only place where the list of candidates is
   unfolded, and from `minimumBy_not_lt` with the solver's order.
2. **The entering variable**: the selection `minKey?` of the positive
   coefficients of the objective row, read as signs of `coeff`.
3. **Feasibility under a pivot** (`pivot_feasible`): any pivot that leaves the
   constants non-negative keeps `Feasible`. No ratio test here, so it also
   covers the pivot of `removeBasic`
   (`pivot_feasible_of_constant_eq_zero`).
4. **One step** (`simplexPivot_step`): with the entering variable and the
   leaving variable the solver selects, the pivot does not fail, keeps
   `Feasible` and the solutions, and does not decrease the objective constant.
5. **The loop**, by induction on the fuel with the four conditional equations
   of `Proofs/Fuel.lean`: an answer `some d'` comes with the optimality
   certificate (`simplexPivot_some`), an answer `none` with the unboundedness
   certificate (`simplexPivot_none`), and an error is `.outOfFuel`
   (`simplexPivot_error`).
6. **The packaged results**: the two certificates, read with
   `Proofs/Feasible.lean` as statements about the feasible points of the
   dictionary the run started on.

## What is not here

Termination, and with it everything specific to Bland's rule: which of the
improving variables enters, and which of the tied rows leaves, do not matter
for the truth of an answer. One fact is stated for the termination proof all
the same, because it comes out of the proofs here: the tie-break of the ratio
test (the last conjunct of `ratioTest_eq_some`), which `Proofs/Bland.lean`
uses. The last conjunct of `simplexPivot_step` says that the objective
constant does not decrease. The termination proof does not use it: it needs
by how much the constant grows, and takes that from `pivot_constant`
(`PivotStep.constants`).

## Conventions

* No lemma here is `@[simp]`: each is used by name. `mem_ratios` and
  `ratioLt_irrefl` have no hypothesis, but the first rewrites into an `∃` and
  the second is about one expression of the solver.
* As in `Proofs/Pivot.lean`: an argument that a hypothesis determines is
  implicit, and `Rat` arithmetic is closed by `grind` or a named `Rat.*`
  lemma.
* The entering selection is written
  `(rowz.varMapSum.filter (fun _ c => c > 0)).minKey?`, as in the conditional
  equations of `Proofs/Fuel.lean`.
-/

namespace Linear.Simplex

set_option autoImplicit false

open Std

/-! ## The ratio test

`simplexPivot.ratioTest z d e` lists one candidate `(ratio, basic variable)`
for every row that limits the entering variable `e`, and takes the least
under the order "smaller ratio first, then smaller variable". The statements
are in terms of `coeff`: a row limits `e` when its coefficient at `e` is
negative, which rules out an absent key and a key with coefficient 0 at
once. -/

section RatioTest

/-- The order `simplexPivot.ratioTest` minimises by is irreflexive. One of the
two hypotheses of `minimumBy_not_lt`. -/
theorem ratioLt_irrefl (a : SimplexNum × Var) :
    (decide (a.1 < a.1) || (a.1 == a.1 && decide (a.2 < a.2))) = false := by
  rw [decide_eq_false Rat.lt_irrefl, decide_eq_false (Nat.lt_irrefl a.2), Bool.and_false,
    Bool.or_false]

/-- The order `simplexPivot.ratioTest` minimises by is transitive. The other
hypothesis of `minimumBy_not_lt`. -/
theorem ratioLt_trans (a b c : SimplexNum × Var)
    (hab : (decide (a.1 < b.1) || (a.1 == b.1 && decide (a.2 < b.2))) = true)
    (hbc : (decide (b.1 < c.1) || (b.1 == c.1 && decide (b.2 < c.2))) = true) :
    (decide (a.1 < c.1) || (a.1 == c.1 && decide (a.2 < c.2))) = true := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hab hbc ⊢
  rcases hab with hab | ⟨hab, hab'⟩
  · rcases hbc with hbc | ⟨hbc, -⟩
    · exact Or.inl (Std.lt_trans hab hbc)
    · exact Or.inl (hbc ▸ hab)
  · rcases hbc with hbc | ⟨hbc, hbc'⟩
    · exact Or.inl (hab ▸ hbc)
    · exact Or.inr ⟨hab.trans hbc, Nat.lt_trans hab' hbc'⟩

/-- The candidates of the ratio test, by membership: one per row other than
the objective's with a negative coefficient at the entering variable and a
non-negative constant, and its ratio is the row's constant divided by the
negated coefficient. This is the only place where
`simplexPivot.ratioTest.ratios` is unfolded. -/
theorem mem_ratios {z e : Var} {d : Dict} {p : SimplexNum × Var} :
    p ∈ simplexPivot.ratioTest.ratios z d e ↔
      ∃ row c, d[p.2]? = some row ∧ p.2 ≠ z ∧ row.varMapSum[e]? = some c ∧ c < 0 ∧
        0 ≤ row.constant ∧ p.1 = row.constant / (-c) := by
  unfold simplexPivot.ratioTest.ratios
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨v, row⟩, hvrow, hsome⟩
    have hlook : d[v]? = some row := TreeMap.mem_toList_iff_getElem?_eq_some.mp hvrow
    dsimp only at hsome
    split at hsome
    · rename_i hvz
      split at hsome
      · rename_i c hc
        split at hsome
        · rename_i hcond
          cases hsome
          exact ⟨row, c, hlook, hvz, hc, hcond.1, hcond.2, rfl⟩
        · cases hsome
      · cases hsome
    · cases hsome
  · rintro ⟨row, c, hlook, hvz, hc, hcneg, hconst, hp⟩
    refine ⟨(p.2, row), TreeMap.mem_toList_iff_getElem?_eq_some.mpr hlook, ?_⟩
    dsimp only
    rw [ite_eq_left hvz]
    simp only [hc]
    rw [ite_eq_left ⟨hcneg, hconst⟩, ← hp]

/-- **The ratio test, when it selects a leaving variable `l`.** The variable
`l` is not the objective variable; its row has a negative coefficient at the
entering variable `e` (so the pivot coefficient is not 0) and a non-negative
constant; and against every other such row `r` of a variable `v`:

* the ratio of `l` is the smallest, which is what keeps the constants
  non-negative after the pivot;
* on equal ratios `l ≤ v`: among the tied rows the least variable leaves.
  Nothing in this file uses the tie-break; it is here for the termination
  proof (Bland's rule).

The hypothesis `0 ≤ r.constant` is the filter of the solver. On a feasible
dictionary it is `Dict.Feasible.constant_nonneg`. -/
theorem ratioTest_eq_some {z e l : Var} {d : Dict}
    (h : simplexPivot.ratioTest z d e = some l) :
    l ≠ z ∧ ∃ row, d[l]? = some row ∧ coeff row.varMapSum e < 0 ∧ 0 ≤ row.constant ∧
      ∀ (v : Var) (r : DictValue), v ≠ z → d[v]? = some r → coeff r.varMapSum e < 0 →
        0 ≤ r.constant →
        row.constant / (-coeff row.varMapSum e) ≤ r.constant / (-coeff r.varMapSum e) ∧
        (row.constant / (-coeff row.varMapSum e) = r.constant / (-coeff r.varMapSum e) →
          l ≤ v) := by
  unfold simplexPivot.ratioTest at h
  split at h
  · cases h
  · rename_i smallest hsmallest
    cases h
    obtain ⟨row, c, hrow, hlz, hc, hcneg, hconst, hratio⟩ :=
      mem_ratios.mp (minimumBy_mem _ _ _ hsmallest)
    have hcoeff : coeff row.varMapSum e = c := coeff_of_getElem?_eq_some hc
    refine ⟨hlz, row, hrow, hcoeff ▸ hcneg, hconst, fun v r hvz hr hs hrconst => ?_⟩
    have hmem : (r.constant / (-coeff r.varMapSum e), v) ∈ simplexPivot.ratioTest.ratios z d e :=
      mem_ratios.mpr ⟨r, _, hr, hvz,
        getElem?_eq_some_coeff_of_coeff_ne_zero (Rat.ne_of_lt hs), hs, hrconst, rfl⟩
    have hnot := minimumBy_not_lt _ ratioLt_irrefl ratioLt_trans _ _ hsmallest _ hmem
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff,
      beq_eq_false_iff_ne, ne_eq] at hnot
    rw [hcoeff, ← hratio]
    refine ⟨Rat.not_lt.mp hnot.1, fun heq => ?_⟩
    rcases hnot.2 with hne | hlt
    · exact absurd heq.symm hne
    · exact Nat.le_of_not_lt hlt

/-- **The ratio test, when it selects nothing.** No row other than the
objective's with a non-negative constant has a negative coefficient at the
entering variable `e`: no basic variable decreases when `e` grows. On a
feasible dictionary the hypothesis on the constant is
`Dict.Feasible.constant_nonneg`, and this is the ray of the unboundedness
certificate. -/
theorem ratioTest_eq_none {z e : Var} {d : Dict} (h : simplexPivot.ratioTest z d e = none)
    {v : Var} {r : DictValue} (hvz : v ≠ z) (hv : d[v]? = some r) (hconst : 0 ≤ r.constant) :
    0 ≤ coeff r.varMapSum e := by
  unfold simplexPivot.ratioTest at h
  split at h
  · rename_i hnone
    rw [minimumBy_eq_none_iff] at hnone
    refine Rat.not_lt.mp fun hs => ?_
    have hmem : (r.constant / (-coeff r.varMapSum e), v) ∈ simplexPivot.ratioTest.ratios z d e :=
      mem_ratios.mpr ⟨r, _, hv, hvz,
        getElem?_eq_some_coeff_of_coeff_ne_zero (Rat.ne_of_lt hs), hs, hconst, rfl⟩
    rw [hnone] at hmem
    cases hmem
  · cases h

end RatioTest

/-! ## The entering variable

`simplexPivot` selects the entering variable with
`(rowz.varMapSum.filter (fun _ c => c > 0)).minKey?`. These are the two
lemmas of `Proofs/LinearExpr.lean` about such a selection, for this test and
read as signs. That the least such variable is selected is Bland's rule and is
not used here. -/

section Entering

/-- The entering variable has a positive coefficient in the objective row. -/
theorem coeff_pos_of_minKey?_filter_eq_some {expr : VarLitMapSum} {e : Var}
    (h : (expr.filter (fun _ c => c > 0)).minKey? = some e) : 0 < coeff expr e :=
  of_decide_eq_true (minKey?_filter_eq_some_coeff expr _ e h).2

/-- When no variable can enter, no coefficient of the objective row is
positive. This is the optimality certificate. It covers the variables that are
not keys of the row: their coefficient is 0. -/
theorem coeff_nonpos_of_minKey?_filter_eq_none {expr : VarLitMapSum}
    (h : (expr.filter (fun _ c => c > 0)).minKey? = none) (v : Var) : coeff expr v ≤ 0 := by
  refine Rat.not_lt.mp fun hpos => ?_
  rw [coeff_eq_zero_of_minKey?_filter_eq_none expr _ h v (decide_eq_true hpos)] at hpos
  exact Rat.lt_irrefl hpos

end Entering

/-! ## Feasibility under a pivot

`pivot_wellFormed` keeps the first half of `Feasible` under every pivot. The
second half is about the new constants, which `pivot_constant` computes: the
entering row gets `row.constant / (-c)`, and every other row `r` gets
`r.constant + coeff r.varMapSum e * (row.constant / (-c))`. So `Feasible` is
kept when those are non-negative, whatever selected the pivot. -/

section PivotFeasible

variable {z l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum}

/-- **`Feasible` is kept by a pivot whenever the new constants are
non-negative.** Nothing here mentions the ratio test, the sign of the pivot
coefficient `c`, `c ≠ 0` or `l ≠ z`. `simplexPivot_step` gets `hstep` and
`hrest` from the ratio test; `pivot_feasible_of_constant_eq_zero` gets them
from a leaving row with constant 0. -/
theorem pivot_feasible (hf : d.Feasible z) (hrow : d[l]? = some row)
    (hc : row.varMapSum[e]? = some c) (hstep : 0 ≤ row.constant / (-c))
    (hrest : ∀ (v : Var) (r : DictValue), d[v]? = some r → v ≠ z → v ≠ l →
      0 ≤ r.constant + coeff r.varMapSum e * (row.constant / (-c)))
    (h : pivot l e d = .ok d') : d'.Feasible z := by
  refine ⟨pivot_wellFormed hf.wellFormed h, fun v r' hv hvz => ?_⟩
  rw [eq_updatedRows_of_pivot_eq_ok hrow hc h, getElem?_updatedRows_eq_some_iff] at hv
  rcases hv with ⟨_, rfl⟩ | ⟨_, hvl, r, hr, rfl⟩
  · rw [pivotEnteringRow_constant]
    exact hstep
  · rw [substitute_constant, pivotEnteringRow_constant]
    exact hrest v r hr hvz hvl

/-- **A pivot on a row with constant 0 keeps `Feasible`**, whatever the sign
of the pivot coefficient: such a pivot changes no constant. This is the pivot
of `removeBasic`, which is not selected by a ratio test. -/
theorem pivot_feasible_of_constant_eq_zero (hf : d.Feasible z) (hrow : d[l]? = some row)
    (hc : row.varMapSum[e]? = some c) (hzero : row.constant = 0)
    (h : pivot l e d = .ok d') : d'.Feasible z := by
  have hstep : row.constant / (-c) = 0 := by rw [hzero, Rat.div_def, Rat.zero_mul]
  refine pivot_feasible hf hrow hc (by rw [hstep]; exact Rat.le_refl) (fun v r hr hvz _ => ?_) h
  rw [hstep, Rat.mul_zero, Rat.add_zero]
  exact hf.constant_nonneg v r hr hvz

end PivotFeasible

/-! ## One step of the loop

The pivot `simplexPivot` makes: the entering variable `e` has a positive
coefficient in the objective row, and the ratio test selects the leaving
variable `l`. -/

section Step

/-- The inequality behind "the ratio test keeps a row feasible". A row with
constant `b ≥ 0` and coefficient `s` at the entering variable has the new
constant `b + s * t`, where `t ≥ 0` is the step. If `s ≥ 0` the constant does
not decrease; if `s < 0` the step is at most the row's ratio `b / (-s)`. -/
theorem add_mul_nonneg_of_le_div {b s t : SimplexNum} (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hmin : s < 0 → t ≤ b / (-s)) : 0 ≤ b + s * t := by
  by_cases hs : s < 0
  · have hmul := (le_div_iff_mul_le (by grind : (0 : SimplexNum) < -s)).mp (hmin hs)
    grind
  · exact Rat.add_nonneg hb (Rat.mul_nonneg (Rat.not_lt.mp hs) ht)

/-- **One step of `simplexPivot` on a feasible dictionary.** With the entering
variable `e` and the leaving variable `l` that the solver selects:

* the pivot does not fail;
* the new dictionary is feasible;
* it has the same solutions;
* the objective variable still has a row, and its constant did not decrease
  (it grew by the coefficient of `e` in the objective row times the step, both
  non-negative).

The loop theorems and the termination proof use the first three, and
`simplexPivot_error` uses the row of the fourth. That the constant did not
decrease is used by no later proof. -/
theorem simplexPivot_step {z l e : Var} {d : Dict} {rowz : DictValue} (hf : d.Feasible z)
    (hz : d[z]? = some rowz)
    (he : (rowz.varMapSum.filter (fun _ c => c > 0)).minKey? = some e)
    (hl : simplexPivot.ratioTest z d e = some l) :
    ∃ d', pivot l e d = .ok d' ∧ d'.Feasible z ∧ (∀ x, d'.Sat x ↔ d.Sat x) ∧
      ∃ rowz', d'[z]? = some rowz' ∧ rowz.constant ≤ rowz'.constant := by
  obtain ⟨hlz, row, hrow, hcneg, hconst, hmin⟩ := ratioTest_eq_some hl
  have hc0 : coeff row.varMapSum e ≠ 0 := Rat.ne_of_lt hcneg
  have hc := getElem?_eq_some_coeff_of_coeff_ne_zero hc0
  have hpiv := pivot_eq_ok hrow hc
  have hstep : 0 ≤ row.constant / (-coeff row.varMapSum e) :=
    div_nonneg_of_pos hconst (by grind)
  -- the entering variable is not basic, so it is not the objective variable
  have hed : e ∉ d := hf.wellFormed.not_mem_of_coeff_ne_zero hrow hc0
  have hze : z ≠ e := fun heq => hed (heq ▸ mem_of_getElem?_eq_some hz)
  refine ⟨_, hpiv, ?_, pivot_sat_iff_of_wellFormed hf.wellFormed hrow hc hc0 hpiv, ?_⟩
  · refine pivot_feasible hf hrow hc hstep (fun v r hr hvz _ => ?_) hpiv
    exact add_mul_nonneg_of_le_div (hf.constant_nonneg v r hr hvz) hstep
      (fun hs => (hmin v r hvz hr hs (hf.constant_nonneg v r hr hvz)).1)
  · obtain ⟨rowz', hz', hconst'⟩ := pivot_constant hrow hc hpiv hz hze (Ne.symm hlz)
    refine ⟨rowz', hz', ?_⟩
    have hgain := Rat.mul_nonneg (Rat.le_of_lt (coeff_pos_of_minKey?_filter_eq_some he)) hstep
    rw [hconst']
    grind

end Step

/-! ## The loop

Three inductions on the fuel, one per outcome. Each follows the four cases of
a step (`simplexPivot_succ_of_missing`, `_of_optimal`, `_of_unbounded`,
`_of_pivot`): the first three end the run, and in the fourth
`simplexPivot_step` hands a feasible dictionary with the same solutions to the
induction hypothesis. -/

section Loop

variable {fuel : Nat} {z : Var} {d : Dict}

/-- A run that answers started with an objective row: without one, a run with
fuel reports the "impossible" error and a run without fuel reports
`.outOfFuel`. So the theorems about an answer do not take `z ∈ d` as a
hypothesis. -/
theorem exists_objectiveRow_of_simplexPivot_eq_ok {r : Option Dict}
    (h : simplexPivot fuel z d = .ok r) : ∃ rowz, d[z]? = some rowz := by
  cases fuel with
  | zero =>
    rw [simplexPivot_zero] at h
    cases h
  | succ fuel =>
    cases hz : d[z]? with
    | none =>
      rw [simplexPivot_succ_of_missing hz] at h
      cases h
    | some rowz => exact ⟨rowz, rfl⟩

/-- **The answer `some d'` comes with the optimality certificate.** The
dictionary `d'` is feasible, has the solutions of `d`, and no coefficient of
its objective row is positive. `simplexPivot_optimal` says what that means for
the feasible points of `d`. -/
theorem simplexPivot_some {d' : Dict} (hf : d.Feasible z)
    (h : simplexPivot fuel z d = .ok (some d')) :
    d'.Feasible z ∧ (∀ x, d'.Sat x ↔ d.Sat x) ∧
      ∃ rowz', d'[z]? = some rowz' ∧ ∀ v, coeff rowz'.varMapSum v ≤ 0 := by
  induction fuel generalizing d with
  | zero =>
    rw [simplexPivot_zero] at h
    cases h
  | succ fuel ih =>
    obtain ⟨rowz, hz⟩ := exists_objectiveRow_of_simplexPivot_eq_ok h
    cases he : (rowz.varMapSum.filter (fun _ c => c > 0)).minKey? with
    | none =>
      rw [simplexPivot_succ_of_optimal hz he] at h
      cases h
      exact ⟨hf, fun _ => Iff.rfl, rowz, hz, coeff_nonpos_of_minKey?_filter_eq_none he⟩
    | some e =>
      cases hl : simplexPivot.ratioTest z d e with
      | none =>
        rw [simplexPivot_succ_of_unbounded hz he hl] at h
        cases h
      | some l =>
        obtain ⟨d₁, hpiv, hf₁, hsat₁, -⟩ := simplexPivot_step hf hz he hl
        rw [simplexPivot_succ_of_pivot hz he hl, hpiv, ok_bind] at h
        obtain ⟨hf', hsat', hopt⟩ := ih hf₁ h
        exact ⟨hf', fun x => (hsat' x).trans (hsat₁ x), hopt⟩

/-- **The answer `none` comes with the unboundedness certificate.** The run
reached a feasible dictionary `d'` with the solutions of `d` and a variable
`e` such that the objective row of `d'` has a positive coefficient at `e` and
no other row has a negative one. `simplexPivot_unbounded` says what that means
for the feasible points of `d`. -/
theorem simplexPivot_none (hf : d.Feasible z) (h : simplexPivot fuel z d = .ok none) :
    ∃ (d' : Dict) (rowz' : DictValue) (e : Var), d'.Feasible z ∧ (∀ x, d'.Sat x ↔ d.Sat x) ∧
      d'[z]? = some rowz' ∧ 0 < coeff rowz'.varMapSum e ∧
      ∀ (v : Var) (r : DictValue), v ≠ z → d'[v]? = some r → 0 ≤ coeff r.varMapSum e := by
  induction fuel generalizing d with
  | zero =>
    rw [simplexPivot_zero] at h
    cases h
  | succ fuel ih =>
    obtain ⟨rowz, hz⟩ := exists_objectiveRow_of_simplexPivot_eq_ok h
    cases he : (rowz.varMapSum.filter (fun _ c => c > 0)).minKey? with
    | none =>
      rw [simplexPivot_succ_of_optimal hz he] at h
      cases h
    | some e =>
      cases hl : simplexPivot.ratioTest z d e with
      | none =>
        exact ⟨d, rowz, e, hf, fun _ => Iff.rfl, hz, coeff_pos_of_minKey?_filter_eq_some he,
          fun v r hvz hv => ratioTest_eq_none hl hvz hv (hf.constant_nonneg v r hv hvz)⟩
      | some l =>
        obtain ⟨d₁, hpiv, hf₁, hsat₁, -⟩ := simplexPivot_step hf hz he hl
        rw [simplexPivot_succ_of_pivot hz he hl, hpiv, ok_bind] at h
        obtain ⟨d', rowz', e', hf', hsat', hcert⟩ := ih hf₁ h
        exact ⟨d', rowz', e', hf', fun x => (hsat' x).trans (hsat₁ x), hcert⟩

/-- **The only error of `simplexPivot` on a feasible dictionary with an
objective row is running out of fuel.** The two "impossible" errors do not
occur: the objective row is there at every step, and `pivot` does not fail on
the variables the solver selects. `z ∈ d` is needed: `Feasible` does not say
that `z` has a row, and without one a run with fuel reports the "impossible"
error. -/
theorem simplexPivot_error {err : SolverError} (hf : d.Feasible z) (hz : z ∈ d)
    (h : simplexPivot fuel z d = .error err) : err = .outOfFuel := by
  induction fuel generalizing d with
  | zero =>
    rw [simplexPivot_zero] at h
    cases h
    rfl
  | succ fuel ih =>
    have hrowz := TreeMap.getElem?_eq_some_getElem hz
    cases he : (d[z].varMapSum.filter (fun _ c => c > 0)).minKey? with
    | none =>
      rw [simplexPivot_succ_of_optimal hrowz he] at h
      cases h
    | some e =>
      cases hl : simplexPivot.ratioTest z d e with
      | none =>
        rw [simplexPivot_succ_of_unbounded hrowz he hl] at h
        cases h
      | some l =>
        obtain ⟨d₁, hpiv, hf₁, -, rowz₁, hz₁, -⟩ := simplexPivot_step hf hrowz he hl
        rw [simplexPivot_succ_of_pivot hrowz he hl, hpiv, ok_bind] at h
        exact ih hf₁ (mem_of_getElem?_eq_some hz₁) h

end Loop

/-! ## The packaged results

What the two answers mean for the feasible points of the dictionary the run
started on. These, with `simplexPivot_error`, are the theorems the two phases
cite. -/

section Packaged

variable {fuel : Nat} {z : Var} {d : Dict}

/-- **The answer `some d'` is true: `d'` is optimal for `d`.** The run started
on a feasible dictionary `d` and returned `d'`. Then `d'` is feasible and has
the solutions of `d`; the objective variable has a row `rowz'` in it; the
basic solution of `d'` is a feasible point of `d` with the objective value
`rowz'.constant`; and no feasible point of `d` has a larger objective value. -/
theorem simplexPivot_optimal {d' : Dict} (hf : d.Feasible z)
    (h : simplexPivot fuel z d = .ok (some d')) :
    ∃ rowz', d'[z]? = some rowz' ∧ d'.Feasible z ∧ (∀ x, d'.Sat x ↔ d.Sat x) ∧
      d.FeasiblePoint z (d'.extend (fun _ => 0)) ∧
      d'.extend (fun _ => 0) z = rowz'.constant ∧
      ∀ y, d.FeasiblePoint z y → y z ≤ rowz'.constant := by
  obtain ⟨hf', hsat, rowz', hz', hopt⟩ := simplexPivot_some hf h
  exact ⟨rowz', hz', hf', hsat,
    (Dict.feasiblePoint_congr hsat _).mp hf'.feasiblePoint_extend_zero,
    d'.extend_zero_of_getElem?_eq_some hz',
    fun y hy => ((Dict.feasiblePoint_congr hsat y).mpr hy).le_constant hf'.wellFormed hz' hopt⟩

/-- **The answer `none` is true: the objective is unbounded on `d`.** The run
started on a feasible dictionary `d`. Then for every bound there is a feasible
point of `d` whose objective value is above it. -/
theorem simplexPivot_unbounded (hf : d.Feasible z) (h : simplexPivot fuel z d = .ok none) :
    ∀ bound, ∃ y, d.FeasiblePoint z y ∧ bound < y z := by
  obtain ⟨d', rowz', e, hf', hsat, hz', hpos, hray⟩ := simplexPivot_none hf h
  intro bound
  obtain ⟨y, hy, hlt⟩ := hf'.exists_feasiblePoint_gt hz' hpos hray bound
  exact ⟨y, (Dict.feasiblePoint_congr hsat y).mp hy, hlt⟩

end Packaged

end Linear.Simplex
