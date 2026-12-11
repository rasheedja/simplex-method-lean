import Linear.Simplex.Proofs.SimplexPivot

/-!
# Bland's rule: the identity, and one iteration of the loop

`simplexPivot` chooses its pivots by Bland's rule. The entering variable is
the least variable with a positive coefficient in the objective row. The
leaving variable is taken among the rows that limit the entering variable the
most, and is the least basic variable among those. `Proofs/SimplexPivot.lean`
proves that the answers of the loop are true and never uses which variable
was chosen. The choice is what makes the loop stop, and this file has the two
ingredients of that argument that are about one or two dictionaries: an
identity between the rows of one variable in two dictionaries with the same
solutions, and everything the argument reads off one iteration of the loop.

Nothing here mentions fuel, constraints or phases.

## What is proved

```
theorem Dict.coeff_eq_evalLinear_direction {d₁ d₂ : Dict} (h₁ : d₁.WellFormed)
    (hsat : ∀ x, d₁.Sat x → d₂.Sat x) {z : Var} {r₁ r₂ : DictValue}
    (hr₁ : d₁[z]? = some r₁) (hr₂ : d₂[z]? = some r₂) (e : Var) :
    coeff r₁.varMapSum e = evalLinear r₂.varMapSum (d₁.direction e)

theorem PivotStep.extend_zero_eq (hf : d.Feasible z) (h : PivotStep z d e l d')
    (hobj : d'.extend (fun _ => 0) z = d.extend (fun _ => 0) z) :
    d'.extend (fun _ => 0) = d.extend (fun _ => 0)
```

Both are steps of the termination proof, not end results.

## The definitions, for the proofs only

* `Dict.direction d e` is the direction of the ray of `e` in `d`: the
  assignment that says how fast each variable moves when the non-basic
  variable `e` grows and the other non-basic variables stay 0. It is a
  definition for the proofs of this file. No main theorem mentions it, and a
  later file should not either.
* `PivotStep z d e l d'` says that the loop of `simplexPivot`, with objective
  variable `z`, pivots on the dictionary `d`: it selects `e` to enter and `l`
  to leave, and goes on with `d'`. It is a definition for the proofs of this
  file and of `Proofs/SimplexPivotTermination.lean` only. No main theorem
  mentions it, and a later file should not either.

`PivotStep` is a statement about the solver's own functions (the selection
`minKey?` of a `filter`, `simplexPivot.ratioTest`, `pivot`), with the
hypotheses of the conditional equation `simplexPivot_succ_of_pivot` of
`Proofs/Fuel.lean`. It is not a second description of the loop that would
have to be kept in step with the solver.

## How the proofs are organised

A row reads `x_b = constant + Σ coeff · x_j`, and the row of the objective
variable `z` is the objective, which the loop maximises. Throughout, `e` is
the entering variable and `l` the leaving variable.

1. **The direction of a ray, and Bland's identity.** The points of the ray of
   `e` in `d` are the basic solution plus `t` times `d.direction e`
   (`Dict.extend_single_eq_add_mul`). Let `z` be basic in `d₁` and in `d₂`,
   with rows `r₁` and `r₂`, and let every solution of `d₁` solve `d₂`. The
   identity says that the coefficient of `e` in `r₁` is the value of the
   expression of `r₂` at the direction of the ray of `e` in `d₁`. In the usual
   notation, with `c` the coefficients of `r₁`, `c*` those of `r₂`, `B` the
   basis of `d₁` and `a_ie` the coefficient of `e` in the row of `i` in `d₁`:
   `c_e = c*_e + Σ_{i ∈ B} c*_i a_ie`. The proof evaluates the equation of `z`
   in `d₂` at two solutions of `d₁`, the basic solution and the point of the
   ray at `t = 1`, and subtracts. Neither point need be non-negative, which is
   why `Dict.Sat` has no sign condition. The argument uses the identity as a
   sign fact (`Dict.exists_mul_direction_pos`): if `c_e > 0` then some
   variable `v` has `c*_v · (d₁.direction e) v > 0`.
2. **One pivoting iteration.** Bland's rule, as two statements about signs of
   `coeff` (`PivotStep.entering`, `PivotStep.leaving`); the basis after the
   iteration (`PivotStep.mem_iff`, and four lemmas that say on which side of
   it `e` and `l` are basic); feasibility and the solutions are kept
   (`PivotStep.feasible`, `PivotStep.sat_iff`); and the
   constants (`PivotStep.constants`): the new row of `e` has constant `t ≥ 0`,
   the length of the step, and the objective constant grows by `c_e · t` with
   `c_e > 0`. So the objective value of the basic solution does not decrease
   (`PivotStep.objective_le`), and if it did not change then `t = 0` and the
   basic solution is the same point (`PivotStep.extend_zero_eq`).

After the second section no proof mentions `simplexPivot.ratioTest`, `minKey?`
or `pivot`.

## Conventions

* No lemma here is `@[simp]`: each is used by name.
* As in `Proofs/SimplexPivot.lean`: an argument that a hypothesis determines
  is implicit, and `Rat` arithmetic is closed by `grind` or a named `Rat.*`
  lemma. The signs of products, which `grind` does not decide, come from
  `Rat.mul_nonneg` and the section `RatMulSign` of `Proofs/MapLemmas.lean`.
* Nothing of the solver is unfolded: not `simplexPivot`, not
  `simplexPivot.ratioTest`, not `pivot`, and not `Dict.extend`. The proofs use
  the lemmas of `Proofs/SimplexPivot.lean`, `Proofs/Pivot.lean` and
  `Proofs/Dict.lean`.
* The basic solution of `d` is written `d.extend (fun _ => 0)` and the point
  of the ray of `e` at `t` is `d.extend (fun w => if w = e then t else 0)`, as
  in `Proofs/Dict.lean`.
-/

namespace Linear.Simplex

set_option autoImplicit false

open Std

/-! ## The direction of a ray, and Bland's identity

The ray of a variable `e` in a dictionary `d` is the set of points
`d.extend (fun w => if w = e then t else 0)`. It is a line: the basic solution
plus `t` times a direction that does not depend on `t`. -/

section Direction

/-- The direction of the ray of `e` in `d`: how fast each variable moves when
the non-basic variable `e` grows and the other non-basic variables stay 0. A
basic variable moves by its row's coefficient of `e`; `e` itself moves by 1; no
other variable moves. For the proofs of this file only. -/
def Dict.direction (dict : Dict) (e : Var) : Assignment :=
  fun var => match dict[var]? with
    | some row => coeff row.varMapSum e
    | none => if var = e then 1 else 0

/-- The direction at a basic variable: its row's coefficient of `e`. -/
theorem Dict.direction_of_getElem?_eq_some (d : Dict) (e : Var) {v : Var} {row : DictValue}
    (h : d[v]? = some row) : d.direction e v = coeff row.varMapSum e := by
  simp only [Dict.direction, h]

/-- The direction at a variable that is not basic: 1 at `e`, 0 elsewhere. -/
theorem Dict.direction_of_not_mem (d : Dict) (e : Var) {v : Var} (hv : v ∉ d) :
    d.direction e v = if v = e then 1 else 0 := by
  simp only [Dict.direction, TreeMap.getElem?_eq_none hv]

/-- The points of the ray of `e`: the basic solution plus `t` times the
direction. -/
theorem Dict.extend_single_eq_add_mul (d : Dict) (e : Var) (t : SimplexNum) :
    d.extend (fun w => if w = e then t else 0)
      = fun v => d.extend (fun _ => 0) v + t * d.direction e v := by
  funext v
  cases hv : d[v]? with
  | none =>
    rw [d.extend_of_getElem?_eq_none _ hv, d.extend_of_getElem?_eq_none _ hv,
      d.direction_of_not_mem e (not_mem_of_getElem?_eq_none hv)]
    by_cases hve : v = e
    · simp only [hve, ↓reduceIte]
      grind
    · simp only [hve, ↓reduceIte]
      grind
  | some row =>
    rw [d.extend_single_of_getElem?_eq_some e t hv, d.extend_zero_of_getElem?_eq_some hv,
      d.direction_of_getElem?_eq_some e hv]
    grind

/-- **Bland's identity.** Let `z` be basic in two dictionaries, with rows `r₁`
in `d₁` and `r₂` in `d₂`, and let every solution of `d₁` solve `d₂`. Then the
coefficient of `e` in `r₁` is the value of the expression of `r₂` at the
direction of the ray of `e` in `d₁`. In the usual notation, with `B` the basis
of `d₁`: `c_e = c*_e + Σ_{i ∈ B} c*_i a_ie` (the first term only when `e` is
not basic in `d₁`).

The two points compared, the basic solution of `d₁` and the point of the ray at
`t = 1`, are solutions of `d₁` and need not be non-negative. -/
theorem Dict.coeff_eq_evalLinear_direction {d₁ d₂ : Dict} (h₁ : d₁.WellFormed)
    (hsat : ∀ x, d₁.Sat x → d₂.Sat x) {z : Var} {r₁ r₂ : DictValue}
    (hr₁ : d₁[z]? = some r₁) (hr₂ : d₂[z]? = some r₂) (e : Var) :
    coeff r₁.varMapSum e = evalLinear r₂.varMapSum (d₁.direction e) := by
  have h0 := hsat _ (Dict.sat_extend h₁ (fun _ => 0)) z r₂ hr₂
  have h1 := hsat _ (Dict.sat_extend h₁ (fun w => if w = e then 1 else 0)) z r₂ hr₂
  rw [d₁.extend_single_eq_add_mul e 1, DictValue.value_add_mul, ← h0] at h1
  dsimp only at h1
  rw [d₁.extend_zero_of_getElem?_eq_some hr₁, d₁.direction_of_getElem?_eq_some e hr₁] at h1
  grind

/-- **Bland's identity, as the sign fact the termination proof uses.** If the
coefficient of `e` in the row of `z` in `d₁` is positive, then some variable
`v` has a coefficient in the row of `z` in `d₂` whose product with the
direction of the ray of `e` in `d₁` at `v` is positive. -/
theorem Dict.exists_mul_direction_pos {d₁ d₂ : Dict} (h₁ : d₁.WellFormed)
    (hsat : ∀ x, d₁.Sat x → d₂.Sat x) {z e : Var} {r₁ r₂ : DictValue}
    (hr₁ : d₁[z]? = some r₁) (hr₂ : d₂[z]? = some r₂) (hpos : 0 < coeff r₁.varMapSum e) :
    ∃ v, 0 < coeff r₂.varMapSum v * d₁.direction e v := by
  rw [Dict.coeff_eq_evalLinear_direction h₁ hsat hr₁ hr₂ e] at hpos
  exact exists_mul_pos_of_evalLinear_pos _ _ hpos

end Direction

/-! ## One pivoting iteration of the loop

`PivotStep z d e l d'` says that the loop of `simplexPivot`, on the dictionary
`d`, pivots: it selects `e` to enter and `l` to leave, and goes on with `d'`.
The lemmas of this section are everything the termination proof reads off one
iteration; after them no proof mentions `simplexPivot.ratioTest`, `minKey?` or
`pivot`. -/

section PivotStep

/-- **The entering variable is the least improving one.** A variable with a
positive coefficient in the objective row is not below the selected one. This
is `le_of_minKey?_filter_eq_some` for the test of `simplexPivot`, read as a
sign of `coeff`; `Proofs/SimplexPivot.lean` has the two companions that do not
depend on Bland's rule. -/
theorem le_of_coeff_pos_of_minKey?_filter_eq_some {expr : VarLitMapSum} {e : Var}
    (h : (expr.filter (fun _ c => c > 0)).minKey? = some e) {v : Var} (hv : 0 < coeff expr v) :
    e ≤ v :=
  le_of_minKey?_filter_eq_some expr _ e h v _
    (getElem?_eq_some_coeff_of_coeff_ne_zero (Rat.ne_of_gt hv)) (decide_eq_true hv)

/-- One iteration of the loop of `simplexPivot` that pivots: on the dictionary
`d` the solver selects `e` to enter and `l` to leave, the pivot succeeds, and
the loop goes on with `d'`. For the proofs of `Proofs/Bland.lean` and
`Proofs/SimplexPivotTermination.lean` only. -/
def PivotStep (z : Var) (d : Dict) (e l : Var) (d' : Dict) : Prop :=
  ∃ rowz, d[z]? = some rowz ∧ (rowz.varMapSum.filter (fun _ c => c > 0)).minKey? = some e ∧
    simplexPivot.ratioTest z d e = some l ∧ pivot l e d = .ok d'

variable {z e l : Var} {d d' : Dict}

/-- **The entering variable (Bland's rule, first half).** It has a positive
coefficient in the objective row, and no variable below it has one. -/
theorem PivotStep.entering (h : PivotStep z d e l d') :
    ∃ rowz, d[z]? = some rowz ∧ 0 < coeff rowz.varMapSum e ∧
      ∀ v, 0 < coeff rowz.varMapSum v → e ≤ v := by
  obtain ⟨rowz, hz, he, -, -⟩ := h
  exact ⟨rowz, hz, coeff_pos_of_minKey?_filter_eq_some he,
    fun v hv => le_of_coeff_pos_of_minKey?_filter_eq_some he hv⟩

/-- **The leaving variable (Bland's rule, second half).** This is
`ratioTest_eq_some`: the row of `l` limits `e`, its ratio is the least, and
among the rows of least ratio `l` is the least variable. -/
theorem PivotStep.leaving (h : PivotStep z d e l d') :
    l ≠ z ∧ ∃ row, d[l]? = some row ∧ coeff row.varMapSum e < 0 ∧ 0 ≤ row.constant ∧
      ∀ (v : Var) (r : DictValue), v ≠ z → d[v]? = some r → coeff r.varMapSum e < 0 →
        0 ≤ r.constant →
        row.constant / (-coeff row.varMapSum e) ≤ r.constant / (-coeff r.varMapSum e) ∧
        (row.constant / (-coeff row.varMapSum e) = r.constant / (-coeff r.varMapSum e) →
          l ≤ v) := by
  obtain ⟨-, -, -, hl, -⟩ := h
  exact ratioTest_eq_some hl

/-- The basis after the iteration: the entering variable comes in and the
leaving variable goes out. -/
theorem PivotStep.mem_iff (h : PivotStep z d e l d') (v : Var) :
    v ∈ d' ↔ v = e ∨ (v ∈ d ∧ v ≠ l) := by
  obtain ⟨-, -, -, -, hpiv⟩ := h
  exact mem_of_pivot_eq_ok hpiv v

/-- The leaving variable is basic. -/
theorem PivotStep.leaving_mem (h : PivotStep z d e l d') : l ∈ d := by
  obtain ⟨-, row, hrow, -⟩ := h.leaving
  exact mem_of_getElem?_eq_some hrow

/-- The entering variable is not basic, in a well-formed dictionary: it has a
nonzero coefficient in the objective row. -/
theorem PivotStep.entering_not_mem (hwf : d.WellFormed) (h : PivotStep z d e l d') : e ∉ d := by
  obtain ⟨rowz, hz, hpos, -⟩ := h.entering
  exact hwf.not_mem_of_coeff_ne_zero hz (Rat.ne_of_gt hpos)

/-- The entering variable is basic after the iteration. -/
theorem PivotStep.entering_mem (h : PivotStep z d e l d') : e ∈ d' :=
  (h.mem_iff e).mpr (Or.inl rfl)

/-- The leaving variable is not basic after the iteration, in a well-formed
dictionary. -/
theorem PivotStep.leaving_not_mem (hwf : d.WellFormed) (h : PivotStep z d e l d') : l ∉ d' := by
  intro hl
  rcases (h.mem_iff l).mp hl with hle | ⟨-, hne⟩
  · exact h.entering_not_mem hwf (hle ▸ h.leaving_mem)
  · exact hne rfl

/-- The iteration keeps the dictionary feasible. -/
theorem PivotStep.feasible (hf : d.Feasible z) (h : PivotStep z d e l d') : d'.Feasible z := by
  obtain ⟨rowz, hz, he, hl, hpiv⟩ := h
  obtain ⟨d'', hpiv', hf', -⟩ := simplexPivot_step hf hz he hl
  rw [hpiv] at hpiv'
  cases hpiv'
  exact hf'

/-- The iteration keeps the solutions, feasible or not. -/
theorem PivotStep.sat_iff (hf : d.Feasible z) (h : PivotStep z d e l d') (x : Assignment) :
    d'.Sat x ↔ d.Sat x := by
  obtain ⟨rowz, hz, he, hl, hpiv⟩ := h
  obtain ⟨d'', hpiv', -, hsat, -⟩ := simplexPivot_step hf hz he hl
  rw [hpiv] at hpiv'
  cases hpiv'
  exact hsat x

/-- **The constants of one iteration.** The new row of the entering variable
has a non-negative constant, the length of the step; the objective row is
still there, and its constant grew by the step times the (positive)
coefficient of the entering variable. -/
theorem PivotStep.constants (hf : d.Feasible z) (h : PivotStep z d e l d') :
    ∃ rowz rowz' rowe', d[z]? = some rowz ∧ d'[z]? = some rowz' ∧ d'[e]? = some rowe' ∧
      0 < coeff rowz.varMapSum e ∧ 0 ≤ rowe'.constant ∧
      rowz'.constant = rowz.constant + coeff rowz.varMapSum e * rowe'.constant := by
  have hed := h.entering_not_mem hf.wellFormed
  obtain ⟨rowz, hz, he, hl, hpiv⟩ := h
  obtain ⟨hlz, row, hrow, hcneg, hconst, -⟩ := ratioTest_eq_some hl
  have hc := getElem?_eq_some_coeff_of_coeff_ne_zero (Rat.ne_of_lt hcneg)
  have hze : z ≠ e := fun heq => hed (heq ▸ mem_of_getElem?_eq_some hz)
  obtain ⟨rowz', hz', hconst'⟩ := pivot_constant hrow hc hpiv hz hze (Ne.symm hlz)
  refine ⟨rowz, rowz', pivot.pivotEnteringRow l e row (coeff row.varMapSum e), hz, hz', ?_,
    coeff_pos_of_minKey?_filter_eq_some he, ?_, ?_⟩
  · rw [getElem?_of_pivot_eq_ok hrow hc hpiv, ite_eq_left rfl]
  · rw [pivotEnteringRow_constant]
    exact div_nonneg_of_pos hconst (by grind)
  · rw [hconst', pivotEnteringRow_constant]

/-- The objective value of the basic solution does not decrease. -/
theorem PivotStep.objective_le (hf : d.Feasible z) (h : PivotStep z d e l d') :
    d.extend (fun _ => 0) z ≤ d'.extend (fun _ => 0) z := by
  obtain ⟨rowz, rowz', rowe', hz, hz', -, hpos, hstep, hconst⟩ := h.constants hf
  rw [d.extend_zero_of_getElem?_eq_some hz, d'.extend_zero_of_getElem?_eq_some hz', hconst]
  have hgain := Rat.mul_nonneg (Rat.le_of_lt hpos) hstep
  grind

/-- **A degenerate iteration does not move the basic solution.** If the
objective value of the basic solution did not change, the step had length 0,
so the basic solution is the same point. -/
theorem PivotStep.extend_zero_eq (hf : d.Feasible z) (h : PivotStep z d e l d')
    (hobj : d'.extend (fun _ => 0) z = d.extend (fun _ => 0) z) :
    d'.extend (fun _ => 0) = d.extend (fun _ => 0) := by
  obtain ⟨rowz, rowz', rowe', hz, hz', he', hpos, -, hconst⟩ := h.constants hf
  rw [d.extend_zero_of_getElem?_eq_some hz, d'.extend_zero_of_getElem?_eq_some hz', hconst] at hobj
  have hstep : rowe'.constant = 0 := by grind
  refine Dict.eq_of_sat_of_agree hf.wellFormed
    ((h.sat_iff hf _).mp (Dict.sat_extend (h.feasible hf).wellFormed _))
    (Dict.sat_extend hf.wellFormed _) fun v hv => ?_
  rw [d.extend_zero_of_not_mem hv]
  by_cases hve : v = e
  · rw [hve, d'.extend_zero_of_getElem?_eq_some he', hstep]
  · exact d'.extend_zero_of_not_mem fun hv' =>
      ((h.mem_iff v).mp hv').elim hve fun hvd => hv hvd.1

end PivotStep

end Linear.Simplex
