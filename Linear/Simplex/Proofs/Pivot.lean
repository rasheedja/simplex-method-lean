import Linear.Simplex.Solver.TwoPhase
import Linear.Simplex.Proofs.Dict

/-!
# `pivot` preserves the solutions of a dictionary

`pivot l e d` solves the row of the leaving variable `l` for the entering
variable `e` and substitutes the result into every other row. This file proves
that the new dictionary has the same solutions as the old one
(`pivot_sat_iff`), and that it is well-formed if the old one was
(`pivot_wellFormed`). Every later result about the solver reaches a new
dictionary only through `pivot`, and so only through these theorems.

## The main theorem

```
theorem pivot_sat_iff (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c)
    (hc0 : c ≠ 0) (hl : coeff row.varMapSum l = 0) (he : e ∉ d)
    (h : pivot l e d = .ok d') (x : Assignment) : d'.Sat x ↔ d.Sat x
```

It holds for every assignment `x`, feasible or not. The three side conditions
are each needed; `PivotCounterexamples` at the end of the file proves that the
statement without `hc0`, without `hl` and without `he` is false. `he` is needed
only for `d'.Sat x → d.Sat x`: the pivot overwrites the old row of `e`, so an
equation can be lost and no solution is (`pivot_sat_of_sat`).

The form the callers use is `pivot_sat_iff_of_wellFormed`, which takes
`d.WellFormed` in place of `hl` and `he`. The solver never tests whether the
entering variable is basic; under `WellFormed` it cannot be
(`Dict.WellFormed.not_mem_of_getElem?_eq_some`). An induction over the pivots
of a run therefore carries one invariant, `WellFormed`, and needs one fact per
step, `c ≠ 0`, which the selection of the pivot gives.

## How the proofs are organised

Throughout, `l` is the leaving variable, `e` the entering variable, `row` the
row of `l`, `c` the coefficient of `e` in `row`, and `p` a pivot row, in the
solver `pivot.pivotEnteringRow l e row c`.

1. **Inversion** (`pivot_eq_ok_iff`): a successful `pivot` is
   `pivot.updatedRows l e d (pivot.pivotEnteringRow l e row c)`. After this
   step no proof mentions `pivot` itself.
2. **Lookups** (`getElem?_updatedRows`, `mem_updatedRows`): the rows of
   `pivot.updatedRows l e d p`, for any `p`, with no hypothesis on `l`, `e` or
   `d`. So they also say what happens in the cases the solver never reaches:
   when `l = e`, the row of `l` is replaced by `p` and the other rows are
   substituted; when `e` is already basic, its old row is overwritten by `p`,
   and the new dictionary has one row fewer than the old one.
3. **Coefficients, constants and keys** of the two helpers
   `pivot.pivotEnteringRow` and `pivot.substitute`.
4. **Row values** (`value_pivotEnteringRow`, `value_substitute`): what the two
   helpers do to the value of a row. These use the lemma library only; nothing
   here unfolds `evalLinear` or `combineVarLitMapSums`.
5. **Solutions** (`sat_updatedRows_iff`, then `pivot_sat_iff`).
6. **Well-formedness** (`pivot_wellFormed`, `pivot_wellFormedKeys`), with no
   side condition at all.

## Conventions

* No lemma here is `@[simp]`. The lookups and the helper lemmas have no
  hypothesis, but they are used by name: as `simp` lemmas, a lookup next to
  `mem_updatedRows` is rewritten by core's `getElem?_pos` first and gets
  stuck.
* As in `Proofs/Dict.lean`: an argument that a hypothesis determines is
  implicit, and `Rat` arithmetic is closed by `grind` or a named `Rat.*`
  lemma.
* On the result of a map operation write `Dict.Sat (d.insert v row) x`, not
  `(d.insert v row).Sat x`; see the module doc of `Proofs/Dict.lean`.
-/

namespace Linear.Simplex

set_option autoImplicit false

open Std

/-! ## Inversion: when `pivot` succeeds, and with what -/

section Inversion

/-- `pivot` succeeds when the leaving variable has a row and the entering
variable is a key of that row, and the result is the updated rows. This is
also the lemma for "`pivot` does not fail here". -/
theorem pivot_eq_ok {l e : Var} {d : Dict} {row : DictValue} {c : SimplexNum}
    (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c) :
    pivot l e d = .ok (pivot.updatedRows l e d (pivot.pivotEnteringRow l e row c)) := by
  unfold pivot
  rw [hrow]
  simp only [hc]
  rfl

/-- The first error of `pivot`, with its message: the leaving variable has no
row. -/
theorem pivot_eq_error_basic (l e : Var) (d : Dict) (h : d[l]? = none) :
    pivot l e d = .error (.impossible "pivot: Basic variable not found in Dict") := by
  unfold pivot
  rw [h]
  rfl

/-- The second error of `pivot`, with its message: the entering variable is
not a key of the leaving row. -/
theorem pivot_eq_error_nonbasic (l e : Var) (d : Dict) (row : DictValue) (h : d[l]? = some row)
    (hc : row.varMapSum[e]? = none) :
    pivot l e d = .error (.impossible "pivot: non basic variable not found in basic row") := by
  unfold pivot
  rw [h]
  simp only [hc]
  rfl

/-- **Inversion.** `pivot` succeeds exactly when the leaving variable has a row
and the entering variable is a key of it, and then the result is
`pivot.updatedRows` with the pivot row `pivot.pivotEnteringRow`. -/
theorem pivot_eq_ok_iff (l e : Var) (d d' : Dict) :
    pivot l e d = .ok d' ↔
      ∃ row c, d[l]? = some row ∧ row.varMapSum[e]? = some c ∧
        d' = pivot.updatedRows l e d (pivot.pivotEnteringRow l e row c) := by
  constructor
  · intro h
    cases hrow : d[l]? with
    | none =>
      rw [pivot_eq_error_basic l e d hrow] at h
      cases h
    | some row =>
      cases hc : row.varMapSum[e]? with
      | none =>
        rw [pivot_eq_error_nonbasic l e d row hrow hc] at h
        cases h
      | some c =>
        rw [pivot_eq_ok hrow hc] at h
        cases h
        exact ⟨row, c, rfl, hc, rfl⟩
  · rintro ⟨row, c, hrow, hc, rfl⟩
    exact pivot_eq_ok hrow hc

/-- The inversion when the leaving row and the pivot coefficient are already
known: the result of a successful `pivot` is the updated rows. -/
theorem eq_updatedRows_of_pivot_eq_ok {l e : Var} {d d' : Dict} {row : DictValue}
    {c : SimplexNum} (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c)
    (h : pivot l e d = .ok d') :
    d' = pivot.updatedRows l e d (pivot.pivotEnteringRow l e row c) := by
  rw [pivot_eq_ok hrow hc] at h
  cases h
  rfl

end Inversion

/-! ## Lookups in the result

Stated on `pivot.updatedRows` for any pivot row `p`, with no hypothesis on `l`,
`e` or `d`. The forms for `pivot l e d = .ok d'` follow by the inversion and
are at the end of the section. -/

section Lookups

/-- The rows after a pivot: the pivot row at the entering variable, nothing at
the leaving variable, and elsewhere the old row with the pivot row substituted
in. The entering variable is tested first, so the formula is right when
`l = e` and when `e` was already basic. -/
theorem getElem?_updatedRows (l e : Var) (d : Dict) (p : DictValue) (v : Var) :
    (pivot.updatedRows l e d p)[v]?
      = if v = e then some p
        else if v = l then none else d[v]?.map (pivot.substitute e p) := by
  unfold pivot.updatedRows
  rw [TreeMap.getElem?_insert, TreeMap.getElem?_map, TreeMap.getElem?_erase]
  by_cases hve : v = e
  · subst hve
    simp only [compare_eq_iff_eq, ↓reduceIte]
  · by_cases hvl : v = l
    · subst hvl
      simp only [compare_eq_iff_eq, Ne.symm hve, hve, ↓reduceIte, Option.map_none]
    · simp only [compare_eq_iff_eq, Ne.symm hve, Ne.symm hvl, hve, hvl, ↓reduceIte]

/-- The row of the entering variable after a pivot is the pivot row. -/
theorem getElem?_updatedRows_self (l e : Var) (d : Dict) (p : DictValue) :
    (pivot.updatedRows l e d p)[e]? = some p := by
  rw [getElem?_updatedRows, ite_eq_left rfl]

/-- The rows after a pivot, read from the result: a row of the new dictionary
is the pivot row, at the entering variable, or an old row of another variable
than the leaving one with the pivot row substituted in. This is the form for a
proof that starts from a row of the new dictionary. -/
theorem getElem?_updatedRows_eq_some_iff (l e : Var) (d : Dict) (p : DictValue) (v : Var)
    (r : DictValue) :
    (pivot.updatedRows l e d p)[v]? = some r ↔
      (v = e ∧ r = p) ∨
        (v ≠ e ∧ v ≠ l ∧ ∃ r₀, d[v]? = some r₀ ∧ r = pivot.substitute e p r₀) := by
  rw [getElem?_updatedRows]
  by_cases hve : v = e
  · rw [ite_eq_left hve]
    constructor
    · intro h
      exact Or.inl ⟨hve, (Option.some.inj h).symm⟩
    · rintro (⟨_, rfl⟩ | ⟨hne, _⟩)
      · rfl
      · exact absurd hve hne
  · rw [ite_eq_right hve]
    by_cases hvl : v = l
    · rw [ite_eq_left hvl]
      constructor
      · intro h
        cases h
      · rintro (⟨h, _⟩ | ⟨_, hne, _⟩)
        · exact absurd h hve
        · exact absurd hvl hne
    · rw [ite_eq_right hvl, Option.map_eq_some_iff]
      constructor
      · rintro ⟨r₀, h₀, rfl⟩
        exact Or.inr ⟨hve, hvl, r₀, h₀, rfl⟩
      · rintro (⟨h, _⟩ | ⟨_, _, r₀, h₀, rfl⟩)
        · exact absurd h hve
        · exact ⟨r₀, h₀, rfl⟩

/-- The basic variables after a pivot: the entering variable, and the old
basic variables other than the leaving one. -/
theorem mem_updatedRows (l e : Var) (d : Dict) (p : DictValue) (v : Var) :
    v ∈ pivot.updatedRows l e d p ↔ v = e ∨ (v ∈ d ∧ v ≠ l) := by
  rw [TreeMap.mem_iff_isSome_getElem?, getElem?_updatedRows, TreeMap.mem_iff_isSome_getElem?]
  by_cases hve : v = e
  · simp only [hve, ↓reduceIte, Option.isSome_some, true_or]
  · by_cases hvl : v = l
    · subst hvl
      simp only [hve, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, ne_eq,
        not_true_eq_false, and_false, or_self]
    · simp only [hve, hvl, ↓reduceIte, Option.isSome_map, ne_eq, not_false_eq_true, and_true,
        false_or]

/-- The rows after a successful `pivot`: `getElem?_updatedRows` with the pivot
row of the solver. -/
theorem getElem?_of_pivot_eq_ok {l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum}
    (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c) (h : pivot l e d = .ok d')
    (v : Var) :
    d'[v]? = if v = e then some (pivot.pivotEnteringRow l e row c)
      else if v = l then none
      else d[v]?.map (pivot.substitute e (pivot.pivotEnteringRow l e row c)) := by
  rw [eq_updatedRows_of_pivot_eq_ok hrow hc h, getElem?_updatedRows]

/-- The basic variables after a successful `pivot`: the entering variable
comes in and the leaving variable goes out. -/
theorem mem_of_pivot_eq_ok {l e : Var} {d d' : Dict} (h : pivot l e d = .ok d') (v : Var) :
    v ∈ d' ↔ v = e ∨ (v ∈ d ∧ v ≠ l) := by
  obtain ⟨row, c, _, _, rfl⟩ := (pivot_eq_ok_iff l e d d').mp h
  exact mem_updatedRows l e d _ v

end Lookups

/-! ## Coefficients, constants and keys of the two helpers

What `pivot.pivotEnteringRow` and `pivot.substitute` do to a row, entry by
entry. None of these has a hypothesis: in Lean `a / 0 = 0`, so the formulas
hold for a pivot coefficient of 0 as well. -/

section Helpers

/-- The constant of the pivot row: the constant of the leaving row, divided by
the negated pivot coefficient. -/
theorem pivotEnteringRow_constant (l e : Var) (row : DictValue) (c : SimplexNum) :
    (pivot.pivotEnteringRow l e row c).constant = row.constant / (-c) := rfl

/-- The coefficients of the pivot row: the leaving variable gets `-1`, the
entering variable gets 0, the others keep their coefficient, and all are
divided by the negated pivot coefficient. -/
theorem coeff_pivotEnteringRow (l e : Var) (row : DictValue) (c : SimplexNum) (v : Var) :
    coeff (pivot.pivotEnteringRow l e row c).varMapSum v
      = (if v = l then -1 else if v = e then 0 else coeff row.varMapSum v) / (-c) := by
  unfold pivot.pivotEnteringRow pivot.filterOutEnteringVarTerm
  rw [coeff_map _ (pivot.pivotEnteringRow.divideByNegatedEnteringVariableCoeff c)
    (by rw [pivot.pivotEnteringRow.divideByNegatedEnteringVariableCoeff, Rat.div_def,
      Rat.zero_mul]),
    coeff_insert, coeff_erase, pivot.pivotEnteringRow.divideByNegatedEnteringVariableCoeff]
  by_cases hvl : v = l
  · subst hvl
    simp only [↓reduceIte]
  · by_cases hve : v = e
    · subst hve
      simp only [hvl, Ne.symm hvl, ↓reduceIte]
    · simp only [hvl, hve, Ne.symm hvl, Ne.symm hve, ↓reduceIte]

/-- The keys of the pivot row: the leaving variable, and the keys of the
leaving row other than the entering variable. So a pivot row mentions no
variable that the leaving row and the leaving variable did not. -/
theorem mem_pivotEnteringRow (l e : Var) (row : DictValue) (c : SimplexNum) (v : Var) :
    v ∈ (pivot.pivotEnteringRow l e row c).varMapSum ↔ v = l ∨ (v ∈ row.varMapSum ∧ v ≠ e) := by
  unfold pivot.pivotEnteringRow pivot.filterOutEnteringVarTerm
  rw [TreeMap.mem_map, TreeMap.mem_insert, TreeMap.mem_erase, compare_eq_iff_eq, ne_eq,
    compare_eq_iff_eq]
  constructor
  · rintro (h | ⟨h₁, h₂⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨h₂, fun h => h₁ h.symm⟩
  · rintro (h | ⟨h₁, h₂⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨fun h => h₂ h.symm, h₁⟩

/-- The constant of a row after substitution: it gains the constant of the
pivot row, times the row's coefficient of the entering variable. Both branches
of `pivot.substitute` are covered: in the `none` branch that coefficient
is 0. -/
theorem substitute_constant (e : Var) (p r : DictValue) :
    (pivot.substitute e p r).constant = r.constant + coeff r.varMapSum e * p.constant := by
  unfold pivot.substitute
  split
  · rename_i s hs
    rw [coeff_of_getElem?_eq_some hs]
    exact Rat.add_comm _ _
  · rename_i hs
    rw [coeff_of_getElem?_eq_none hs, Rat.zero_mul, Rat.add_zero]

/-- The coefficients of a row after substitution: each gains the coefficient
of the pivot row, times the row's coefficient of the entering variable, and
the row's own term in the entering variable is dropped. -/
theorem coeff_substitute (e : Var) (p r : DictValue) (v : Var) :
    coeff (pivot.substitute e p r).varMapSum v
      = coeff r.varMapSum e * coeff p.varMapSum v
        + (if v = e then 0 else coeff r.varMapSum v) := by
  unfold pivot.substitute pivot.filterOutEnteringVarTerm
  split
  · rename_i s hs
    rw [coeff_combineVarLitMapSums, coeff_map _ (fun c => s * c) (Rat.mul_zero s), coeff_erase,
      coeff_of_getElem?_eq_some hs]
    by_cases hve : v = e
    · subst hve
      simp only [↓reduceIte]
    · simp only [hve, Ne.symm hve, ↓reduceIte]
  · rename_i hs
    rw [coeff_of_getElem?_eq_none hs, Rat.zero_mul, Rat.zero_add]
    by_cases hve : v = e
    · subst hve
      rw [ite_eq_left rfl]
      exact coeff_of_getElem?_eq_none hs
    · rw [ite_eq_right hve]

/-- A key of a row after substitution is a key of the pivot row, or a key of
the old row other than the entering variable. Only this direction holds: in
the `none` branch of `pivot.substitute` the keys of the pivot row are not
added. -/
theorem mem_substitute {e : Var} {p r : DictValue} {v : Var}
    (h : v ∈ (pivot.substitute e p r).varMapSum) :
    v ∈ p.varMapSum ∨ (v ∈ r.varMapSum ∧ v ≠ e) := by
  unfold pivot.substitute pivot.filterOutEnteringVarTerm at h
  split at h
  · rw [mem_combineVarLitMapSums, TreeMap.mem_map, TreeMap.mem_erase, ne_eq,
      compare_eq_iff_eq] at h
    rcases h with h | ⟨h₁, h₂⟩
    · exact Or.inl h
    · exact Or.inr ⟨h₂, fun heq => h₁ heq.symm⟩
  · rename_i hs
    refine Or.inr ⟨h, fun heq => ?_⟩
    rw [heq] at h
    exact not_mem_of_getElem?_eq_none hs h

/-- The constants after a successful `pivot`: a row `r` other than the leaving
one and the entering variable's ends with the constant
`r.constant + coeff r.varMapSum e * (row.constant / (-c))`. Feasibility under
the ratio test, the increase of the objective and "a degenerate pivot changes
no constant" are each one inequality from this. -/
theorem pivot_constant {l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum}
    (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c)
    (h : pivot l e d = .ok d') {v : Var} {r : DictValue} (hv : d[v]? = some r)
    (hve : v ≠ e) (hvl : v ≠ l) :
    ∃ r', d'[v]? = some r' ∧
      r'.constant = r.constant + coeff r.varMapSum e * (row.constant / (-c)) := by
  refine ⟨pivot.substitute e (pivot.pivotEnteringRow l e row c) r, ?_, ?_⟩
  · rw [getElem?_of_pivot_eq_ok hrow hc h, ite_eq_right hve, ite_eq_right hvl, hv, Option.map_some]
  · rw [substitute_constant, pivotEnteringRow_constant]

end Helpers

/-! ## Row values

What the two helpers do to the value of a row. With these the main theorem is
a few lines: the pivot row is the leaving equation solved for the entering
variable, and substituting it into a row does not change the row's value at
any assignment that satisfies it. -/

section Values

/-- The value of the pivot row, with no hypothesis at all. The two lemmas
after this one are the forms to use; this one is for a pivot that does not
meet their hypotheses, as in the counterexamples at the end of the file. -/
theorem value_pivotEnteringRow (l e : Var) (row : DictValue) (c : SimplexNum) (x : Assignment) :
    (pivot.pivotEnteringRow l e row c).value x
      = (row.value x - coeff row.varMapSum e * x e
          + (-1 - (if e = l then 0 else coeff row.varMapSum l)) * x l) / (-c) := by
  simp only [DictValue.value, pivot.pivotEnteringRow, pivot.filterOutEnteringVarTerm,
    pivot.pivotEnteringRow.divideByNegatedEnteringVariableCoeff, evalLinear_map_div,
    evalLinear_insert, evalLinear_erase, coeff_erase]
  grind

/-- The value of the pivot row when `c` is the coefficient of the entering
variable in the leaving row and the leaving variable has coefficient 0 there:
the leaving equation `x l = row.value x`, solved for `x e`. It does not need
`c ≠ 0`: when `c = 0` both sides are 0. -/
theorem value_pivotEnteringRow_of_coeff_eq_zero {l e : Var} {row : DictValue} {c : SimplexNum}
    (x : Assignment) (hc : row.varMapSum[e]? = some c) (hl : coeff row.varMapSum l = 0) :
    (pivot.pivotEnteringRow l e row c).value x = (x l - (row.value x - c * x e)) / c := by
  rw [value_pivotEnteringRow, coeff_of_getElem?_eq_some hc, hl, ite_self]
  grind

/-- **The pivot row is the leaving equation solved for the entering variable.**
With a nonzero pivot coefficient, an assignment satisfies the leaving row
exactly when it satisfies the pivot row. -/
theorem value_pivotEnteringRow_iff {l e : Var} {row : DictValue} {c : SimplexNum}
    (x : Assignment) (hc : row.varMapSum[e]? = some c) (hc0 : c ≠ 0)
    (hl : coeff row.varMapSum l = 0) :
    x l = row.value x ↔ x e = (pivot.pivotEnteringRow l e row c).value x := by
  rw [value_pivotEnteringRow_of_coeff_eq_zero x hc hl]
  constructor
  · intro h
    have hnum : x l - (row.value x - c * x e) = x e * c := by grind
    rw [hnum, Rat.mul_div_cancel hc0]
  · intro h
    have hmul := Rat.div_mul_cancel (a := x l - (row.value x - c * x e)) hc0
    rw [← h] at hmul
    grind

/-- The value of a row after substitution: it changes by the row's coefficient
of the entering variable times the amount by which the assignment fails the
pivot equation `x e = p.value x`. Both branches of `pivot.substitute` are
covered. -/
theorem value_substitute (e : Var) (p r : DictValue) (x : Assignment) :
    (pivot.substitute e p r).value x
      = r.value x + coeff r.varMapSum e * (p.value x - x e) := by
  unfold pivot.substitute
  split
  · rename_i s hs
    simp only [DictValue.value, pivot.filterOutEnteringVarTerm, evalLinear_combineVarLitMapSums,
      evalLinear_map_mul_left, evalLinear_erase, coeff_of_getElem?_eq_some hs]
    grind
  · rename_i hs
    rw [coeff_of_getElem?_eq_none hs, Rat.zero_mul, Rat.add_zero]

/-- At an assignment that satisfies the pivot equation, substitution does not
change the value of a row. -/
theorem value_substitute_of_eq {e : Var} {p : DictValue} (r : DictValue) {x : Assignment}
    (h : x e = p.value x) : (pivot.substitute e p r).value x = r.value x := by
  rw [value_substitute, ← h, Rat.sub_self, Rat.mul_zero, Rat.add_zero]

end Values

/-! ## The main theorem: `pivot` preserves the solutions -/

section Solutions

/-- The solutions of the updated rows, for any pivot row `p` and with no
hypothesis: the pivot equation, and the old equations of every variable other
than the entering and the leaving one. The old row of the leaving variable is
replaced by the pivot equation, and an old row of the entering variable is
dropped. -/
theorem sat_updatedRows_iff (l e : Var) (d : Dict) (p : DictValue) (x : Assignment) :
    (pivot.updatedRows l e d p).Sat x ↔
      x e = p.value x ∧
        ∀ (v : Var) (r : DictValue), v ≠ e → v ≠ l → d[v]? = some r → x v = r.value x := by
  constructor
  · intro hs
    have hpe : x e = p.value x := hs e p (getElem?_updatedRows_self l e d p)
    refine ⟨hpe, fun v r hve hvl hv => ?_⟩
    rw [← value_substitute_of_eq r hpe]
    exact hs v _ ((getElem?_updatedRows_eq_some_iff l e d p v _).mpr
      (Or.inr ⟨hve, hvl, r, hv, rfl⟩))
  · rintro ⟨hpe, hrest⟩ v r hv
    rcases (getElem?_updatedRows_eq_some_iff l e d p v r).mp hv with
      ⟨rfl, rfl⟩ | ⟨hve, hvl, r₀, hr₀, rfl⟩
    · exact hpe
    · rw [value_substitute_of_eq r₀ hpe]
      exact hrest v r₀ hve hvl hr₀

/-- A solution of the dictionary is a solution of the pivoted one. This
direction does not need the entering variable to be non-basic. -/
theorem pivot_sat_of_sat {l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum}
    (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c) (hc0 : c ≠ 0)
    (hl : coeff row.varMapSum l = 0)
    (h : pivot l e d = .ok d') (x : Assignment) (hs : d.Sat x) : d'.Sat x := by
  rw [eq_updatedRows_of_pivot_eq_ok hrow hc h, sat_updatedRows_iff]
  exact ⟨(value_pivotEnteringRow_iff x hc hc0 hl).mp (hs l row hrow),
    fun v r _ _ hv => hs v r hv⟩

/-- A solution of the pivoted dictionary is a solution of the original one.
This direction needs `he`: if the entering variable was basic, its old row is
gone from the result (`PivotCounterexamples.he_needed`). -/
theorem sat_of_pivot_sat {l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum}
    (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c) (hc0 : c ≠ 0)
    (hl : coeff row.varMapSum l = 0) (he : e ∉ d)
    (h : pivot l e d = .ok d') (x : Assignment) (hs : d'.Sat x) : d.Sat x := by
  rw [eq_updatedRows_of_pivot_eq_ok hrow hc h, sat_updatedRows_iff] at hs
  obtain ⟨hpe, hrest⟩ := hs
  intro v r hv
  by_cases hvl : v = l
  · rw [hvl] at hv ⊢
    rw [hrow] at hv
    cases hv
    exact (value_pivotEnteringRow_iff x hc hc0 hl).mpr hpe
  · have hve : v ≠ e := fun heq => he (heq ▸ mem_of_getElem?_eq_some hv)
    exact hrest v r hve hvl hv

/-- **`pivot` preserves the solutions.** If `c`, the coefficient of the
entering variable in the leaving row, is nonzero, the leaving variable has
coefficient 0 in its own row and the entering variable is not basic, then the
pivoted dictionary has exactly the solutions of the original one. This is for
every assignment, feasible or not. Each of `hc0`, `hl`, `he` is needed; see
`PivotCounterexamples`. -/
theorem pivot_sat_iff {l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum}
    (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c) (hc0 : c ≠ 0)
    (hl : coeff row.varMapSum l = 0) (he : e ∉ d)
    (h : pivot l e d = .ok d') (x : Assignment) : d'.Sat x ↔ d.Sat x :=
  ⟨sat_of_pivot_sat hrow hc hc0 hl he h x, pivot_sat_of_sat hrow hc hc0 hl h x⟩

/-- **`pivot` preserves the solutions of a well-formed dictionary**, given
only a nonzero pivot coefficient. This is the form the callers use:
`WellFormed` gives `hl` and `he` of `pivot_sat_iff`, and the selection of the
pivot gives `c ≠ 0`. -/
theorem pivot_sat_iff_of_wellFormed {l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum}
    (hwf : d.WellFormed) (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c)
    (hc0 : c ≠ 0) (h : pivot l e d = .ok d') (x : Assignment) : d'.Sat x ↔ d.Sat x :=
  pivot_sat_iff hrow hc hc0 (hwf.coeff_self hrow) (hwf.not_mem_of_getElem?_eq_some hrow hc hc0) h x

end Solutions

/-! ## `pivot` preserves well-formedness

With no side condition: neither `c ≠ 0`, nor `e ∉ d`, nor `e ≠ l` is needed.
So `WellFormed` is an invariant of every sequence of successful pivots. -/

section WellFormed

/-- The updated rows are well-formed when the old dictionary is and the pivot
row has coefficient 0 at every variable that is basic afterwards. -/
theorem wellFormed_updatedRows {l e : Var} {d : Dict} {p : DictValue} (hwf : d.WellFormed)
    (hp : ∀ b, b ∈ pivot.updatedRows l e d p → coeff p.varMapSum b = 0) :
    (pivot.updatedRows l e d p).WellFormed := by
  intro v r hv b hb
  rcases (getElem?_updatedRows_eq_some_iff l e d p v r).mp hv with
    ⟨_, rfl⟩ | ⟨_, _, r₀, hr₀, rfl⟩
  · exact hp b hb
  · rw [coeff_substitute, hp b hb, Rat.mul_zero, Rat.zero_add]
    by_cases hbe : b = e
    · rw [ite_eq_left hbe]
    · rw [ite_eq_right hbe]
      rcases (mem_updatedRows l e d p b).mp hb with hb' | hb'
      · exact absurd hb' hbe
      · exact hwf v r₀ hr₀ b hb'.1

/-- **`pivot` preserves `WellFormed`**, with no other hypothesis. -/
theorem pivot_wellFormed {l e : Var} {d d' : Dict} (hwf : d.WellFormed)
    (h : pivot l e d = .ok d') : d'.WellFormed := by
  obtain ⟨row, c, hrow, hc, rfl⟩ := (pivot_eq_ok_iff l e d d').mp h
  refine wellFormed_updatedRows hwf fun b hb => ?_
  rw [coeff_pivotEnteringRow]
  by_cases hbl : b = l
  · -- the leaving variable is basic afterwards only when `l = e`; then `c` is the
    -- coefficient of `l` in its own row, which is 0, and the pivot row is the zero row
    rcases (mem_updatedRows l e d _ b).mp hb with hbe | ⟨_, hne⟩
    · have hc0 : c = 0 := by
        have hself := hwf.coeff_self hrow
        rw [← hbl, hbe, coeff_of_getElem?_eq_some hc] at hself
        exact hself
      rw [hc0, Rat.neg_zero, Rat.div_def, Rat.inv_zero, Rat.mul_zero]
    · exact absurd hbl hne
  · by_cases hbe : b = e
    · rw [ite_eq_right hbl, ite_eq_left hbe, Rat.div_def, Rat.zero_mul]
    · have hbd : b ∈ d := by
        rcases (mem_updatedRows l e d _ b).mp hb with hb' | hb'
        · exact absurd hb' hbe
        · exact hb'.1
      rw [ite_eq_right hbl, ite_eq_right hbe, hwf l row hrow b hbd, Rat.div_def, Rat.zero_mul]

/-- **`pivot` preserves the key-based invariant** too, again with no other
hypothesis: `pivot` erases the entering variable from every row it touches.
With `Dict.WellFormedKeys.wellFormed` this is a second proof of what
`pivot_wellFormed` says about the solver's dictionaries. -/
theorem pivot_wellFormedKeys {l e : Var} {d d' : Dict} (hwf : d.WellFormedKeys)
    (h : pivot l e d = .ok d') : d'.WellFormedKeys := by
  obtain ⟨row, c, hrow, hc, rfl⟩ := (pivot_eq_ok_iff l e d d').mp h
  have hlmem : l ∈ d := mem_of_getElem?_eq_some hrow
  -- with keys, the entering variable is not basic because it is a key of the leaving row
  have hed : e ∉ d := fun he => hwf l row hrow e he (mem_of_getElem?_eq_some hc)
  -- the pivot row has no key that is basic afterwards
  have hp : ∀ b, b ∈ pivot.updatedRows l e d (pivot.pivotEnteringRow l e row c) →
      b ∉ (pivot.pivotEnteringRow l e row c).varMapSum := by
    intro b hb hbp
    rw [mem_updatedRows] at hb
    rw [mem_pivotEnteringRow] at hbp
    rcases hb with hbe | ⟨hbd, hbl⟩
    · rcases hbp with hbl | ⟨_, hne⟩
      · exact hed (hbe ▸ hbl ▸ hlmem)
      · exact hne hbe
    · rcases hbp with hbl' | ⟨hbrow, _⟩
      · exact hbl hbl'
      · exact hwf l row hrow b hbd hbrow
  intro v r hv b hb hbr
  rcases (getElem?_updatedRows_eq_some_iff l e d _ v r).mp hv with
    ⟨_, rfl⟩ | ⟨_, _, r₀, hr₀, rfl⟩
  · exact hp b hb hbr
  · rcases mem_substitute hbr with hbp | ⟨hbr₀, hbe⟩
    · exact hp b hb hbp
    · rcases (mem_updatedRows l e d _ b).mp hb with hb' | ⟨hbd, _⟩
      · exact hbe hb'
      · exact hwf v r₀ hr₀ b hbd hbr₀

end WellFormed

/-! ## Each hypothesis of `pivot_sat_iff` is needed

For each of `hc0`, `hl` and `he`, a theorem that the statement of
`pivot_sat_iff` without it is false, with a small dictionary as the witness.
All three pivot on `l = 0`, `e = 1`. `decide` does not evaluate `Rat`
arithmetic on a dictionary, so each is a short proof from the lemmas above. -/

namespace PivotCounterexamples

/-- Lookup in a dictionary with one row. -/
theorem getElem?_singleRow (k : Var) (row : DictValue) (v : Var) :
    ((∅ : Dict).insert k row)[v]? = if v = k then some row else none := by
  rw [TreeMap.getElem?_insert, TreeMap.getElem?_emptyc]
  by_cases h : v = k
  · subst h
    simp only [compare_eq_iff_eq, ↓reduceIte]
  · simp only [compare_eq_iff_eq, Ne.symm h, h, ↓reduceIte]

/-- A dictionary with one row has one equation. -/
theorem sat_singleRow (k : Var) (row : DictValue) (x : Assignment) :
    Dict.Sat ((∅ : Dict).insert k row) x ↔ x k = row.value x := by
  constructor
  · intro hs
    exact hs k row (by rw [getElem?_singleRow, ite_eq_left rfl])
  · intro h v r hv
    rw [getElem?_singleRow] at hv
    by_cases hvk : v = k
    · rw [ite_eq_left hvk] at hv
      cases hv
      rw [hvk]
      exact h
    · rw [ite_eq_right hvk] at hv
      cases hv

/-- Pivoting a dictionary with one row on that row leaves one equation, the
pivot equation, whatever the pivot row is. -/
theorem sat_updatedRows_singleRow (l e : Var) (row p : DictValue) (x : Assignment) :
    (pivot.updatedRows l e ((∅ : Dict).insert l row) p).Sat x ↔ x e = p.value x := by
  rw [sat_updatedRows_iff]
  constructor
  · exact fun h => h.1
  · refine fun h => ⟨h, fun v r _ hvl hv => ?_⟩
    rw [getElem?_singleRow, ite_eq_right hvl] at hv
    cases hv

/-! ### `hc0`: the pivot coefficient is 0

The dictionary `x0 = 5 + 0 * x1`. Its solutions are the assignments with
`x0 = 5`. The pivot divides by 0 and gives the dictionary `x1 = 0`. -/

/-- The row `5 + 0 * x1`. -/
def rowC : DictValue := { varMapSum := (∅ : VarLitMapSum).insert 1 0, constant := 5 }

/-- The dictionary `x0 = 5 + 0 * x1`. -/
def dictC : Dict := (∅ : Dict).insert 0 rowC

/-- The leaving variable `x0` has the row `rowC`. -/
theorem dictC_getElem? : dictC[0]? = some rowC := TreeMap.getElem?_insert_self

/-- The entering variable `x1` is a key of the leaving row, with coefficient 0. -/
theorem rowC_getElem? : rowC.varMapSum[1]? = some 0 := TreeMap.getElem?_insert_self

/-- `hl` holds: the leaving variable has coefficient 0 in its row. -/
theorem rowC_coeff_leaving : coeff rowC.varMapSum 0 = 0 := by
  rw [rowC, coeff_insert, coeff_empty, ite_self]

/-- `he` holds: the entering variable is not basic. -/
theorem dictC_not_mem : 1 ∉ dictC := by
  apply not_mem_of_getElem?_eq_none
  rw [dictC, getElem?_singleRow, ite_eq_right (by decide)]

/-- The value of the leaving row: `5`, whatever `x1` is. -/
theorem rowC_value (x : Assignment) : rowC.value x = 5 := by
  rw [DictValue.value, rowC, evalLinear_singleton, Rat.zero_mul, Rat.add_zero]

/-- The value of the pivot row: `0`, because the pivot divides by 0. -/
theorem pivotRowC_value (x : Assignment) : (pivot.pivotEnteringRow 0 1 rowC 0).value x = 0 := by
  rw [value_pivotEnteringRow, Rat.neg_zero, Rat.div_def, Rat.inv_zero, Rat.mul_zero]

/-- Without `hc0`, a solution of the pivoted dictionary need not be a solution
of the original one: the zero assignment solves `x1 = 0` and not `x0 = 5`. -/
theorem hc0_needed_mp :
    ¬ ∀ (l e : Var) (d d' : Dict) (row : DictValue) (c : SimplexNum),
      d[l]? = some row → row.varMapSum[e]? = some c → coeff row.varMapSum l = 0 → e ∉ d →
      pivot l e d = .ok d' → ∀ x, d'.Sat x → d.Sat x := by
  intro H
  have hs := H 0 1 dictC _ rowC 0 dictC_getElem? rowC_getElem? rowC_coeff_leaving dictC_not_mem
    (pivot_eq_ok dictC_getElem? rowC_getElem?) (fun _ => 0)
    ((sat_updatedRows_singleRow 0 1 rowC _ _).mpr (pivotRowC_value (fun _ => 0)).symm)
  have h05 : (0 : SimplexNum) = 5 :=
    (hs 0 rowC dictC_getElem?).trans (rowC_value (fun _ => 0))
  exact absurd h05 (by decide)

/-- Without `hc0`, a solution of the original dictionary need not be a solution
of the pivoted one: `x0 = 5`, `x1 = 1` solves `x0 = 5` and not `x1 = 0`. -/
theorem hc0_needed_mpr :
    ¬ ∀ (l e : Var) (d d' : Dict) (row : DictValue) (c : SimplexNum),
      d[l]? = some row → row.varMapSum[e]? = some c → coeff row.varMapSum l = 0 → e ∉ d →
      pivot l e d = .ok d' → ∀ x, d.Sat x → d'.Sat x := by
  intro H
  have hs := H 0 1 dictC _ rowC 0 dictC_getElem? rowC_getElem? rowC_coeff_leaving dictC_not_mem
    (pivot_eq_ok dictC_getElem? rowC_getElem?) (fun v => if v = 0 then 5 else 1)
    ((sat_singleRow 0 rowC _).mpr (rowC_value (fun v => if v = 0 then 5 else 1)).symm)
  have h10 : (1 : SimplexNum) = 0 :=
    ((sat_updatedRows_singleRow 0 1 rowC _ _).mp hs).trans
      (pivotRowC_value (fun v => if v = 0 then 5 else 1))
  exact absurd h10 (by decide)

/-! ### `hl`: the leaving variable has a nonzero coefficient in its own row

The dictionary `x0 = x0 + x1`. Its solutions are the assignments with
`x1 = 0`. The pivot, with `c = 1`, gives the dictionary `x1 = x0`. -/

/-- The row `x0 + x1`. -/
def rowL : DictValue :=
  { varMapSum := ((∅ : VarLitMapSum).insert 0 1).insert 1 1, constant := 0 }

/-- The dictionary `x0 = x0 + x1`. -/
def dictL : Dict := (∅ : Dict).insert 0 rowL

/-- The leaving variable `x0` has the row `rowL`. -/
theorem dictL_getElem? : dictL[0]? = some rowL := TreeMap.getElem?_insert_self

/-- The entering variable `x1` is a key of the leaving row, with coefficient 1. -/
theorem rowL_getElem? : rowL.varMapSum[1]? = some 1 := TreeMap.getElem?_insert_self

/-- `he` holds: the entering variable is not basic. -/
theorem dictL_not_mem : 1 ∉ dictL := by
  apply not_mem_of_getElem?_eq_none
  rw [dictL, getElem?_singleRow, ite_eq_right (by decide)]

/-- The value of the leaving row: `x0 + x1`. -/
theorem rowL_value (x : Assignment) : rowL.value x = x 0 + x 1 := by
  rw [DictValue.value, rowL, evalLinear_insert, evalLinear_singleton, coeff_insert, coeff_empty,
    ite_eq_right (by decide)]
  grind

/-- The value of the pivot row: `x0`. -/
theorem pivotRowL_value (x : Assignment) : (pivot.pivotEnteringRow 0 1 rowL 1).value x = x 0 := by
  rw [value_pivotEnteringRow, rowL_value, ite_eq_right (by decide),
    coeff_of_getElem?_eq_some rowL_getElem?]
  have h0 : coeff rowL.varMapSum 0 = 1 := by
    rw [rowL, coeff_insert, ite_eq_right (by decide), coeff_insert, ite_eq_left rfl]
  rw [h0]
  grind

/-- Without `hl`, a solution of the pivoted dictionary need not be a solution
of the original one: `x0 = x1 = 1` solves `x1 = x0` and not `x0 = x0 + x1`. -/
theorem hl_needed_mp :
    ¬ ∀ (l e : Var) (d d' : Dict) (row : DictValue) (c : SimplexNum),
      d[l]? = some row → row.varMapSum[e]? = some c → c ≠ 0 → e ∉ d →
      pivot l e d = .ok d' → ∀ x, d'.Sat x → d.Sat x := by
  intro H
  have hs := H 0 1 dictL _ rowL 1 dictL_getElem? rowL_getElem? (by decide) dictL_not_mem
    (pivot_eq_ok dictL_getElem? rowL_getElem?) (fun _ => 1)
    ((sat_updatedRows_singleRow 0 1 rowL _ _).mpr (pivotRowL_value (fun _ => 1)).symm)
  have h12 : (1 : SimplexNum) = 1 + 1 :=
    (hs 0 rowL dictL_getElem?).trans (rowL_value (fun _ => 1))
  -- `decide` does not evaluate `1 + 1` on `Rat`
  grind

/-- Without `hl`, a solution of the original dictionary need not be a solution
of the pivoted one: `x0 = 1`, `x1 = 0` solves `x0 = x0 + x1` and not
`x1 = x0`. -/
theorem hl_needed_mpr :
    ¬ ∀ (l e : Var) (d d' : Dict) (row : DictValue) (c : SimplexNum),
      d[l]? = some row → row.varMapSum[e]? = some c → c ≠ 0 → e ∉ d →
      pivot l e d = .ok d' → ∀ x, d.Sat x → d'.Sat x := by
  intro H
  have hsat : dictL.Sat (fun v => if v = 0 then 1 else 0) := by
    refine (sat_singleRow 0 rowL _).mpr ?_
    rw [rowL_value]
    exact (Rat.add_zero 1).symm
  have hs := H 0 1 dictL _ rowL 1 dictL_getElem? rowL_getElem? (by decide) dictL_not_mem
    (pivot_eq_ok dictL_getElem? rowL_getElem?) (fun v => if v = 0 then 1 else 0) hsat
  have h01 : (0 : SimplexNum) = 1 :=
    ((sat_updatedRows_singleRow 0 1 rowL _ _).mp hs).trans
      (pivotRowL_value (fun v => if v = 0 then 1 else 0))
  exact absurd h01 (by decide)

/-! ### `he`: the entering variable is already basic

The dictionary `x0 = x1`, `x1 = 5`. Its only solutions have `x0 = x1 = 5`.
The pivot, with `c = 1`, gives the single row `x1 = x0`: the old row of `x1`
is overwritten. The other direction holds without `he` (`pivot_sat_of_sat`),
so there is one theorem here. -/

/-- The row `x1`. -/
def rowE0 : DictValue := { varMapSum := (∅ : VarLitMapSum).insert 1 1, constant := 0 }

/-- The row `5`. -/
def rowE1 : DictValue := { varMapSum := ∅, constant := 5 }

/-- The dictionary `x0 = x1`, `x1 = 5`. -/
def dictE : Dict := ((∅ : Dict).insert 0 rowE0).insert 1 rowE1

/-- Lookup in `dictE`: two rows. -/
theorem dictE_getElem? (v : Var) :
    dictE[v]? = if v = 1 then some rowE1 else if v = 0 then some rowE0 else none := by
  rw [dictE, TreeMap.getElem?_insert, getElem?_singleRow]
  by_cases h : v = 1
  · subst h
    simp only [compare_eq_iff_eq, ↓reduceIte]
  · simp only [compare_eq_iff_eq, Ne.symm h, h, ↓reduceIte]

/-- The leaving variable `x0` has the row `rowE0`. -/
theorem dictE_getElem?_zero : dictE[0]? = some rowE0 := by
  rw [dictE_getElem?, ite_eq_right (by decide), ite_eq_left rfl]

/-- The entering variable `x1` is basic, with the row `rowE1`. -/
theorem dictE_getElem?_one : dictE[1]? = some rowE1 := by
  rw [dictE_getElem?, ite_eq_left rfl]

/-- The entering variable `x1` is a key of the leaving row, with coefficient 1. -/
theorem rowE0_getElem? : rowE0.varMapSum[1]? = some 1 := TreeMap.getElem?_insert_self

/-- `hl` holds: the leaving variable has coefficient 0 in its row. -/
theorem rowE0_coeff_leaving : coeff rowE0.varMapSum 0 = 0 := by
  rw [rowE0, coeff_insert, coeff_empty, ite_eq_right (by decide)]

/-- Without `he`, a solution of the pivoted dictionary need not be a solution
of the original one: the zero assignment solves `x1 = x0` and not `x1 = 5`. -/
theorem he_needed :
    ¬ ∀ (l e : Var) (d d' : Dict) (row : DictValue) (c : SimplexNum),
      d[l]? = some row → row.varMapSum[e]? = some c → c ≠ 0 → coeff row.varMapSum l = 0 →
      pivot l e d = .ok d' → ∀ x, d'.Sat x → d.Sat x := by
  intro H
  have hsat : (pivot.updatedRows 0 1 dictE (pivot.pivotEnteringRow 0 1 rowE0 1)).Sat
      (fun _ => 0) := by
    rw [sat_updatedRows_iff]
    constructor
    · rw [DictValue.value_zero, pivotEnteringRow_constant, rowE0, Rat.div_def, Rat.zero_mul]
    · intro v r hv1 hv0 hv
      rw [dictE_getElem?, ite_eq_right hv1, ite_eq_right hv0] at hv
      cases hv
  have hs := H 0 1 dictE _ rowE0 1 dictE_getElem?_zero rowE0_getElem? (by decide)
    rowE0_coeff_leaving (pivot_eq_ok dictE_getElem?_zero rowE0_getElem?) (fun _ => 0) hsat
  have h05 : (0 : SimplexNum) = 5 :=
    (hs 1 rowE1 dictE_getElem?_one).trans (DictValue.value_zero rowE1)
  exact absurd h05 (by decide)

end PivotCounterexamples

end Linear.Simplex
