import Linear

/-!
Plan review round 1 (proof/pivot), point 1 (truth): the plan's definitions, and
its items 1 to 7 proved from the lemma library at a7cfde0.

    nix develop -c lake env lean docs/process/proof-pivot/scratch/Pivot.lean

Expected: no errors, no warnings; the `#print axioms` lines at the end.
-/

set_option autoImplicit false

namespace Linear.Simplex

open Std

/-! ## The plan's definitions. `WellFormed` has binder types added: verbatim it does not
elaborate (`Verbatim.lean`). -/

/-- The right-hand side of a row at `x`: `constant + varMapSum(x)`. -/
def DictValue.value (row : DictValue) (x : Assignment) : SimplexNum :=
  row.constant + evalLinear row.varMapSum x

/-- `x` satisfies every equation `basicVar = row` of the dictionary. -/
def Dict.Sat (dict : Dict) (x : Assignment) : Prop :=
  ∀ var row, dict[var]? = some row → x var = row.value x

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

/-! ## Item 1: inversion -/

theorem pivot_eq_ok_iff (l e : Var) (d d' : Dict) :
    pivot l e d = .ok d' ↔
      ∃ row c, d[l]? = some row ∧ row.varMapSum[e]? = some c ∧
        d' = pivot.updatedRows l e d (pivot.pivotEnteringRow l e row c) := by
  unfold pivot
  split
  · rename_i hrow
    constructor
    · intro h; cases h
    · rintro ⟨_, _, h, _⟩; rw [hrow] at h; cases h
  · rename_i row hrow
    split
    · rename_i c hc
      constructor
      · intro h
        cases h
        exact ⟨row, c, hrow, hc, rfl⟩
      · rintro ⟨row', c', h, hc', rfl⟩
        rw [hrow] at h
        cases h
        rw [hc] at hc'
        cases hc'
        rfl
    · rename_i hc
      constructor
      · intro h; cases h
      · rintro ⟨row', c, h, hc', _⟩
        rw [hrow] at h
        cases h
        rw [hc] at hc'
        cases hc'

theorem pivot_eq_error_basic (l e : Var) (d : Dict) (h : d[l]? = none) :
    pivot l e d = .error (.impossible "pivot: Basic variable not found in Dict") := by
  unfold pivot
  rw [h]
  rfl

theorem pivot_eq_error_nonbasic (l e : Var) (d : Dict) (row : DictValue) (h : d[l]? = some row)
    (hc : row.varMapSum[e]? = none) :
    pivot l e d = .error (.impossible "pivot: non basic variable not found in basic row") := by
  unfold pivot
  rw [h]
  simp only [hc]
  rfl

/-! ## Item 2: lookups in the result. No hypothesis on `l`, `e`, `d`. -/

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

theorem mem_updatedRows (l e : Var) (d : Dict) (p : DictValue) (v : Var) :
    v ∈ pivot.updatedRows l e d p ↔ v = e ∨ (v ∈ d ∧ v ≠ l) := by
  rw [TreeMap.mem_iff_isSome_getElem?, getElem?_updatedRows, TreeMap.mem_iff_isSome_getElem?]
  by_cases hve : v = e
  · simp [hve]
  · by_cases hvl : v = l
    · subst hvl
      simp [hve]
    · simp [hve, hvl]

/-! ## Coefficients and constants of the two helpers (not in the plan; see the review) -/

theorem pivotEnteringRow_constant (l e : Var) (row : DictValue) (c : SimplexNum) :
    (pivot.pivotEnteringRow l e row c).constant = row.constant / (-c) := rfl

theorem coeff_pivotEnteringRow (l e : Var) (row : DictValue) (c : SimplexNum) (v : Var) :
    coeff (pivot.pivotEnteringRow l e row c).varMapSum v
      = (if v = l then -1 else if v = e then 0 else coeff row.varMapSum v) / (-c) := by
  unfold pivot.pivotEnteringRow pivot.filterOutEnteringVarTerm
  rw [coeff_map _ (pivot.pivotEnteringRow.divideByNegatedEnteringVariableCoeff c)
    (by rw [pivot.pivotEnteringRow.divideByNegatedEnteringVariableCoeff, Rat.div_def,
      Rat.zero_mul]),
    coeff_insert, coeff_erase, pivot.pivotEnteringRow.divideByNegatedEnteringVariableCoeff]
  by_cases hvl : l = v
  · simp [hvl]
  · by_cases hve : e = v
    · simp [hvl, hve, Ne.symm hvl]
    · simp [hvl, hve, Ne.symm hvl, Ne.symm hve]

theorem substitute_constant (e : Var) (p r : DictValue) :
    (pivot.substitute e p r).constant = r.constant + coeff r.varMapSum e * p.constant := by
  unfold pivot.substitute
  split
  · rename_i s hs
    rw [coeff_of_getElem?_eq_some hs]
    grind
  · rename_i hs
    rw [coeff_of_getElem?_eq_none hs]
    grind

theorem coeff_substitute (e : Var) (p r : DictValue) (v : Var) :
    coeff (pivot.substitute e p r).varMapSum v
      = coeff r.varMapSum e * coeff p.varMapSum v
        + (if v = e then 0 else coeff r.varMapSum v) := by
  unfold pivot.substitute pivot.filterOutEnteringVarTerm
  split
  · rename_i s hs
    rw [coeff_combineVarLitMapSums, coeff_map _ (fun c => s * c) (Rat.mul_zero s), coeff_erase,
      coeff_of_getElem?_eq_some hs]
    by_cases hve : e = v
    · simp [hve]
    · simp [hve, Ne.symm hve]
  · rename_i hs
    have h0 := coeff_of_getElem?_eq_none hs
    rw [h0]
    by_cases hve : v = e
    · simp only [hve, ↓reduceIte, h0]; grind
    · simp only [hve, ↓reduceIte]; grind

/-! ## Item 3: row values -/

/-- The unconditional form: no hypothesis at all. -/
theorem value_pivotEnteringRow (l e : Var) (row : DictValue) (c : SimplexNum) (x : Assignment) :
    (pivot.pivotEnteringRow l e row c).value x
      = (row.value x - coeff row.varMapSum e * x e
          + (-1 - (if e = l then 0 else coeff row.varMapSum l)) * x l) / (-c) := by
  simp only [DictValue.value, pivot.pivotEnteringRow, pivot.filterOutEnteringVarTerm,
    pivot.pivotEnteringRow.divideByNegatedEnteringVariableCoeff, evalLinear_map_div,
    evalLinear_insert, evalLinear_erase, coeff_erase]
  grind

/-- The plan's form. It needs `hc` and `hl`, and does **not** need `c ≠ 0`. -/
theorem value_pivotEnteringRow_plan (l e : Var) (row : DictValue) (c : SimplexNum)
    (x : Assignment) (hc : row.varMapSum[e]? = some c) (hl : coeff row.varMapSum l = 0) :
    (pivot.pivotEnteringRow l e row c).value x = (x l - (row.value x - c * x e)) / c := by
  rw [value_pivotEnteringRow, coeff_of_getElem?_eq_some hc, hl]
  simp only [ite_self]
  grind

/-- The point of the first bullet of item 3. -/
theorem value_pivotEnteringRow_iff (l e : Var) (row : DictValue) (c : SimplexNum)
    (x : Assignment) (hc : row.varMapSum[e]? = some c) (hc0 : c ≠ 0)
    (hl : coeff row.varMapSum l = 0) :
    x e = (pivot.pivotEnteringRow l e row c).value x ↔ x l = row.value x := by
  rw [value_pivotEnteringRow_plan l e row c x hc hl]
  constructor
  · intro h
    have h2 := Rat.div_mul_cancel (a := x l - (row.value x - c * x e)) hc0
    rw [← h] at h2
    grind
  · intro h
    rw [← h]
    have h2 : (x l - (x l - c * x e)) / c = x e := by
      have : x l - (x l - c * x e) = x e * c := by grind
      rw [this, Rat.mul_div_cancel hc0]
    exact h2.symm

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
    rw [coeff_of_getElem?_eq_none hs]
    grind

/-! ## Item 4: the main theorem, as the plan states it -/

/-- One direction needs neither `he` nor anything about `e` being basic. -/
theorem pivot_sat_of_sat {l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum}
    (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c) (hc0 : c ≠ 0)
    (hl : coeff row.varMapSum l = 0)
    (h : pivot l e d = .ok d') (x : Assignment) (hs : d.Sat x) : d'.Sat x := by
  obtain ⟨row', c', hrow', hc', rfl⟩ := (pivot_eq_ok_iff l e d d').mp h
  rw [hrow] at hrow'; cases hrow'
  rw [hc] at hc'; cases hc'
  have hpe : x e = (pivot.pivotEnteringRow l e row c).value x :=
    (value_pivotEnteringRow_iff l e row c x hc hc0 hl).mpr (hs l row hrow)
  intro v r hv
  rw [getElem?_updatedRows] at hv
  by_cases hve : v = e
  · subst hve
    simp only [↓reduceIte, Option.some.injEq] at hv
    rw [← hv]
    exact hpe
  · by_cases hvl : v = l
    · subst hvl
      simp only [hve, ↓reduceIte] at hv
      cases hv
    · simp only [hve, hvl, ↓reduceIte] at hv
      cases hr : d[v]? with
      | none => rw [hr] at hv; cases hv
      | some r0 =>
        rw [hr, Option.map_some, Option.some.injEq] at hv
        rw [← hv, value_substitute, ← hpe, ← hs v r0 hr]
        grind

theorem sat_of_pivot_sat {l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum}
    (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c) (hc0 : c ≠ 0)
    (hl : coeff row.varMapSum l = 0) (he : e ∉ d)
    (h : pivot l e d = .ok d') (x : Assignment) (hs : d'.Sat x) : d.Sat x := by
  obtain ⟨row', c', hrow', hc', rfl⟩ := (pivot_eq_ok_iff l e d d').mp h
  rw [hrow] at hrow'; cases hrow'
  rw [hc] at hc'; cases hc'
  have hpe : x e = (pivot.pivotEnteringRow l e row c).value x :=
    hs e _ (by rw [getElem?_updatedRows]; simp only [↓reduceIte])
  intro v r hv
  by_cases hvl : v = l
  · subst hvl
    rw [hrow] at hv
    cases hv
    exact (value_pivotEnteringRow_iff v e row c x hc hc0 hl).mp hpe
  · have hve : v ≠ e := fun heq =>
      he (heq ▸ TreeMap.mem_iff_isSome_getElem?.mpr (by rw [hv]; rfl))
    have := hs v (pivot.substitute e (pivot.pivotEnteringRow l e row c) r) (by
      rw [getElem?_updatedRows]
      simp only [hve, hvl, ↓reduceIte, hv, Option.map_some])
    rw [value_substitute, ← hpe] at this
    rw [this]
    grind

theorem pivot_sat_iff {l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum}
    (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c) (hc0 : c ≠ 0)
    (hl : coeff row.varMapSum l = 0) (he : e ∉ d)
    (h : pivot l e d = .ok d') (x : Assignment) : d'.Sat x ↔ d.Sat x :=
  ⟨sat_of_pivot_sat hrow hc hc0 hl he h x, pivot_sat_of_sat hrow hc hc0 hl h x⟩

/-! ## Item 5: `WellFormed` is preserved, with **no** side condition -/

/-- Neither `c ≠ 0`, nor `e ∉ d`, nor `e ≠ l` is needed. -/
theorem pivot_wellFormed {l e : Var} {d d' : Dict} (hwf : d.WellFormed)
    (h : pivot l e d = .ok d') : d'.WellFormed := by
  obtain ⟨row, c, hrow, hc, rfl⟩ := (pivot_eq_ok_iff l e d d').mp h
  have hlmem : l ∈ d := TreeMap.mem_iff_isSome_getElem?.mpr (by rw [hrow]; rfl)
  -- the pivot row has coefficient 0 at every variable that is basic afterwards
  have hp : ∀ b, b ∈ pivot.updatedRows l e d (pivot.pivotEnteringRow l e row c) →
      coeff (pivot.pivotEnteringRow l e row c).varMapSum b = 0 := by
    intro b hb
    rw [mem_updatedRows] at hb
    rw [coeff_pivotEnteringRow]
    by_cases hbl : b = l
    · -- then `b = e = l`, so `c` is the coefficient of `l` in its own row, which is 0
      rcases hb with hbe | ⟨_, hne⟩
      · have hc0 : c = 0 := by
          have := hwf l row hrow l hlmem
          rw [← hbl, hbe, coeff_of_getElem?_eq_some hc] at this
          exact this
        rw [hc0]
        simp only [Rat.neg_zero, Rat.div_def, Rat.inv_zero, Rat.mul_zero]
      · exact absurd hbl hne
    · by_cases hbe : b = e
      · subst hbe
        simp only [hbl, ↓reduceIte, Rat.div_def, Rat.zero_mul]
      · have hbd : b ∈ d := by
          rcases hb with hb | hb
          · exact absurd hb hbe
          · exact hb.1
        simp only [hbl, hbe, ↓reduceIte, hwf l row hrow b hbd, Rat.div_def, Rat.zero_mul]
  intro v r hv b hb
  rw [getElem?_updatedRows] at hv
  by_cases hve : v = e
  · subst hve
    simp only [↓reduceIte, Option.some.injEq] at hv
    rw [← hv]
    exact hp b hb
  · by_cases hvl : v = l
    · subst hvl
      simp only [hve, ↓reduceIte] at hv
      cases hv
    · simp only [hve, hvl, ↓reduceIte] at hv
      cases hr : d[v]? with
      | none => rw [hr] at hv; cases hv
      | some r0 =>
        rw [hr, Option.map_some, Option.some.injEq] at hv
        rw [← hv, coeff_substitute, hp b hb, Rat.mul_zero, Rat.zero_add]
        by_cases hbe : b = e
        · simp only [hbe, ↓reduceIte]
        · simp only [hbe, ↓reduceIte]
          have hbd : b ∈ d := by
            rcases (mem_updatedRows l e d _ b).mp hb with hb | hb
            · exact absurd hb hbe
            · exact hb.1
          exact hwf v r0 hr b hbd

/-- Under `WellFormed`, `hl` **and `he`** follow: the corollary needs only `c ≠ 0`. -/
theorem not_mem_of_wellFormed {l e : Var} {d : Dict} {row : DictValue} {c : SimplexNum}
    (hwf : d.WellFormed) (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c)
    (hc0 : c ≠ 0) : e ∉ d := by
  intro he
  have := hwf l row hrow e he
  rw [coeff_of_getElem?_eq_some hc] at this
  exact hc0 this

theorem pivot_sat_iff_of_wellFormed {l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum}
    (hwf : d.WellFormed) (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c)
    (hc0 : c ≠ 0) (h : pivot l e d = .ok d') (x : Assignment) : d'.Sat x ↔ d.Sat x :=
  pivot_sat_iff hrow hc hc0
    (hwf l row hrow l (TreeMap.mem_iff_isSome_getElem?.mpr (by rw [hrow]; rfl)))
    (not_mem_of_wellFormed hwf hrow hc hc0) h x

/-! ## Item 6: `extend` -/

theorem Dict.extend_of_not_mem (d : Dict) (y : Assignment) (v : Var) (hv : v ∉ d) :
    d.extend y v = y v := by
  have : d[v]? = none := by
    cases h : d[v]? with
    | none => rfl
    | some r => exact absurd (TreeMap.mem_iff_isSome_getElem?.mpr (by rw [h]; rfl)) hv
  simp only [Dict.extend, this]

theorem Dict.extend_of_getElem?_eq_some (d : Dict) (y : Assignment) (v : Var) (row : DictValue)
    (h : d[v]? = some row) : d.extend y v = row.value y := by
  simp only [Dict.extend, h]

theorem Dict.value_extend {d : Dict} (hwf : d.WellFormed) (y : Assignment) (v : Var)
    (row : DictValue) (h : d[v]? = some row) : row.value (d.extend y) = row.value y := by
  unfold DictValue.value
  rw [evalLinear_congr row.varMapSum (d.extend y) y]
  intro w hw
  exact d.extend_of_not_mem y w (fun hmem => hw (hwf v row h w hmem))

theorem Dict.sat_extend {d : Dict} (hwf : d.WellFormed) (y : Assignment) : d.Sat (d.extend y) := by
  intro v row h
  rw [Dict.value_extend hwf y v row h, d.extend_of_getElem?_eq_some y v row h]

/-- No `WellFormed` needed. -/
theorem Dict.extend_eq_self_of_sat {d : Dict} {x : Assignment} (hs : d.Sat x) : d.extend x = x := by
  funext v
  cases h : d[v]? with
  | none => simp only [Dict.extend, h]
  | some row => rw [d.extend_of_getElem?_eq_some x v row h, hs v row h]

theorem Dict.sat_iff_eq_extend {d : Dict} (hwf : d.WellFormed) (x : Assignment) :
    d.Sat x ↔ x = d.extend x :=
  ⟨fun hs => (Dict.extend_eq_self_of_sat hs).symm, fun h => h ▸ Dict.sat_extend hwf x⟩

theorem Dict.extend_congr {d : Dict} (hwf : d.WellFormed) (x y : Assignment)
    (h : ∀ v, v ∉ d → x v = y v) : d.extend x = d.extend y := by
  funext v
  cases hv : d[v]? with
  | none =>
    have hnot : v ∉ d := fun hm => by
      rw [TreeMap.mem_iff_isSome_getElem?, hv] at hm; cases hm
    rw [d.extend_of_not_mem x v hnot, d.extend_of_not_mem y v hnot, h v hnot]
  | some row =>
    rw [d.extend_of_getElem?_eq_some x v row hv, d.extend_of_getElem?_eq_some y v row hv]
    unfold DictValue.value
    rw [evalLinear_congr row.varMapSum x y]
    intro w hw
    exact h w (fun hmem => hw (hwf v row hv w hmem))

theorem Dict.eq_of_sat_of_agree {d : Dict} (hwf : d.WellFormed) {x y : Assignment}
    (hx : d.Sat x) (hy : d.Sat y) (h : ∀ v, v ∉ d → x v = y v) : x = y := by
  rw [← Dict.extend_eq_self_of_sat hx, ← Dict.extend_eq_self_of_sat hy]
  exact Dict.extend_congr hwf x y h

/-! ## Item 7: the basic solution. No `WellFormed` needed. -/

theorem DictValue.value_zero (row : DictValue) : row.value (fun _ => 0) = row.constant := by
  rw [DictValue.value, evalLinear_zero, Rat.add_zero]

theorem Dict.extend_zero (d : Dict) (v : Var) :
    d.extend (fun _ => 0) v = match d[v]? with
      | some row => row.constant
      | none => 0 := by
  cases h : d[v]? with
  | none => simp only [Dict.extend, h]
  | some row => simp only [Dict.extend, h, DictValue.value_zero]

/-! ## The three counterexamples: each of `hc0`, `hl`, `he` is needed

Kernel-checked. `decide` does not evaluate `Rat` arithmetic on a dictionary (it gets stuck at
`Rat.add`), so each is a short proof from the lemmas above. -/

/-- `Sat` of a pivoted dictionary, with no hypothesis. -/
theorem sat_updatedRows_iff (l e : Var) (d : Dict) (p : DictValue) (x : Assignment) :
    (pivot.updatedRows l e d p).Sat x ↔
      x e = p.value x ∧
        ∀ v r, v ≠ e → v ≠ l → d[v]? = some r → x v = (pivot.substitute e p r).value x := by
  constructor
  · intro hs
    refine ⟨hs e p (by rw [getElem?_updatedRows]; simp only [↓reduceIte]), ?_⟩
    intro v r hve hvl hv
    exact hs v _ (by
      rw [getElem?_updatedRows]; simp only [hve, hvl, ↓reduceIte, hv, Option.map_some])
  · rintro ⟨hpe, hrest⟩ v r hv
    rw [getElem?_updatedRows] at hv
    by_cases hve : v = e
    · subst hve
      simp only [↓reduceIte, Option.some.injEq] at hv
      rw [← hv]; exact hpe
    · by_cases hvl : v = l
      · subst hvl
        simp only [hve, ↓reduceIte] at hv
        cases hv
      · simp only [hve, hvl, ↓reduceIte] at hv
        cases hr : d[v]? with
        | none => rw [hr] at hv; cases hv
        | some r0 =>
          rw [hr, Option.map_some, Option.some.injEq] at hv
          rw [← hv]
          exact hrest v r0 hve hvl hr

namespace Counter

/-! ### `hc0`: `c = 0`. The dictionary `x0 = 5 + 0 * x1`, pivoted on `l = 0`, `e = 1`.
The result says `x1 = 0`. -/

def rowC : DictValue := { varMapSum := (∅ : VarLitMapSum).insert 1 0, constant := 5 }
def dC : Dict := (∅ : Dict).insert 0 rowC

theorem dC_lookup : dC[0]? = some rowC := by simp [dC]
theorem rowC_lookup : rowC.varMapSum[1]? = some 0 := by simp [rowC]
theorem rowC_hl : coeff rowC.varMapSum 0 = 0 := by simp [rowC]
theorem dC_he : 1 ∉ dC := by simp [dC]
theorem dC_only (v : Var) (r : DictValue) (hv : v ≠ 0) : dC[v]? ≠ some r := by
  simp [dC, Ne.symm hv]

/-- Without `hc0`, a solution of the result need not be a solution of the original. -/
theorem hc0_needed_mp :
    ¬ ∀ (l e : Var) (d d' : Dict) (row : DictValue) (c : SimplexNum),
      d[l]? = some row → row.varMapSum[e]? = some c → coeff row.varMapSum l = 0 → e ∉ d →
      pivot l e d = .ok d' → ∀ x, d'.Sat x → d.Sat x := by
  intro H
  have hd' := (pivot_eq_ok_iff 0 1 dC _).mpr ⟨rowC, 0, dC_lookup, rowC_lookup, rfl⟩
  have hs := H 0 1 dC _ rowC 0 dC_lookup rowC_lookup rowC_hl dC_he hd' (fun _ => 0) (by
    rw [sat_updatedRows_iff]
    refine ⟨?_, fun v r _ hvl hv => absurd hv (dC_only v r hvl)⟩
    rw [value_pivotEnteringRow]
    simp [Rat.div_def])
  have := hs 0 rowC dC_lookup
  rw [DictValue.value_zero] at this
  simp [rowC] at this

/-- Without `hc0`, a solution of the original need not be a solution of the result. -/
theorem hc0_needed_mpr :
    ¬ ∀ (l e : Var) (d d' : Dict) (row : DictValue) (c : SimplexNum),
      d[l]? = some row → row.varMapSum[e]? = some c → coeff row.varMapSum l = 0 → e ∉ d →
      pivot l e d = .ok d' → ∀ x, d.Sat x → d'.Sat x := by
  intro H
  have hd' := (pivot_eq_ok_iff 0 1 dC _).mpr ⟨rowC, 0, dC_lookup, rowC_lookup, rfl⟩
  have hs := H 0 1 dC _ rowC 0 dC_lookup rowC_lookup rowC_hl dC_he hd'
    (fun v => if v = 0 then 5 else 1) (by
      intro v r hv
      by_cases hv0 : v = 0
      · subst hv0
        rw [dC_lookup] at hv
        cases hv
        simp [DictValue.value, rowC]
        grind
      · exact absurd hv (dC_only v r hv0))
  have := ((sat_updatedRows_iff _ _ _ _ _).mp hs).1
  rw [value_pivotEnteringRow] at this
  simp [Rat.div_def] at this

/-! ### `hl`: the leaving variable has a nonzero coefficient in its own row.
The dictionary `x0 = x0 + x1` (so `x1 = 0`), pivoted on `l = 0`, `e = 1`, `c = 1`.
The result says `x1 = x0`. -/

def rowL : DictValue :=
  { varMapSum := ((∅ : VarLitMapSum).insert 0 1).insert 1 1, constant := 0 }
def dL : Dict := (∅ : Dict).insert 0 rowL

theorem dL_lookup : dL[0]? = some rowL := by simp [dL]
theorem rowL_lookup : rowL.varMapSum[1]? = some 1 := by simp [rowL]
theorem dL_he : 1 ∉ dL := by simp [dL]
theorem dL_only (v : Var) (r : DictValue) (hv : v ≠ 0) : dL[v]? ≠ some r := by
  simp [dL, Ne.symm hv]
theorem rowL_value (x : Assignment) : rowL.value x = x 0 + x 1 := by
  simp [DictValue.value, rowL]
  grind
theorem pL_value (x : Assignment) :
    (pivot.pivotEnteringRow 0 1 rowL 1).value x = x 0 := by
  rw [value_pivotEnteringRow, rowL_value]
  simp [rowL, Rat.div_def]
  grind

/-- Without `hl`, a solution of the result need not be a solution of the original. -/
theorem hl_needed_mp :
    ¬ ∀ (l e : Var) (d d' : Dict) (row : DictValue) (c : SimplexNum),
      d[l]? = some row → row.varMapSum[e]? = some c → c ≠ 0 → e ∉ d →
      pivot l e d = .ok d' → ∀ x, d'.Sat x → d.Sat x := by
  intro H
  have hd' := (pivot_eq_ok_iff 0 1 dL _).mpr ⟨rowL, 1, dL_lookup, rowL_lookup, rfl⟩
  have hs := H 0 1 dL _ rowL 1 dL_lookup rowL_lookup (by decide) dL_he hd' (fun _ => 1) (by
    rw [sat_updatedRows_iff]
    refine ⟨?_, fun v r _ hvl hv => absurd hv (dL_only v r hvl)⟩
    rw [pL_value])
  have := hs 0 rowL dL_lookup
  rw [rowL_value] at this
  have h2 : (1 : SimplexNum) = 1 + 1 := this
  grind

/-- Without `hl`, a solution of the original need not be a solution of the result. -/
theorem hl_needed_mpr :
    ¬ ∀ (l e : Var) (d d' : Dict) (row : DictValue) (c : SimplexNum),
      d[l]? = some row → row.varMapSum[e]? = some c → c ≠ 0 → e ∉ d →
      pivot l e d = .ok d' → ∀ x, d.Sat x → d'.Sat x := by
  intro H
  have hd' := (pivot_eq_ok_iff 0 1 dL _).mpr ⟨rowL, 1, dL_lookup, rowL_lookup, rfl⟩
  have hs := H 0 1 dL _ rowL 1 dL_lookup rowL_lookup (by decide) dL_he hd'
    (fun v => if v = 0 then 1 else 0) (by
      intro v r hv
      by_cases hv0 : v = 0
      · subst hv0
        rw [dL_lookup] at hv
        cases hv
        rw [rowL_value]
        show (1 : SimplexNum) = 1 + 0
        grind
      · exact absurd hv (dL_only v r hv0))
  have := ((sat_updatedRows_iff _ _ _ _ _).mp hs).1
  rw [pL_value] at this
  have h2 : (0 : SimplexNum) = 1 := this
  grind

/-! ### `he`: the entering variable is already basic.
The dictionary `x0 = x1`, `x1 = 5`, pivoted on `l = 0`, `e = 1`, `c = 1`. The result is the
single row `x1 = x0`: the old row of `x1` is overwritten. -/

def rowE0 : DictValue := { varMapSum := (∅ : VarLitMapSum).insert 1 1, constant := 0 }
def rowE1 : DictValue := { varMapSum := ∅, constant := 5 }
def dE : Dict := ((∅ : Dict).insert 0 rowE0).insert 1 rowE1

theorem dE_lookup0 : dE[0]? = some rowE0 := by simp [dE, TreeMap.getElem?_insert, -getElem?_pos]
theorem dE_lookup1 : dE[1]? = some rowE1 := by simp [dE]
theorem rowE0_lookup : rowE0.varMapSum[1]? = some 1 := by simp [rowE0]
theorem rowE0_hl : coeff rowE0.varMapSum 0 = 0 := by simp [rowE0]
theorem dE_only (v : Var) (r : DictValue) (hv0 : v ≠ 0) (hv1 : v ≠ 1) : dE[v]? ≠ some r := by
  simp [dE, Ne.symm hv0, Ne.symm hv1]

/-- Without `he`, a solution of the result need not be a solution of the original. (The other
direction holds without `he`: `pivot_sat_of_sat`.) -/
theorem he_needed :
    ¬ ∀ (l e : Var) (d d' : Dict) (row : DictValue) (c : SimplexNum),
      d[l]? = some row → row.varMapSum[e]? = some c → c ≠ 0 → coeff row.varMapSum l = 0 →
      pivot l e d = .ok d' → ∀ x, d'.Sat x → d.Sat x := by
  intro H
  have hd' := (pivot_eq_ok_iff 0 1 dE _).mpr ⟨rowE0, 1, dE_lookup0, rowE0_lookup, rfl⟩
  have hs := H 0 1 dE _ rowE0 1 dE_lookup0 rowE0_lookup (by decide) rowE0_hl hd' (fun _ => 0) (by
    rw [sat_updatedRows_iff]
    refine ⟨?_, fun v r hve hvl hv => absurd hv (dE_only v r hvl hve)⟩
    rw [value_pivotEnteringRow, DictValue.value_zero]
    simp [rowE0, Rat.div_def]
    grind)
  have := hs 1 rowE1 dE_lookup1
  rw [DictValue.value_zero] at this
  simp [rowE1] at this

/-! ### Item 2 when `l = e`, and when `e` is already basic

`getElem?_updatedRows` and `mem_updatedRows` above have no hypothesis, so the plan's statement
is right in both cases. What it then says: -/

/-- `l = e`: the row of `l` is replaced by the pivot row; every other row is substituted. -/
example (l : Var) (d : Dict) (p : DictValue) (v : Var) :
    (pivot.updatedRows l l d p)[v]?
      = if v = l then some p else d[v]?.map (pivot.substitute l p) := by
  rw [getElem?_updatedRows]
  by_cases h : v = l <;> simp [h]

/-- `e` already basic: its old row is gone, and the basis shrinks by one. -/
example : (pivot.updatedRows 0 1 dE (pivot.pivotEnteringRow 0 1 rowE0 1))[1]?
    = some (pivot.pivotEnteringRow 0 1 rowE0 1) := by
  rw [getElem?_updatedRows]; rfl

example (v : Var) :
    v ∈ pivot.updatedRows 0 1 dE (pivot.pivotEnteringRow 0 1 rowE0 1) ↔ v = 1 := by
  rw [mem_updatedRows]
  constructor
  · rintro (h | ⟨hm, hne⟩)
    · exact h
    · simp [dE] at hm
      rcases hm with h | h
      · exact h.symm
      · exact absurd h.symm hne
  · exact Or.inl

end Counter

/-! ## Point 2: the key-based alternative to `WellFormed`

`pivot` erases the entering variable from every row it touches (`TwoPhase.lean:41`, `:52`,
`:69`), so it also preserves the stronger, key-based invariant. -/

/-- No basic variable is a key of any row. -/
def Dict.WellFormedKeys (dict : Dict) : Prop :=
  ∀ (var : Var) (row : DictValue), dict[var]? = some row →
    ∀ basic, basic ∈ dict → basic ∉ row.varMapSum

theorem Dict.WellFormedKeys.wellFormed {d : Dict} (h : d.WellFormedKeys) : d.WellFormed :=
  fun v row hv b hb => coeff_of_not_mem (h v row hv b hb)

theorem mem_pivotEnteringRow (l e : Var) (row : DictValue) (c : SimplexNum) (v : Var) :
    v ∈ (pivot.pivotEnteringRow l e row c).varMapSum ↔ v = l ∨ (v ∈ row.varMapSum ∧ v ≠ e) := by
  simp [pivot.pivotEnteringRow, pivot.filterOutEnteringVarTerm]
  grind

theorem mem_substitute (e : Var) (p r : DictValue) (v : Var)
    (h : v ∈ (pivot.substitute e p r).varMapSum) :
    v ∈ p.varMapSum ∨ (v ∈ r.varMapSum ∧ v ≠ e) := by
  unfold pivot.substitute pivot.filterOutEnteringVarTerm at h
  split at h
  · simp at h
    grind
  · rename_i hs
    refine Or.inr ⟨h, fun heq => ?_⟩
    rw [heq, TreeMap.mem_iff_isSome_getElem?, hs] at h
    cases h

/-- The key-based invariant is preserved too, again with no side condition. -/
theorem pivot_wellFormedKeys {l e : Var} {d d' : Dict} (hwf : d.WellFormedKeys)
    (h : pivot l e d = .ok d') : d'.WellFormedKeys := by
  obtain ⟨row, c, hrow, hc, rfl⟩ := (pivot_eq_ok_iff l e d d').mp h
  have hlmem : l ∈ d := TreeMap.mem_iff_isSome_getElem?.mpr (by rw [hrow]; rfl)
  have herow : e ∈ row.varMapSum := TreeMap.mem_iff_isSome_getElem?.mpr (by rw [hc]; rfl)
  -- with keys, `he` follows from `hc` alone: `c ≠ 0` is not needed for it
  have hed : e ∉ d := fun he => hwf l row hrow e he herow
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
  rw [getElem?_updatedRows] at hv
  by_cases hve : v = e
  · subst hve
    simp only [↓reduceIte, Option.some.injEq] at hv
    rw [← hv] at hbr
    exact hp b hb hbr
  · by_cases hvl : v = l
    · subst hvl
      simp only [hve, ↓reduceIte] at hv
      cases hv
    · simp only [hve, hvl, ↓reduceIte] at hv
      cases hr : d[v]? with
      | none => rw [hr] at hv; cases hv
      | some r0 =>
        rw [hr, Option.map_some, Option.some.injEq] at hv
        rw [← hv] at hbr
        rcases mem_substitute e _ r0 b hbr with hbp | ⟨hbr0, hbe⟩
        · exact hp b hb hbp
        · rcases (mem_updatedRows l e d _ b).mp hb with hb' | ⟨hbd, _⟩
          · exact hbe hb'
          · exact hwf v r0 hr b hbd hbr0

/-! ## Point 3: what the next branches need from this one -/

/-- The value of a row is affine in the assignment. For the ray (step i) and for Bland
(step iii). -/
theorem DictValue.value_add_mul (row : DictValue) (x w : Assignment) (t : SimplexNum) :
    row.value (fun v => x v + t * w v) = row.value x + t * evalLinear row.varMapSum w := by
  rw [DictValue.value, DictValue.value, evalLinear_add_mul]
  grind

/-- The value of a row along the ray of one variable. With `t = 0` this is item 7. -/
theorem DictValue.value_single (row : DictValue) (e : Var) (t : SimplexNum) :
    row.value (fun v => if v = e then t else 0) = row.constant + coeff row.varMapSum e * t := by
  rw [DictValue.value, evalLinear_update row.varMapSum (fun _ => 0) e t, evalLinear_zero]
  grind

/-- The point on the ray of the non-basic variable `e`, at a basic variable. -/
theorem Dict.extend_single_of_getElem?_eq_some (d : Dict) (e v : Var) (t : SimplexNum)
    (row : DictValue) (h : d[v]? = some row) :
    d.extend (fun w => if w = e then t else 0) v = row.constant + coeff row.varMapSum e * t := by
  rw [d.extend_of_getElem?_eq_some _ v row h, DictValue.value_single]

/-- Step (i), feasibility and the objective increase: the constants after a pivot. -/
theorem pivot_constant {l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum}
    (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c)
    (h : pivot l e d = .ok d') {v : Var} {r : DictValue} (hv : d[v]? = some r)
    (hve : v ≠ e) (hvl : v ≠ l) :
    ∃ r', d'[v]? = some r' ∧
      r'.constant = r.constant + coeff r.varMapSum e * (row.constant / (-c)) := by
  obtain ⟨row', c', hrow', hc', rfl⟩ := (pivot_eq_ok_iff l e d d').mp h
  rw [hrow] at hrow'; cases hrow'
  rw [hc] at hc'; cases hc'
  refine ⟨pivot.substitute e (pivot.pivotEnteringRow l e row c) r, ?_, ?_⟩
  · rw [getElem?_updatedRows]
    simp only [hve, hvl, ↓reduceIte, hv, Option.map_some]
  · rw [substitute_constant, pivotEnteringRow_constant]

/-- Step (iii): the coefficient of the leaving variable in another row after a pivot. For
the objective row `r` this is `c_e / c`, of the opposite sign to `c_e` when `c < 0`. -/
theorem coeff_substitute_leaving {l e : Var} {row r : DictValue} {c : SimplexNum}
    (hel : e ≠ l) (hrl : coeff r.varMapSum l = 0) :
    coeff (pivot.substitute e (pivot.pivotEnteringRow l e row c) r).varMapSum l
      = coeff r.varMapSum e / c := by
  rw [coeff_substitute, coeff_pivotEnteringRow]
  simp only [↓reduceIte, hrl]
  grind

/-- Step (iii): a `WellFormed` dictionary is determined by its basis and its solutions.
Stated on `extend`. -/
theorem Dict.extend_eq_of_sat_iff {d₁ d₂ : Dict} (h₁ : d₁.WellFormed) (h₂ : d₂.WellFormed)
    (hkeys : ∀ v, v ∈ d₁ ↔ v ∈ d₂) (hsat : ∀ x, d₁.Sat x ↔ d₂.Sat x) (y : Assignment) :
    d₁.extend y = d₂.extend y :=
  Dict.eq_of_sat_of_agree h₂ ((hsat _).mp (Dict.sat_extend h₁ y)) (Dict.sat_extend h₂ y)
    (fun v hv => by
      rw [d₂.extend_of_not_mem y v hv, d₁.extend_of_not_mem y v (fun h => hv ((hkeys v).mp h))])

/-- The same, row by row: equal constants and equal coefficients. The rows need **not** be
equal as maps: a key with coefficient 0 on one side may be absent on the other. -/
theorem Dict.row_eq_of_sat_iff {d₁ d₂ : Dict} (h₁ : d₁.WellFormed) (h₂ : d₂.WellFormed)
    (hkeys : ∀ v, v ∈ d₁ ↔ v ∈ d₂) (hsat : ∀ x, d₁.Sat x ↔ d₂.Sat x)
    {v : Var} {r₁ r₂ : DictValue} (hr₁ : d₁[v]? = some r₁) (hr₂ : d₂[v]? = some r₂) :
    r₁.constant = r₂.constant ∧ ∀ j, coeff r₁.varMapSum j = coeff r₂.varMapSum j := by
  have hray : ∀ (j : Var) (t : SimplexNum),
      r₁.constant + coeff r₁.varMapSum j * t = r₂.constant + coeff r₂.varMapSum j * t := by
    intro j t
    have := congrFun (Dict.extend_eq_of_sat_iff h₁ h₂ hkeys hsat (fun w => if w = j then t else 0)) v
    rwa [d₁.extend_single_of_getElem?_eq_some j v t r₁ hr₁,
      d₂.extend_single_of_getElem?_eq_some j v t r₂ hr₂] at this
  have hconst : r₁.constant = r₂.constant := by
    have := hray 0 0
    grind
  refine ⟨hconst, fun j => ?_⟩
  have := hray j 1
  grind

end Linear.Simplex

open Linear.Simplex in
#print axioms pivot_sat_iff
open Linear.Simplex in
#print axioms pivot_wellFormed
open Linear.Simplex in
#print axioms pivot_sat_iff_of_wellFormed
open Linear.Simplex in
#print axioms Dict.eq_of_sat_of_agree
open Linear.Simplex in
#print axioms Dict.sat_iff_eq_extend
open Linear.Simplex in
#print axioms Counter.hc0_needed_mp
open Linear.Simplex in
#print axioms Counter.hc0_needed_mpr
open Linear.Simplex in
#print axioms Counter.hl_needed_mp
open Linear.Simplex in
#print axioms Counter.hl_needed_mpr
open Linear.Simplex in
#print axioms Counter.he_needed
open Linear.Simplex in
#print axioms pivot_wellFormedKeys
open Linear.Simplex in
#print axioms Dict.row_eq_of_sat_iff
