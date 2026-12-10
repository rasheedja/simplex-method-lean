import Linear

/-!
Plan review round 1 (proof/simplex-pivot), point 1: the same development as `Plan.lean` with
the definition the review proposes, `Dict.Feasible` WITHOUT the field `objective_mem`.
Made from `Plan.lean` by string edits; the differences are the definition, `pivot_feasible`
(one conjunct less), the three loop theorems (the objective row comes from the run itself) and
`simplexPivot_error` (the one theorem that needs `z ∈ d` as a hypothesis).

    nix develop -c lake env lean docs/process/proof-simplex-pivot/scratch/PlanB.lean

Scratch style: bare `simp` and `grind` are used freely. These are evidence that the statements
hold, not proofs in the style the plan's rules ask for.

Expected: no errors, no warnings; the `#print axioms` lines at the end.
-/

set_option autoImplicit false

namespace Linear.Simplex

open Std

/-! ## The proposed definitions: `Feasible` without `objective_mem` -/

/-- Well formed, and every row other than the row of `z` has a non-negative constant. Whether
`z` has a row is not part of it. -/
structure Dict.Feasible (z : Var) (dict : Dict) : Prop where
  wellFormed : dict.WellFormed
  constant_nonneg : ∀ (var : Var) (row : DictValue), dict[var]? = some row → var ≠ z →
    0 ≤ row.constant

/-- `x` solves the dictionary and every variable other than the objective
variable is non-negative. -/
def Dict.FeasiblePoint (z : Var) (dict : Dict) (x : Assignment) : Prop :=
  Dict.Sat dict x ∧ ∀ var, var ≠ z → 0 ≤ x var

/-- The plan's notation `d.Feasible z` elaborates, and so does `d.FeasiblePoint z x`. -/
example (d : Dict) (z : Var) (x : Assignment) : Prop := d.Feasible z ∧ d.FeasiblePoint z x

/-! ## Arithmetic on `Rat` that core does not have (see the review, point 6) -/

theorem le_div_iff_mul_le {a b c : SimplexNum} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  rw [← Rat.not_lt, ← Rat.not_lt, Rat.div_lt_iff hc]

theorem div_nonneg_of_pos {a b : SimplexNum} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

/-- The inequality behind "the ratio test keeps a row feasible". -/
theorem add_mul_nonneg_of_le_div {b s t : SimplexNum} (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hmin : s < 0 → t ≤ b / (-s)) : 0 ≤ b + s * t := by
  by_cases hs : s < 0
  · have h := (le_div_iff_mul_le (by grind : (0 : SimplexNum) < -s)).mp (hmin hs)
    grind
  · exact Rat.add_nonneg hb (Rat.mul_nonneg (Rat.not_lt.mp hs) ht)

/-- A positive slope passes every bound: the last step of "unbounded". -/
theorem exists_nonneg_lt_add_mul (k c bound : SimplexNum) (hc : 0 < c) :
    ∃ t, 0 ≤ t ∧ bound < k + c * t := by
  by_cases hb : bound < k
  · exact ⟨0, Rat.le_refl, by grind⟩
  · have hnn : 0 ≤ (bound - k) / c := div_nonneg_of_pos (by grind) hc
    refine ⟨(bound - k) / c + 1, by grind, ?_⟩
    have hcancel : c * ((bound - k) / c) = bound - k := by
      rw [Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt hc)]
    grind

/-! ## Item 1: the ratio test -/

/-- The order `simplexPivot.ratioTest` minimises by: irreflexive. -/
theorem ratioLt_irrefl (a : SimplexNum × Var) :
    (decide (a.1 < a.1) || (a.1 == a.1 && decide (a.2 < a.2))) = false := by
  simp [Rat.lt_irrefl]

/-- The order `simplexPivot.ratioTest` minimises by: transitive. -/
theorem ratioLt_trans (a b c : SimplexNum × Var)
    (hab : (decide (a.1 < b.1) || (a.1 == b.1 && decide (a.2 < b.2))) = true)
    (hbc : (decide (b.1 < c.1) || (b.1 == c.1 && decide (b.2 < c.2))) = true) :
    (decide (a.1 < c.1) || (a.1 == c.1 && decide (a.2 < c.2))) = true := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hab hbc ⊢
  grind

/-- The candidates of the ratio test, by membership: one per row other than the objective's
with a negative coefficient at the entering variable and a non-negative constant. -/
theorem mem_ratios {z e : Var} {d : Dict} {p : SimplexNum × Var} :
    p ∈ simplexPivot.ratioTest.ratios z d e ↔
      ∃ row c, d[p.2]? = some row ∧ p.2 ≠ z ∧ row.varMapSum[e]? = some c ∧ c < 0 ∧
        0 ≤ row.constant ∧ p.1 = row.constant / (-c) := by
  unfold simplexPivot.ratioTest.ratios
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨v, row⟩, hvrow, hsome⟩
    have hlook : d[v]? = some row := TreeMap.mem_toList_iff_getElem?_eq_some.mp hvrow
    by_cases hvz : v = z
    · simp [hvz] at hsome
    · simp only [ne_eq, hvz, not_false_eq_true, ↓reduceIte] at hsome
      cases hc : row.varMapSum[e]? with
      | none => simp [hc] at hsome
      | some c =>
        simp only [hc] at hsome
        by_cases hcond : c < 0 ∧ row.constant ≥ 0
        · rw [ite_eq_left hcond] at hsome
          cases hsome
          exact ⟨row, c, hlook, hvz, hc, hcond.1, hcond.2, rfl⟩
        · rw [ite_eq_right hcond] at hsome
          cases hsome
  · rintro ⟨row, c, hlook, hvz, hc, hcneg, hconst, hp⟩
    refine ⟨(p.2, row), TreeMap.mem_toList_iff_getElem?_eq_some.mpr hlook, ?_⟩
    simp only [ne_eq, hvz, not_false_eq_true, ↓reduceIte, hc]
    rw [ite_eq_left ⟨hcneg, hconst⟩, ← hp]

/-- A row with a negative coefficient at `e` has `e` as a key: from `coeff` to the lookup. -/
theorem getElem?_of_coeff_neg {r : DictValue} {e : Var} (h : coeff r.varMapSum e < 0) :
    r.varMapSum[e]? = some (coeff r.varMapSum e) :=
  getElem?_eq_some_coeff (mem_of_coeff_ne_zero (Rat.ne_of_lt h))

/-- **Item 1, first bullet**, as the plan states it, with `coeff`. -/
theorem ratioTest_eq_some {z e l : Var} {d : Dict}
    (h : simplexPivot.ratioTest z d e = some l) :
    l ≠ z ∧ ∃ row, d[l]? = some row ∧ coeff row.varMapSum e < 0 ∧ 0 ≤ row.constant ∧
      ∀ (v : Var) (r : DictValue), v ≠ z → d[v]? = some r → coeff r.varMapSum e < 0 →
        0 ≤ r.constant →
        row.constant / (-coeff row.varMapSum e) ≤ r.constant / (-coeff r.varMapSum e) := by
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
      mem_ratios.mpr ⟨r, _, hr, hvz, getElem?_of_coeff_neg hs, hs, hrconst, rfl⟩
    have hnot := minimumBy_not_lt _ ratioLt_irrefl ratioLt_trans _ _ hsmallest _ hmem
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hnot
    rw [hcoeff, ← hratio]
    exact Rat.not_lt.mp hnot.1

/-- **Item 1, second bullet**, as the plan states it. -/
theorem ratioTest_eq_none {z e : Var} {d : Dict} (h : simplexPivot.ratioTest z d e = none)
    (v : Var) (r : DictValue) (hvz : v ≠ z) (hv : d[v]? = some r) (hconst : 0 ≤ r.constant) :
    0 ≤ coeff r.varMapSum e := by
  unfold simplexPivot.ratioTest at h
  split at h
  · rename_i hnone
    rw [minimumBy_eq_none_iff] at hnone
    refine Rat.not_lt.mp fun hs => ?_
    have hmem : (r.constant / (-coeff r.varMapSum e), v) ∈ simplexPivot.ratioTest.ratios z d e :=
      mem_ratios.mpr ⟨r, _, hv, hvz, getElem?_of_coeff_neg hs, hs, hconst, rfl⟩
    rw [hnone] at hmem
    cases hmem
  · cases h

/-! ## Feasibility under any pivot (not in the plan; see the review, point 5) -/

/-- **`Feasible` is kept by a pivot** whenever the new constants are non-negative. Nothing here
mentions the ratio test, the sign of `c`, `c ≠ 0`, or (in this variant) `l ≠ z`. -/
theorem pivot_feasible {z l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum}
    (hf : d.Feasible z) (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c)
    (hstep : 0 ≤ row.constant / (-c))
    (hrest : ∀ (v : Var) (r : DictValue), d[v]? = some r → v ≠ z → v ≠ l →
      0 ≤ r.constant + coeff r.varMapSum e * (row.constant / (-c)))
    (h : pivot l e d = .ok d') : d'.Feasible z := by
  refine ⟨pivot_wellFormed hf.wellFormed h, ?_⟩
  · intro v r' hv hvz
    rw [eq_updatedRows_of_pivot_eq_ok hrow hc h, getElem?_updatedRows_eq_some_iff] at hv
    rcases hv with ⟨_, rfl⟩ | ⟨_, hvl, r, hr, rfl⟩
    · rw [pivotEnteringRow_constant]
      exact hstep
    · rw [substitute_constant, pivotEnteringRow_constant]
      exact hrest v r hr hvz hvl

/-- The case `removeBasic` needs: a pivot on a row with constant 0 keeps `Feasible`, whatever
the sign of the pivot coefficient. -/
theorem pivot_feasible_of_constant_eq_zero {z l e : Var} {d d' : Dict} {row : DictValue}
    {c : SimplexNum} (hf : d.Feasible z) (hrow : d[l]? = some row)
    (hc : row.varMapSum[e]? = some c) (hzero : row.constant = 0)
    (h : pivot l e d = .ok d') : d'.Feasible z := by
  have hstep : row.constant / (-c) = 0 := by rw [hzero, Rat.div_def, Rat.zero_mul]
  refine pivot_feasible hf hrow hc (by rw [hstep]; exact Rat.le_refl) ?_ h
  intro v r hr hvz _
  rw [hstep, Rat.mul_zero, Rat.add_zero]
  exact hf.constant_nonneg v r hr hvz

/-! ## Item 2: one step -/

theorem entering_pos {rowz : DictValue} {e : Var}
    (h : (rowz.varMapSum.filter (fun _ c => c > 0)).minKey? = some e) :
    0 < coeff rowz.varMapSum e := by
  have := (minKey?_filter_eq_some_coeff rowz.varMapSum _ e h).2
  simpa only [gt_iff_lt, decide_eq_true_eq] using this

theorem no_entering_nonpos {rowz : DictValue}
    (h : (rowz.varMapSum.filter (fun _ c => c > 0)).minKey? = none) (v : Var) :
    coeff rowz.varMapSum v ≤ 0 := by
  have := coeff_eq_zero_of_minKey?_filter_eq_none rowz.varMapSum _ h v
  grind

/-- **Item 2**, all four bullets. -/
theorem step {z l e : Var} {d : Dict} {rowz : DictValue} (hf : d.Feasible z)
    (hz : d[z]? = some rowz)
    (he : (rowz.varMapSum.filter (fun _ c => c > 0)).minKey? = some e)
    (hl : simplexPivot.ratioTest z d e = some l) :
    ∃ d', pivot l e d = .ok d' ∧ d'.Feasible z ∧ (∀ x, Dict.Sat d' x ↔ Dict.Sat d x) ∧
      ∃ rowz', d'[z]? = some rowz' ∧ rowz.constant ≤ rowz'.constant := by
  obtain ⟨hlz, row, hrow, hcneg, hconst, hmin⟩ := ratioTest_eq_some hl
  have hc := getElem?_of_coeff_neg hcneg
  have hc0 : coeff row.varMapSum e ≠ 0 := Rat.ne_of_lt hcneg
  have hpiv := pivot_eq_ok hrow hc
  have hstep : 0 ≤ row.constant / (-coeff row.varMapSum e) :=
    div_nonneg_of_pos hconst (by grind)
  have hed : e ∉ d := hf.wellFormed.not_mem_of_getElem?_eq_some hrow hc hc0
  have hze : z ≠ e := fun heq => hed (heq ▸ mem_of_getElem?_eq_some hz)
  refine ⟨_, hpiv, ?_, pivot_sat_iff_of_wellFormed hf.wellFormed hrow hc hc0 hpiv, ?_⟩
  · refine pivot_feasible hf hrow hc hstep (fun v r hr hvz _ => ?_) hpiv
    exact add_mul_nonneg_of_le_div (hf.constant_nonneg v r hr hvz) hstep
      (fun hs => hmin v r hvz hr hs (hf.constant_nonneg v r hr hvz))
  · obtain ⟨rowz', hz', hconst'⟩ := pivot_constant hrow hc hpiv hz hze (Ne.symm hlz)
    refine ⟨rowz', hz', ?_⟩
    rw [hconst']
    have := Rat.mul_nonneg (Rat.le_of_lt (entering_pos he)) hstep
    grind

/-! ## Item 3: the loop -/

/-- A run that answers started with an objective row: without one, a run with fuel reports
"impossible", and a run without fuel reports `.outOfFuel`. -/
theorem exists_objectiveRow_of_simplexPivot_eq_ok {fuel : Nat} {z : Var} {d : Dict}
    {r : Option Dict} (h : simplexPivot (fuel + 1) z d = .ok r) : ∃ rowz, d[z]? = some rowz := by
  cases hz : d[z]? with
  | none => rw [simplexPivot_succ_of_missing hz] at h; cases h
  | some rowz => exact ⟨rowz, rfl⟩

/-- **Item 3, first and fourth bullets.** -/
theorem simplexPivot_some {fuel : Nat} {z : Var} {d d' : Dict} (hf : d.Feasible z)
    (h : simplexPivot fuel z d = .ok (some d')) :
    d'.Feasible z ∧ (∀ x, Dict.Sat d' x ↔ Dict.Sat d x) ∧
      ∃ rowz', d'[z]? = some rowz' ∧ (∀ v, coeff rowz'.varMapSum v ≤ 0) ∧
        ∀ rowz, d[z]? = some rowz → rowz.constant ≤ rowz'.constant := by
  induction fuel generalizing d with
  | zero => rw [simplexPivot_zero] at h; cases h
  | succ fuel ih =>
    obtain ⟨rowz, hz⟩ := exists_objectiveRow_of_simplexPivot_eq_ok h
    cases he : (rowz.varMapSum.filter (fun _ c => c > 0)).minKey? with
    | none =>
      rw [simplexPivot_succ_of_optimal hz he] at h
      cases h
      refine ⟨hf, fun _ => Iff.rfl, rowz, hz, no_entering_nonpos he, fun rowz₀ h₀ => ?_⟩
      rw [hz] at h₀
      cases h₀
      exact Rat.le_refl
    | some e =>
      cases hl : simplexPivot.ratioTest z d e with
      | none => rw [simplexPivot_succ_of_unbounded hz he hl] at h; cases h
      | some l =>
        obtain ⟨d₁, hpiv, hf₁, hsat₁, rowz₁, hz₁, hconst₁⟩ := step hf hz he hl
        rw [simplexPivot_succ_of_pivot hz he hl, hpiv, ok_bind] at h
        obtain ⟨hf', hsat', rowz', hz', hopt, hconst'⟩ := ih hf₁ h
        refine ⟨hf', fun x => (hsat' x).trans (hsat₁ x), rowz', hz', hopt, fun rowz₀ h₀ => ?_⟩
        rw [hz] at h₀
        cases h₀
        exact Rat.le_trans hconst₁ (hconst' rowz₁ hz₁)

/-- **Item 3, second and fourth bullets.** -/
theorem simplexPivot_none {fuel : Nat} {z : Var} {d : Dict} (hf : d.Feasible z)
    (h : simplexPivot fuel z d = .ok none) :
    ∃ d' rowz' e, d'.Feasible z ∧ (∀ x, Dict.Sat d' x ↔ Dict.Sat d x) ∧ d'[z]? = some rowz' ∧
      0 < coeff rowz'.varMapSum e ∧
      (∀ (v : Var) (r : DictValue), v ≠ z → d'[v]? = some r → 0 ≤ coeff r.varMapSum e) ∧
      ∀ rowz, d[z]? = some rowz → rowz.constant ≤ rowz'.constant := by
  induction fuel generalizing d with
  | zero => rw [simplexPivot_zero] at h; cases h
  | succ fuel ih =>
    obtain ⟨rowz, hz⟩ := exists_objectiveRow_of_simplexPivot_eq_ok h
    cases he : (rowz.varMapSum.filter (fun _ c => c > 0)).minKey? with
    | none => rw [simplexPivot_succ_of_optimal hz he] at h; cases h
    | some e =>
      cases hl : simplexPivot.ratioTest z d e with
      | none =>
        refine ⟨d, rowz, e, hf, fun _ => Iff.rfl, hz, entering_pos he, fun v r hvz hv => ?_,
          fun rowz₀ h₀ => ?_⟩
        · exact ratioTest_eq_none hl v r hvz hv (hf.constant_nonneg v r hv hvz)
        · rw [hz] at h₀
          cases h₀
          exact Rat.le_refl
      | some l =>
        obtain ⟨d₁, hpiv, hf₁, hsat₁, rowz₁, hz₁, hconst₁⟩ := step hf hz he hl
        rw [simplexPivot_succ_of_pivot hz he hl, hpiv, ok_bind] at h
        obtain ⟨d', rowz', e', hf', hsat', hz', hpos, hray, hconst'⟩ := ih hf₁ h
        refine ⟨d', rowz', e', hf', fun x => (hsat' x).trans (hsat₁ x), hz', hpos, hray,
          fun rowz₀ h₀ => ?_⟩
        rw [hz] at h₀
        cases h₀
        exact Rat.le_trans hconst₁ (hconst' rowz₁ hz₁)

/-- **Item 3, third bullet; item 5, third theorem.** -/
theorem simplexPivot_error {fuel : Nat} {z : Var} {d : Dict} {err : SolverError}
    (hf : d.Feasible z) (hmem : z ∈ d) (h : simplexPivot fuel z d = .error err) :
    err = .outOfFuel := by
  induction fuel generalizing d with
  | zero => rw [simplexPivot_zero] at h; cases h; rfl
  | succ fuel ih =>
    obtain ⟨rowz, hz⟩ : ∃ rowz, d[z]? = some rowz := by
      cases hz : d[z]? with
      | none => exact absurd hmem (not_mem_of_getElem?_eq_none hz)
      | some rowz => exact ⟨rowz, rfl⟩
    cases he : (rowz.varMapSum.filter (fun _ c => c > 0)).minKey? with
    | none => rw [simplexPivot_succ_of_optimal hz he] at h; cases h
    | some e =>
      cases hl : simplexPivot.ratioTest z d e with
      | none => rw [simplexPivot_succ_of_unbounded hz he hl] at h; cases h
      | some l =>
        obtain ⟨d₁, hpiv, hf₁, -, rowz₁, hz₁, -⟩ := step hf hz he hl
        rw [simplexPivot_succ_of_pivot hz he hl, hpiv, ok_bind] at h
        exact ih hf₁ (mem_of_getElem?_eq_some hz₁) h

/-! ## Item 4: what the certificates mean. No `simplexPivot`, no `pivot`. -/

/-- Dictionaries with the same solutions have the same feasible points. -/
theorem Dict.feasiblePoint_congr {z : Var} {d d' : Dict} (h : ∀ x, Dict.Sat d' x ↔ Dict.Sat d x)
    (x : Assignment) : d'.FeasiblePoint z x ↔ d.FeasiblePoint z x :=
  and_congr_left fun _ => h x

/-- **Item 4, optimal**: the basic solution is a feasible point with objective value
`rowz.constant`. This half does not need the certificate. -/
theorem Dict.Feasible.feasiblePoint_extend_zero {z : Var} {d : Dict} {rowz : DictValue}
    (hf : d.Feasible z) (hz : d[z]? = some rowz) :
    d.FeasiblePoint z (d.extend (fun _ => 0)) ∧ d.extend (fun _ => 0) z = rowz.constant := by
  refine ⟨⟨Dict.sat_extend hf.wellFormed _, fun v hvz => ?_⟩, d.extend_zero_of_getElem?_eq_some hz⟩
  cases hv : d[v]? with
  | none =>
    rw [d.extend_of_getElem?_eq_none _ hv]
    exact Rat.le_refl
  | some row =>
    rw [d.extend_zero_of_getElem?_eq_some hv]
    exact hf.constant_nonneg v row hv hvz

/-- **Item 4, optimal**: the bound. Of `Feasible` it uses `WellFormed` only. -/
theorem Dict.FeasiblePoint.le_constant {z : Var} {d : Dict} {rowz : DictValue}
    (hwf : d.WellFormed) (hz : d[z]? = some rowz) (hopt : ∀ v, coeff rowz.varMapSum v ≤ 0)
    {y : Assignment} (hy : d.FeasiblePoint z y) : y z ≤ rowz.constant := by
  rw [hy.1 z rowz hz]
  apply rowz.value_le_constant
  intro v
  by_cases hvz : v = z
  · rw [hvz, hwf.coeff_self hz, Rat.zero_mul]
    exact Rat.le_refl
  · have h1 := hopt v
    have h2 := Rat.mul_nonneg (a := -coeff rowz.varMapSum v) (by grind) (hy.2 v hvz)
    grind

/-- **Item 4, unbounded**: every point of the ray of `e` is a feasible point, with the
objective value `rowz.constant + coeff rowz.varMapSum e * t`. This half does not need
`0 < coeff rowz.varMapSum e`. -/
theorem Dict.Feasible.feasiblePoint_extend_single {z e : Var} {d : Dict} {rowz : DictValue}
    (hf : d.Feasible z) (hz : d[z]? = some rowz)
    (hray : ∀ (v : Var) (r : DictValue), v ≠ z → d[v]? = some r → 0 ≤ coeff r.varMapSum e)
    {t : SimplexNum} (ht : 0 ≤ t) :
    d.FeasiblePoint z (d.extend (fun w => if w = e then t else 0)) ∧
      d.extend (fun w => if w = e then t else 0) z
        = rowz.constant + coeff rowz.varMapSum e * t := by
  refine ⟨⟨Dict.sat_extend hf.wellFormed _, fun v hvz => ?_⟩,
    d.extend_single_of_getElem?_eq_some e t hz⟩
  cases hv : d[v]? with
  | none =>
    rw [d.extend_of_getElem?_eq_none _ hv]
    by_cases hve : v = e
    · rw [ite_eq_left hve]; exact ht
    · rw [ite_eq_right hve]; exact Rat.le_refl
  | some row =>
    rw [d.extend_single_of_getElem?_eq_some e t hv]
    exact Rat.add_nonneg (hf.constant_nonneg v row hv hvz)
      (Rat.mul_nonneg (hray v row hvz hv) ht)

/-- **Item 4, unbounded**: hence the objective passes every bound. -/
theorem Dict.Feasible.exists_feasiblePoint_gt {z e : Var} {d : Dict} {rowz : DictValue}
    (hf : d.Feasible z) (hz : d[z]? = some rowz) (hpos : 0 < coeff rowz.varMapSum e)
    (hray : ∀ (v : Var) (r : DictValue), v ≠ z → d[v]? = some r → 0 ≤ coeff r.varMapSum e)
    (bound : SimplexNum) : ∃ y, d.FeasiblePoint z y ∧ bound < y z := by
  obtain ⟨t, ht, hlt⟩ := exists_nonneg_lt_add_mul rowz.constant _ bound hpos
  obtain ⟨hpoint, hval⟩ := hf.feasiblePoint_extend_single hz hray ht
  exact ⟨_, hpoint, hval ▸ hlt⟩

/-! ## Item 5: the packaged results, as `plan.md:90-100` -/

theorem simplexPivot_optimal {fuel : Nat} {z : Var} {d d' : Dict} (hf : d.Feasible z)
    (h : simplexPivot fuel z d = .ok (some d')) :
    ∃ rowz', d'[z]? = some rowz' ∧ d'.Feasible z ∧ (∀ x, Dict.Sat d' x ↔ Dict.Sat d x) ∧
      Dict.FeasiblePoint z d (Dict.extend d' (fun _ => 0)) ∧
      Dict.extend d' (fun _ => 0) z = rowz'.constant ∧
      ∀ y, Dict.FeasiblePoint z d y → y z ≤ rowz'.constant := by
  obtain ⟨hf', hsat, rowz', hz', hopt, -⟩ := simplexPivot_some hf h
  obtain ⟨hpoint, hval⟩ := hf'.feasiblePoint_extend_zero hz'
  exact ⟨rowz', hz', hf', hsat, (Dict.feasiblePoint_congr hsat _).mp hpoint, hval,
    fun y hy => ((Dict.feasiblePoint_congr hsat y).mpr hy).le_constant hf'.wellFormed hz' hopt⟩

theorem simplexPivot_unbounded {fuel : Nat} {z : Var} {d : Dict} (hf : d.Feasible z)
    (h : simplexPivot fuel z d = .ok none) :
    ∀ bound, ∃ y, Dict.FeasiblePoint z d y ∧ bound < y z := by
  obtain ⟨d', rowz', e, hf', hsat, hz', hpos, hray, -⟩ := simplexPivot_none hf h
  intro bound
  obtain ⟨y, hy, hlt⟩ := hf'.exists_feasiblePoint_gt hz' hpos hray bound
  exact ⟨y, (Dict.feasiblePoint_congr hsat y).mp hy, hlt⟩

end Linear.Simplex

open Linear.Simplex in
#print axioms ratioTest_eq_some
open Linear.Simplex in
#print axioms simplexPivot_optimal
open Linear.Simplex in
#print axioms simplexPivot_unbounded
open Linear.Simplex in
#print axioms simplexPivot_error
open Linear.Simplex in
#print axioms pivot_feasible_of_constant_eq_zero

/-! ## What the variant buys: `Feasible` now describes a dictionary with no objective row

`runPhaseOne` returns such a dictionary when there are no artificial variables
(`TwoPhase.lean:321-328`). Its basic solution is a feasible point, by the same lemma as for any
other feasible dictionary, with the value 0 at the absent `z`. -/

namespace Linear.Simplex

theorem Dict.Feasible.feasiblePoint_extend_zero' {z : Var} {d : Dict} (hf : d.Feasible z) :
    d.FeasiblePoint z (d.extend (fun _ => 0)) := by
  refine ⟨Dict.sat_extend hf.wellFormed _, fun v hvz => ?_⟩
  cases hv : d[v]? with
  | none =>
    rw [d.extend_of_getElem?_eq_none _ hv]
    exact Rat.le_refl
  | some row =>
    rw [d.extend_zero_of_getElem?_eq_some hv]
    exact hf.constant_nonneg v row hv hvz

end Linear.Simplex

