import Linear

/-!
Review round 1 (proof/pivot), item 4: is the library usable for the next branch?

    nix develop -c lake env lean docs/process/proof-pivot/review-scratch/NextStep.lean

The heart of the `simplexPivot` proof, with `Proofs/Dict.lean`, `Proofs/Pivot.lean` and
`Proofs/LinearExpr.lean` only. Solver definitions are unfolded; `DictValue.value`, `Dict.Sat`,
`Dict.WellFormed`, `Dict.extend`, `evalLinear` never are.

Expected: no errors, no warnings, no output.
-/

set_option autoImplicit false

namespace ReviewNextStep

open Linear.Simplex Std

/-- What `simplexPivot` keeps: every row other than the objective's has a non-negative
constant. -/
def Feasible (z : Var) (d : Dict) : Prop :=
  ∀ (v : Var) (row : DictValue), d[v]? = some row → v ≠ z → 0 ≤ row.constant

/-! ## Arithmetic the step needs and core does not have -/

/-- Core has `Rat.lt_div_iff` and `Rat.div_lt_iff`, and no `≤` form. -/
theorem le_div_iff {a b c : SimplexNum} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  rw [← Rat.not_lt, ← Rat.not_lt, Rat.div_lt_iff hc]

theorem div_nonneg {a b : SimplexNum} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

/-- The inequality behind "the ratio test keeps a row feasible". -/
theorem ratio_keeps_nonneg {b s t : SimplexNum} (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hmin : s < 0 → t ≤ b / (-s)) : 0 ≤ b + s * t := by
  by_cases hs : s < 0
  · have h := (le_div_iff (by grind : (0 : SimplexNum) < -s)).mp (hmin hs)
    grind
  · exact Rat.add_nonneg hb (Rat.mul_nonneg (Rat.not_lt.mp hs) ht)

/-! ## The selections -/

/-- The entering variable: a key of the objective row with a positive coefficient. -/
theorem entering_pos {zrow : DictValue} {e : Var}
    (h : (zrow.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? = some e) :
    0 < coeff zrow.varMapSum e := by
  have := (minKey?_filter_eq_some_coeff zrow.varMapSum _ e h).2
  simpa only [gt_iff_lt, decide_eq_true_eq] using this

/-- No entering variable: no coefficient of the objective row is positive. -/
theorem no_entering_nonpos {zrow : DictValue}
    (h : (zrow.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? = none) (v : Var) :
    coeff zrow.varMapSum v ≤ 0 := by
  have := coeff_eq_zero_of_minKey?_filter_eq_none zrow.varMapSum _ h v
  grind

/-- The leaving variable the ratio test returns: a row other than the objective's, with a
negative coefficient at the entering variable and a non-negative constant. -/
theorem ratioTest_eq_some {z e l : Var} {d : Dict}
    (h : simplexPivot.ratioTest z d e = some l) :
    ∃ row c, d[l]? = some row ∧ row.varMapSum[e]? = some c ∧ c < 0 ∧ 0 ≤ row.constant ∧ l ≠ z := by
  unfold simplexPivot.ratioTest at h
  split at h
  · cases h
  · rename_i smallest hsmallest
    cases h
    have hmem := minimumBy_mem _ _ _ hsmallest
    unfold simplexPivot.ratioTest.ratios at hmem
    rw [List.mem_filterMap] at hmem
    obtain ⟨⟨v, row⟩, hvrow, hsome⟩ := hmem
    have hlook : d[v]? = some row := TreeMap.mem_toList_iff_getElem?_eq_some.mp hvrow
    by_cases hvz : v = z
    · simp only [hvz, ne_eq, not_true_eq_false, ↓reduceIte] at hsome
      cases hsome
    · simp only [ne_eq, hvz, not_false_eq_true, ↓reduceIte] at hsome
      cases hc : row.varMapSum[e]? with
      | none => simp only [hc] at hsome; cases hsome
      | some c =>
        simp only [hc] at hsome
        by_cases hcond : c < 0 ∧ row.constant ≥ 0
        · rw [ite_eq_left hcond] at hsome
          cases hsome
          exact ⟨row, c, hlook, hc, hcond.1, hcond.2, hvz⟩
        · rw [ite_eq_right hcond] at hsome
          cases hsome

/-- No leaving variable: no feasible row other than the objective's has a negative coefficient
at the entering variable. -/
theorem ratioTest_eq_none {z e : Var} {d : Dict} (h : simplexPivot.ratioTest z d e = none)
    (v : Var) (r : DictValue) (hv : d[v]? = some r) (hvz : v ≠ z) (hconst : 0 ≤ r.constant) :
    0 ≤ coeff r.varMapSum e := by
  unfold simplexPivot.ratioTest at h
  split at h
  · rename_i hnone
    rw [minimumBy_eq_none_iff] at hnone
    unfold simplexPivot.ratioTest.ratios at hnone
    have hf := List.filterMap_eq_nil_iff.mp hnone (v, r)
      (TreeMap.mem_toList_iff_getElem?_eq_some.mpr hv)
    simp only [ne_eq, hvz, not_false_eq_true, ↓reduceIte] at hf
    cases hc : r.varMapSum[e]? with
    | none =>
      rw [coeff_of_getElem?_eq_none hc]
      exact Rat.le_refl
    | some c =>
      rw [coeff_of_getElem?_eq_some hc]
      simp only [hc] at hf
      by_cases hcond : c < 0 ∧ r.constant ≥ 0
      · rw [ite_eq_left hcond] at hf
        cases hf
      · exact Rat.not_lt.mp fun hlt => hcond ⟨hlt, hconst⟩
  · cases h

/-! ## One step of the loop -/

/-- **One pivot of `simplexPivot`.** With the entering variable `e` chosen from the objective
row `zrow`, a leaving row with `c < 0`, and the minimality the ratio test gives, the pivoted
dictionary is well-formed, has the same solutions, is feasible, still has an objective row,
and that row's constant has not gone down. -/
theorem step {z l e : Var} {d d' : Dict} {zrow row : DictValue} {c : SimplexNum}
    (hwf : d.WellFormed) (hfeas : Feasible z d)
    (hz : d[z]? = some zrow)
    (he : (zrow.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? = some e)
    (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c) (hcneg : c < 0) (hlz : l ≠ z)
    (hmin : ∀ (v : Var) (r : DictValue) (s : SimplexNum), d[v]? = some r → v ≠ z →
      r.varMapSum[e]? = some s → s < 0 → 0 ≤ r.constant →
      row.constant / (-c) ≤ r.constant / (-s))
    (h : pivot l e d = .ok d') :
    d'.WellFormed ∧ (∀ x, d'.Sat x ↔ d.Sat x) ∧ Feasible z d' ∧
      ∃ zrow', d'[z]? = some zrow' ∧ zrow.constant ≤ zrow'.constant := by
  have hc0 : c ≠ 0 := Rat.ne_of_lt hcneg
  have hcpos : (0 : SimplexNum) < -c := by grind
  -- the step length
  have ht : 0 ≤ row.constant / (-c) := div_nonneg (hfeas l row hrow hlz) hcpos
  -- the entering variable is not basic, so it is not the objective variable
  have hed : e ∉ d := hwf.not_mem_of_getElem?_eq_some hrow hc hc0
  have hze : z ≠ e := fun heq => hed (heq ▸ mem_of_getElem?_eq_some hz)
  refine ⟨pivot_wellFormed hwf h, pivot_sat_iff_of_wellFormed hwf hrow hc hc0 h, ?_, ?_⟩
  · -- feasibility: take a row of the NEW dictionary and find where it came from
    intro v r' hv hvz
    rw [eq_updatedRows_of_pivot_eq_ok hrow hc h, getElem?_updatedRows_eq_some_iff] at hv
    rcases hv with ⟨_, rfl⟩ | ⟨_, _, r, hr, rfl⟩
    · rw [pivotEnteringRow_constant]
      exact ht
    · rw [substitute_constant, pivotEnteringRow_constant]
      refine ratio_keeps_nonneg (hfeas v r hr hvz) ht fun hs => ?_
      exact hmin v r _ hr hvz (getElem?_eq_some_coeff (mem_of_coeff_ne_zero (Rat.ne_of_lt hs))) hs
        (hfeas v r hr hvz)
  · -- the objective row: `pivot_constant` is the forward form, and fits here
    obtain ⟨zrow', hz', hconst⟩ := pivot_constant hrow hc h hz hze (Ne.symm hlz)
    refine ⟨zrow', hz', ?_⟩
    rw [hconst]
    have := Rat.mul_nonneg (Rat.le_of_lt (entering_pos he)) ht
    grind

/-! ## The whole loop: same solutions, still well-formed

The induction on fuel, with the real `simplexPivot`. Only `WellFormed` is carried. -/

theorem simplexPivot_sat_iff (fuel : Nat) (z : Var) (d d' : Dict) (hwf : d.WellFormed)
    (h : simplexPivot fuel z d = .ok (some d')) :
    d'.WellFormed ∧ ∀ x, d'.Sat x ↔ d.Sat x := by
  induction fuel generalizing d with
  | zero => cases h
  | succ fuel ih =>
    unfold simplexPivot at h
    split at h
    · cases h
    · rename_i zrow hz
      split at h
      · cases h
        exact ⟨hwf, fun _ => Iff.rfl⟩
      · rename_i e he
        split at h
        · cases h
        · rename_i l hl
          obtain ⟨row, c, hrow, hc, hcneg, -, -⟩ := ratioTest_eq_some hl
          rw [pivot_eq_ok hrow hc] at h
          have hstep := pivot_eq_ok hrow hc
          obtain ⟨hwf', hsat'⟩ := ih _ (pivot_wellFormed hwf hstep) h
          exact ⟨hwf', fun x => (hsat' x).trans
            (pivot_sat_iff_of_wellFormed hwf hrow hc (Rat.ne_of_lt hcneg) hstep x)⟩

/-! ## Optimality, via `Dict.extend` -/

/-- **The optimality bound.** When no coefficient of the objective row is positive, every
solution that is non-negative off the objective variable has an objective value at most the
row's constant. `WellFormed` is used once: the objective variable has coefficient 0 in its own
row, so its sign does not matter. -/
theorem objective_le_constant {z : Var} {d : Dict} {zrow : DictValue} (hwf : d.WellFormed)
    (hz : d[z]? = some zrow)
    (hnone : (zrow.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? = none)
    (x : Assignment) (hx : d.Sat x) (hnn : ∀ v, v ≠ z → 0 ≤ x v) : x z ≤ zrow.constant := by
  rw [hx z zrow hz]
  -- there is no `value` lemma for a sign, so the definition has to be opened here
  unfold DictValue.value
  have hle : evalLinear zrow.varMapSum x ≤ 0 := by
    apply evalLinear_nonpos
    intro v
    by_cases hvz : v = z
    · rw [hvz, hwf.coeff_self hz, Rat.zero_mul]
      exact Rat.le_refl
    · have h1 := no_entering_nonpos hnone v
      have h2 := Rat.mul_nonneg (a := -coeff zrow.varMapSum v) (by grind) (hnn v hvz)
      grind
  grind

/-- The basic solution is a solution, is non-negative off the objective variable when the
dictionary is feasible, and has the objective value `zrow.constant`. -/
theorem basicSolution {z : Var} {d : Dict} {zrow : DictValue} (hwf : d.WellFormed)
    (hfeas : Feasible z d) (hz : d[z]? = some zrow) :
    d.Sat (d.extend (fun _ => 0)) ∧ (∀ v, v ≠ z → 0 ≤ d.extend (fun _ => 0) v) ∧
      d.extend (fun _ => 0) z = zrow.constant := by
  refine ⟨Dict.sat_extend hwf _, fun v hvz => ?_, d.extend_zero_of_getElem?_eq_some hz⟩
  cases hv : d[v]? with
  | none =>
    rw [d.extend_of_getElem?_eq_none _ hv]
    exact Rat.le_refl
  | some row =>
    rw [d.extend_zero_of_getElem?_eq_some hv]
    exact hfeas v row hv hvz

/-- **Optimality.** The basic solution of a feasible, well-formed dictionary with no positive
objective coefficient is at least as good as every solution that is non-negative off the
objective variable. -/
theorem optimal {z : Var} {d : Dict} {zrow : DictValue} (hwf : d.WellFormed)
    (hz : d[z]? = some zrow)
    (hnone : (zrow.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? = none)
    (x : Assignment) (hx : d.Sat x) (hnn : ∀ v, v ≠ z → 0 ≤ x v) :
    x z ≤ d.extend (fun _ => 0) z := by
  rw [d.extend_zero_of_getElem?_eq_some hz]
  exact objective_le_constant hwf hz hnone x hx hnn

/-! ## Unboundedness: the ray of the entering variable -/

/-- A point of the ray of the entering variable: a solution, with objective value
`zrow.constant + coeff zrow e * t`, and non-negative off the objective variable when no row
has a negative coefficient at `e`. -/
theorem ray {z e : Var} {d : Dict} {zrow : DictValue} (hwf : d.WellFormed)
    (hfeas : Feasible z d) (hz : d[z]? = some zrow)
    (hno : ∀ (v : Var) (r : DictValue), d[v]? = some r → v ≠ z → 0 ≤ coeff r.varMapSum e)
    (t : SimplexNum) (ht : 0 ≤ t) :
    d.Sat (d.extend (fun w => if w = e then t else 0)) ∧
      (∀ v, v ≠ z → 0 ≤ d.extend (fun w => if w = e then t else 0) v) ∧
      d.extend (fun w => if w = e then t else 0) z
        = zrow.constant + coeff zrow.varMapSum e * t := by
  refine ⟨Dict.sat_extend hwf _, fun v hvz => ?_, d.extend_single_of_getElem?_eq_some e t hz⟩
  cases hv : d[v]? with
  | none =>
    rw [d.extend_of_getElem?_eq_none _ hv]
    by_cases hve : v = e
    · rw [ite_eq_left hve]; exact ht
    · rw [ite_eq_right hve]; exact Rat.le_refl
  | some row =>
    rw [d.extend_single_of_getElem?_eq_some e t hv]
    exact Rat.add_nonneg (hfeas v row hv hvz) (Rat.mul_nonneg (hno v row hv hvz) ht)

/-- **Unboundedness.** When the ratio test finds no leaving variable, every point of the ray
is a solution that is non-negative off the objective variable, and the objective grows without
bound along it (its coefficient at `e` is positive). -/
theorem unbounded {z e : Var} {d : Dict} {zrow : DictValue} (hwf : d.WellFormed)
    (hfeas : Feasible z d) (hz : d[z]? = some zrow)
    (he : (zrow.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? = some e)
    (hnone : simplexPivot.ratioTest z d e = none) (t : SimplexNum) (ht : 0 ≤ t) :
    d.Sat (d.extend (fun w => if w = e then t else 0)) ∧
      (∀ v, v ≠ z → 0 ≤ d.extend (fun w => if w = e then t else 0) v) ∧
      d.extend (fun w => if w = e then t else 0) z
        = zrow.constant + coeff zrow.varMapSum e * t ∧ 0 < coeff zrow.varMapSum e :=
  have h := ray hwf hfeas hz
    (fun v r hv hvz => ratioTest_eq_none hnone v r hv hvz (hfeas v r hv hvz)) t ht
  ⟨h.1, h.2.1, h.2.2, entering_pos he⟩

end ReviewNextStep
