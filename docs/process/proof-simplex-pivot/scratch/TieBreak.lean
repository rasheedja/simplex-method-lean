import Linear

/-!
Plan review round 2 (proof/simplex-pivot): Revision 2 item 3 asks that `ratioTest_eq_some`
also give the tie-break. This is the statement, proved. The lemmas before it are copied from
`Plan.lean` (the order, `mem_ratios`, the lookup from a negative coefficient).

    nix develop -c lake env lean docs/process/proof-simplex-pivot/scratch/TieBreak.lean

Expected: no errors, no warnings, one `#print axioms` line.
-/

set_option autoImplicit false

namespace Linear.Simplex

open Std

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

/-- **Item 1, first bullet, with the tie-break** (Revision 2 item 3). The last conjunct is
new: among the rows with the smallest ratio, the leaving variable is the least. -/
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
      mem_ratios.mpr ⟨r, _, hr, hvz, getElem?_of_coeff_neg hs, hs, hrconst, rfl⟩
    have hnot := minimumBy_not_lt _ ratioLt_irrefl ratioLt_trans _ _ hsmallest _ hmem
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff,
      beq_eq_false_iff_ne, ne_eq] at hnot
    rw [hcoeff, ← hratio]
    refine ⟨Rat.not_lt.mp hnot.1, fun heq => ?_⟩
    rcases hnot.2 with hne | hlt
    · exact absurd heq.symm hne
    · exact Nat.le_of_not_lt hlt

end Linear.Simplex

open Linear.Simplex in
#print axioms ratioTest_eq_some
