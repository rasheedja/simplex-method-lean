import Linear

/-!
The statements the plan fixes (`plan.md` with Revision 2, `plan-review-round1.md`,
`plan-review-round2.md`), written out as the plan and the reviews write them and
closed by the library's theorem of the same name. If a library statement were
weaker than, or different from, the agreed one, the matching `example` would not
elaborate.

    nix develop -c lake env lean docs/process/proof-simplex-pivot/impl-check/Statements.lean

Expected: no output.
-/

set_option autoImplicit false

namespace Linear.Simplex

open Std

/-! ## The two definitions (Revision 2 items 1 and 2) -/

example (z : Var) (dict : Dict) :
    Dict.Feasible z dict ↔
      dict.WellFormed ∧
        ∀ (var : Var) (row : DictValue), dict[var]? = some row → var ≠ z → 0 ≤ row.constant :=
  ⟨fun h => ⟨h.wellFormed, h.constant_nonneg⟩, fun h => ⟨h.1, h.2⟩⟩

example (z : Var) (dict : Dict) (x : Assignment) :
    Dict.FeasiblePoint z dict x = (Dict.Sat dict x ∧ ∀ var, var ≠ z → 0 ≤ x var) := rfl

/-- The plan's notation elaborates. -/
example (d : Dict) (z : Var) (x : Assignment) : Prop := d.Feasible z ∧ d.FeasiblePoint z x

/-! ## Library additions (Revision 2 item 6; review round 1, point 6) -/

example {a b c : SimplexNum} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := le_div_iff_mul_le hc

example {a b : SimplexNum} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := div_nonneg_of_pos ha hb

example {b s t : SimplexNum} (hb : 0 ≤ b) (ht : 0 ≤ t) (hmin : s < 0 → t ≤ b / (-s)) :
    0 ≤ b + s * t := add_mul_nonneg_of_le_div hb ht hmin

example (k c bound : SimplexNum) (hc : 0 < c) : ∃ t, 0 ≤ t ∧ bound < k + c * t :=
  exists_nonneg_lt_add_mul k c bound hc

example {expr : VarLitMapSum} {v : Var} (h : coeff expr v ≠ 0) :
    expr[v]? = some (coeff expr v) := getElem?_eq_some_coeff_of_coeff_ne_zero h

/-! ## Item 1: the ratio test (review round 1, point 4; round 2 for the tie-break) -/

example {z e : Var} {d : Dict} {p : SimplexNum × Var} :
    p ∈ simplexPivot.ratioTest.ratios z d e ↔
      ∃ row c, d[p.2]? = some row ∧ p.2 ≠ z ∧ row.varMapSum[e]? = some c ∧ c < 0 ∧
        0 ≤ row.constant ∧ p.1 = row.constant / (-c) := mem_ratios

example {z e l : Var} {d : Dict} (h : simplexPivot.ratioTest z d e = some l) :
    l ≠ z ∧ ∃ row, d[l]? = some row ∧ coeff row.varMapSum e < 0 ∧ 0 ≤ row.constant ∧
      ∀ (v : Var) (r : DictValue), v ≠ z → d[v]? = some r → coeff r.varMapSum e < 0 →
        0 ≤ r.constant →
        row.constant / (-coeff row.varMapSum e) ≤ r.constant / (-coeff r.varMapSum e) ∧
        (row.constant / (-coeff row.varMapSum e) = r.constant / (-coeff r.varMapSum e) →
          l ≤ v) := ratioTest_eq_some h

/-- `plan.md` item 1, second bullet: "for every `v ≠ z` with `d[v]? = some r` and
`0 ≤ r.constant`: `0 ≤ coeff r.varMapSum e`". -/
example {z e : Var} {d : Dict} (h : simplexPivot.ratioTest z d e = none) :
    ∀ (v : Var) (r : DictValue), v ≠ z → d[v]? = some r → 0 ≤ r.constant →
      0 ≤ coeff r.varMapSum e := fun _ _ hvz hv hconst => ratioTest_eq_none h hvz hv hconst

/-! ## Item 2: `Feasible` under a pivot, and one step (Revision 2 item 4; round 2, note 1) -/

example {z l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum}
    (hf : d.Feasible z) (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c)
    (hstep : 0 ≤ row.constant / (-c))
    (hrest : ∀ (v : Var) (r : DictValue), d[v]? = some r → v ≠ z → v ≠ l →
      0 ≤ r.constant + coeff r.varMapSum e * (row.constant / (-c)))
    (h : pivot l e d = .ok d') : d'.Feasible z := pivot_feasible hf hrow hc hstep hrest h

example {z l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum} (hf : d.Feasible z)
    (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c) (hzero : row.constant = 0)
    (h : pivot l e d = .ok d') : d'.Feasible z :=
  pivot_feasible_of_constant_eq_zero hf hrow hc hzero h

/-- `plan.md` item 2, the four bullets. -/
example {z l e : Var} {d : Dict} {rowz : DictValue} (hf : d.Feasible z)
    (hz : d[z]? = some rowz)
    (he : (rowz.varMapSum.filter (fun _ c => c > 0)).minKey? = some e)
    (hl : simplexPivot.ratioTest z d e = some l) :
    ∃ d', pivot l e d = .ok d' ∧ d'.Feasible z ∧ (∀ x, Dict.Sat d' x ↔ Dict.Sat d x) ∧
      ∃ rowz', d'[z]? = some rowz' ∧ rowz.constant ≤ rowz'.constant :=
  simplexPivot_step hf hz he hl

/-! ## Item 3: the loop (Revision 2 item 7: without the whole-run objective constant) -/

/-- First bullet, in the plan's form: "for `d'[z]? = some rowz'`". The library's
theorem also says that there is such a row. -/
example {fuel : Nat} {z : Var} {d d' : Dict} (hf : d.Feasible z)
    (h : simplexPivot fuel z d = .ok (some d')) :
    d'.Feasible z ∧ (∀ x, Dict.Sat d' x ↔ Dict.Sat d x) ∧
      ∀ rowz', d'[z]? = some rowz' → ∀ v, coeff rowz'.varMapSum v ≤ 0 := by
  obtain ⟨hf', hsat, rowz', hz', hopt⟩ := simplexPivot_some hf h
  refine ⟨hf', hsat, fun rowz'' hz'' => ?_⟩
  rw [hz'] at hz''
  cases hz''
  exact hopt

/-- Second bullet. -/
example {fuel : Nat} {z : Var} {d : Dict} (hf : d.Feasible z)
    (h : simplexPivot fuel z d = .ok none) :
    ∃ d' rowz' e, Dict.Feasible z d' ∧ (∀ x, Dict.Sat d' x ↔ Dict.Sat d x) ∧
      d'[z]? = some rowz' ∧ 0 < coeff rowz'.varMapSum e ∧
      ∀ (v : Var) (r : DictValue), v ≠ z → d'[v]? = some r → 0 ≤ coeff r.varMapSum e :=
  simplexPivot_none hf h

/-! ## Item 4 (Revision 2 item 5): the five statements of review round 1, point 6, with the
forms round 2, note 2, fixes -/

example {z : Var} {d d' : Dict} (h : ∀ x, Dict.Sat d' x ↔ Dict.Sat d x) (x : Assignment) :
    d'.FeasiblePoint z x ↔ d.FeasiblePoint z x := Dict.feasiblePoint_congr h x

example {z : Var} {d : Dict} (hf : d.Feasible z) : d.FeasiblePoint z (d.extend (fun _ => 0)) :=
  Dict.Feasible.feasiblePoint_extend_zero hf

example {z : Var} {d : Dict} {rowz : DictValue} {y : Assignment} (hwf : d.WellFormed)
    (hz : d[z]? = some rowz) (hopt : ∀ v, coeff rowz.varMapSum v ≤ 0)
    (hy : d.FeasiblePoint z y) : y z ≤ rowz.constant :=
  Dict.FeasiblePoint.le_constant hwf hz hopt hy

example {z e : Var} {d : Dict} {t : SimplexNum} (hf : d.Feasible z)
    (hray : ∀ (v : Var) (r : DictValue), v ≠ z → d[v]? = some r → 0 ≤ coeff r.varMapSum e)
    (ht : 0 ≤ t) : d.FeasiblePoint z (d.extend (fun w => if w = e then t else 0)) :=
  Dict.Feasible.feasiblePoint_extend_single hf hray ht

example {z e : Var} {d : Dict} {rowz : DictValue} (hf : d.Feasible z) (hz : d[z]? = some rowz)
    (hpos : 0 < coeff rowz.varMapSum e)
    (hray : ∀ (v : Var) (r : DictValue), v ≠ z → d[v]? = some r → 0 ≤ coeff r.varMapSum e)
    (bound : SimplexNum) : ∃ y, d.FeasiblePoint z y ∧ bound < y z :=
  Dict.Feasible.exists_feasiblePoint_gt hf hz hpos hray bound

/-! ## Item 5: the packaged results, as `plan.md:90-100` with Revision 2 item 1 -/

example {fuel : Nat} {z : Var} {d d' : Dict} (hf : d.Feasible z)
    (h : simplexPivot fuel z d = .ok (some d')) :
    ∃ rowz', d'[z]? = some rowz' ∧ d'.Feasible z ∧ (∀ x, Dict.Sat d' x ↔ Dict.Sat d x) ∧
      Dict.FeasiblePoint z d (Dict.extend d' (fun _ => 0)) ∧
      Dict.extend d' (fun _ => 0) z = rowz'.constant ∧
      ∀ y, Dict.FeasiblePoint z d y → y z ≤ rowz'.constant := simplexPivot_optimal hf h

example {fuel : Nat} {z : Var} {d : Dict} (hf : d.Feasible z)
    (h : simplexPivot fuel z d = .ok none) :
    ∀ bound, ∃ y, Dict.FeasiblePoint z d y ∧ bound < y z := simplexPivot_unbounded hf h

example {fuel : Nat} {z : Var} {d : Dict} {err : SolverError} (hf : d.Feasible z) (hz : z ∈ d)
    (h : simplexPivot fuel z d = .error err) : err = .outOfFuel := simplexPivot_error hf hz h

end Linear.Simplex
