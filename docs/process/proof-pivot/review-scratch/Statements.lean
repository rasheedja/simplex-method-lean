import Linear

/-!
Review round 1 (proof/pivot), items 1 and 2: the definitions are the agreed ones, and every
agreed statement is in the library at least as strongly as agreed.

    nix develop -c lake env lean docs/process/proof-pivot/review-scratch/Statements.lean

Each `example` states a deliverable as `plan.md` (with Revision 2) or
`plan-review-round1.md` states it, and its proof is the library theorem applied to the
hypotheses. A weaker library statement, or one with an extra hypothesis, would not typecheck.

Expected: no errors, no warnings, no output.
-/

set_option autoImplicit false

namespace ReviewStatements

open Linear.Simplex Std

/-! ## 1. The definitions (`plan.md:17-36`, Revision 2 items 1 and 7)

Each is definitionally the agreed term. The `match` of `extend` is checked by `rfl` too: the
two matchers are different constants with the same unfolding. -/

example : @DictValue.value
    = fun (row : DictValue) (x : Assignment) => row.constant + evalLinear row.varMapSum x := rfl

example : @Dict.Sat
    = fun (dict : Dict) (x : Assignment) =>
        ∀ (var : Var) (row : DictValue), dict[var]? = some row → x var = row.value x := rfl

example : @Dict.WellFormed
    = fun (dict : Dict) =>
        ∀ (var : Var) (row : DictValue), dict[var]? = some row →
          ∀ basic, basic ∈ dict → coeff row.varMapSum basic = 0 := rfl

example : @Dict.extend
    = fun (dict : Dict) (y : Assignment) =>
        fun var => match dict[var]? with
          | some row => row.value y
          | none => y var := rfl

example : @Dict.WellFormedKeys
    = fun (dict : Dict) =>
        ∀ (var : Var) (row : DictValue), dict[var]? = some row →
          ∀ basic, basic ∈ dict → basic ∉ row.varMapSum := rfl

/-! ## 2. Item 1: inversion -/

example (l e : Var) (d d' : Dict) :
    pivot l e d = .ok d' ↔
      ∃ row c, d[l]? = some row ∧ row.varMapSum[e]? = some c ∧
        d' = pivot.updatedRows l e d (pivot.pivotEnteringRow l e row c) :=
  pivot_eq_ok_iff l e d d'

example (l e : Var) (d : Dict) (h : d[l]? = none) :
    pivot l e d = .error (.impossible "pivot: Basic variable not found in Dict") :=
  pivot_eq_error_basic l e d h

example (l e : Var) (d : Dict) (row : DictValue) (h : d[l]? = some row)
    (hc : row.varMapSum[e]? = none) :
    pivot l e d = .error (.impossible "pivot: non basic variable not found in basic row") :=
  pivot_eq_error_nonbasic l e d row h hc

/-- The messages are the solver's own (`TwoPhase.lean:89`, `:97`): with no row, and with a row
that lacks the key, `pivot` returns exactly these, by evaluation. -/
example : pivot 0 1 (∅ : Dict)
    = .error (.impossible "pivot: Basic variable not found in Dict") := rfl

/-! ## Item 2: lookups (Revision 2 item 3: on `pivot.updatedRows`, no hypothesis) -/

example (l e : Var) (d : Dict) (p : DictValue) (v : Var) :
    (pivot.updatedRows l e d p)[v]?
      = if v = e then some p
        else if v = l then none else d[v]?.map (pivot.substitute e p) :=
  getElem?_updatedRows l e d p v

example (l e : Var) (d : Dict) (p : DictValue) (v : Var) :
    v ∈ pivot.updatedRows l e d p ↔ v = e ∨ (v ∈ d ∧ v ≠ l) :=
  mem_updatedRows l e d p v

/-- The plan's first sentence (`plan.md:59`). -/
example {l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum}
    (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c) (h : pivot l e d = .ok d') :
    d'[e]? = some (pivot.pivotEnteringRow l e row c) := by
  rw [getElem?_of_pivot_eq_ok hrow hc h, ite_eq_left rfl]

/-- The plan's second sentence (`plan.md:59-60`). -/
example {l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum}
    (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c) (h : pivot l e d = .ok d')
    (v : Var) (hve : v ≠ e) :
    d'[v]? = (if v = l then none
      else d[v]?.map (pivot.substitute e (pivot.pivotEnteringRow l e row c))) := by
  rw [getElem?_of_pivot_eq_ok hrow hc h, ite_eq_right hve]

/-- The plan's third sentence (`plan.md:61`). -/
example {l e : Var} {d d' : Dict} (h : pivot l e d = .ok d') (v : Var) :
    v ∈ d' ↔ v = e ∨ (v ∈ d ∧ v ≠ l) :=
  mem_of_pivot_eq_ok h v

/-! ## Item 3: row values (Revision 2 item 5) -/

example (l e : Var) (row : DictValue) (c : SimplexNum) (x : Assignment) :
    (pivot.pivotEnteringRow l e row c).value x
      = (row.value x - coeff row.varMapSum e * x e
          + (-1 - (if e = l then 0 else coeff row.varMapSum l)) * x l) / (-c) :=
  value_pivotEnteringRow l e row c x

example (l e : Var) (row : DictValue) (c : SimplexNum) (x : Assignment)
    (hc : row.varMapSum[e]? = some c) (hl : coeff row.varMapSum l = 0) :
    (pivot.pivotEnteringRow l e row c).value x = (x l - (row.value x - c * x e)) / c :=
  value_pivotEnteringRow_of_coeff_eq_zero l e row c x hc hl

example (l e : Var) (row : DictValue) (c : SimplexNum) (x : Assignment)
    (hc : row.varMapSum[e]? = some c) (hc0 : c ≠ 0) (hl : coeff row.varMapSum l = 0) :
    x l = row.value x ↔ x e = (pivot.pivotEnteringRow l e row c).value x :=
  value_pivotEnteringRow_iff l e row c x hc hc0 hl

example (e : Var) (p r : DictValue) (x : Assignment) :
    (pivot.substitute e p r).value x = r.value x + coeff r.varMapSum e * (p.value x - x e) :=
  value_substitute e p r x

/-! ## Item 4: the main theorem, as `plan.md:72-75` -/

example {l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum}
    (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c) (hc0 : c ≠ 0)
    (hl : coeff row.varMapSum l = 0) (he : e ∉ d)
    (h : pivot l e d = .ok d') (x : Assignment) : d'.Sat x ↔ d.Sat x :=
  pivot_sat_iff hrow hc hc0 hl he h x

/-- Revision 2 item 4: the direction that needs no `he`. -/
example {l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum}
    (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c) (hc0 : c ≠ 0)
    (hl : coeff row.varMapSum l = 0)
    (h : pivot l e d = .ok d') (x : Assignment) (hs : d.Sat x) : d'.Sat x :=
  pivot_sat_of_sat hrow hc hc0 hl h x hs

/-! ## Item 5 as revised (Revision 2 item 4) -/

example {l e : Var} {d d' : Dict} (hwf : d.WellFormed) (h : pivot l e d = .ok d') :
    d'.WellFormed :=
  pivot_wellFormed hwf h

example {l e : Var} {d : Dict} {row : DictValue} {c : SimplexNum}
    (hwf : d.WellFormed) (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c)
    (hc0 : c ≠ 0) : e ∉ d :=
  hwf.not_mem_of_getElem?_eq_some hrow hc hc0

example {l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum}
    (hwf : d.WellFormed) (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c)
    (hc0 : c ≠ 0) (h : pivot l e d = .ok d') (x : Assignment) : d'.Sat x ↔ d.Sat x :=
  pivot_sat_iff_of_wellFormed hwf hrow hc hc0 h x

/-! ## Item 6: `extend` -/

example {d : Dict} (hwf : d.WellFormed) (y : Assignment) (v : Var) (row : DictValue)
    (h : d[v]? = some row) : row.value (d.extend y) = row.value y :=
  Dict.value_extend hwf y h

example {d : Dict} (hwf : d.WellFormed) (y : Assignment) : d.Sat (d.extend y) :=
  Dict.sat_extend hwf y

example (d : Dict) (y : Assignment) (v : Var) (hv : v ∉ d) : d.extend y v = y v :=
  d.extend_of_not_mem y hv

example {d : Dict} {x : Assignment} (hs : d.Sat x) : d.extend x = x :=
  Dict.extend_eq_self_of_sat hs

example {d : Dict} (hwf : d.WellFormed) (x : Assignment) : d.Sat x ↔ x = d.extend x :=
  Dict.sat_iff_eq_extend hwf x

example {d : Dict} (hwf : d.WellFormed) {x y : Assignment} (hx : d.Sat x) (hy : d.Sat y)
    (h : ∀ v, v ∉ d → x v = y v) : x = y :=
  Dict.eq_of_sat_of_agree hwf hx hy h

/-! ## Item 7: the basic solution -/

example (d : Dict) (v : Var) :
    d.extend (fun _ => 0) v = match d[v]? with
      | some row => row.constant
      | none => 0 :=
  d.extend_zero v

/-! ## Revision 2 item 7: the key-based invariant -/

example {d : Dict} (h : d.WellFormedKeys) : d.WellFormed := h.wellFormed

example {l e : Var} {d d' : Dict} (hwf : d.WellFormedKeys) (h : pivot l e d = .ok d') :
    d'.WellFormedKeys :=
  pivot_wellFormedKeys hwf h

/-! ## Revision 2 item 9: coefficients and constants -/

example (l e : Var) (row : DictValue) (c : SimplexNum) (v : Var) :
    coeff (pivot.pivotEnteringRow l e row c).varMapSum v
      = (if v = l then -1 else if v = e then 0 else coeff row.varMapSum v) / (-c) :=
  coeff_pivotEnteringRow l e row c v

example (e : Var) (p r : DictValue) (v : Var) :
    coeff (pivot.substitute e p r).varMapSum v
      = coeff r.varMapSum e * coeff p.varMapSum v
        + (if v = e then 0 else coeff r.varMapSum v) :=
  coeff_substitute e p r v

example (l e : Var) (row : DictValue) (c : SimplexNum) :
    (pivot.pivotEnteringRow l e row c).constant = row.constant / (-c) :=
  pivotEnteringRow_constant l e row c

example (e : Var) (p r : DictValue) :
    (pivot.substitute e p r).constant = r.constant + coeff r.varMapSum e * p.constant :=
  substitute_constant e p r

example (row : DictValue) (e : Var) (t : SimplexNum) :
    row.value (fun v => if v = e then t else 0) = row.constant + coeff row.varMapSum e * t :=
  row.value_single e t

example (row : DictValue) (x w : Assignment) (t : SimplexNum) :
    row.value (fun v => x v + t * w v) = row.value x + t * evalLinear row.varMapSum w :=
  row.value_add_mul x w t

example {l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum}
    (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c)
    (h : pivot l e d = .ok d') {v : Var} {r : DictValue} (hv : d[v]? = some r)
    (hve : v ≠ e) (hvl : v ≠ l) :
    ∃ r', d'[v]? = some r' ∧
      r'.constant = r.constant + coeff r.varMapSum e * (row.constant / (-c)) :=
  pivot_constant hrow hc h hv hve hvl

/-! ## Revision 2 item 10: taken from point 11 of the plan review -/

example (d : Dict) (e v : Var) (t : SimplexNum) (row : DictValue) (h : d[v]? = some row) :
    d.extend (fun w => if w = e then t else 0) v = row.constant + coeff row.varMapSum e * t :=
  d.extend_single_of_getElem?_eq_some e t h

example {d₁ d₂ : Dict} (h₁ : d₁.WellFormed) (h₂ : d₂.WellFormed)
    (hkeys : ∀ v, v ∈ d₁ ↔ v ∈ d₂) (hsat : ∀ x, d₁.Sat x ↔ d₂.Sat x) (y : Assignment) :
    d₁.extend y = d₂.extend y :=
  Dict.extend_eq_of_sat_iff h₁ h₂ hkeys hsat y

example {d₁ d₂ : Dict} (h₁ : d₁.WellFormed) (h₂ : d₂.WellFormed)
    (hkeys : ∀ v, v ∈ d₁ ↔ v ∈ d₂) (hsat : ∀ x, d₁.Sat x ↔ d₂.Sat x)
    {v : Var} {r₁ r₂ : DictValue} (hr₁ : d₁[v]? = some r₁) (hr₂ : d₂[v]? = some r₂) :
    r₁.constant = r₂.constant ∧ ∀ j, coeff r₁.varMapSum j = coeff r₂.varMapSum j :=
  Dict.row_eq_of_sat_iff h₁ h₂ hkeys hsat hr₁ hr₂

example (l e : Var) (row : DictValue) (c : SimplexNum) (v : Var) :
    v ∈ (pivot.pivotEnteringRow l e row c).varMapSum ↔ v = l ∨ (v ∈ row.varMapSum ∧ v ≠ e) :=
  mem_pivotEnteringRow l e row c v

example (e : Var) (p r : DictValue) (v : Var) (h : v ∈ (pivot.substitute e p r).varMapSum) :
    v ∈ p.varMapSum ∨ (v ∈ r.varMapSum ∧ v ≠ e) :=
  mem_substitute e p r v h

/-! ## The counterexamples (Revision 2 item 6)

`MainStatement` is the statement of `pivot_sat_iff` (`Pivot.lean:498-501`) with each of the
three side conditions behind a switch. With all three on it is the theorem. With one off it is
"the statement without that hypothesis", and the library's counterexamples refute it. -/

def MainStatement (useHc0 useHl useHe : Bool) : Prop :=
  ∀ {l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum},
    d[l]? = some row → row.varMapSum[e]? = some c →
    (useHc0 = true → c ≠ 0) →
    (useHl = true → coeff row.varMapSum l = 0) →
    (useHe = true → e ∉ d) →
    pivot l e d = .ok d' → ∀ x : Assignment, (d'.Sat x ↔ d.Sat x)

/-- With every hypothesis: the theorem. -/
example : MainStatement true true true :=
  fun hrow hc hc0 hl he h x => pivot_sat_iff hrow hc (hc0 rfl) (hl rfl) (he rfl) h x

/-- Without `hc0`: false, and each direction on its own is false. -/
example : ¬ MainStatement false true true := fun H =>
  PivotCounterexamples.hc0_needed_mp fun _ _ _ _ _ _ hrow hc hl he h x =>
    (H hrow hc (fun hf => nomatch hf) (fun _ => hl) (fun _ => he) h x).mp

example : ¬ MainStatement false true true := fun H =>
  PivotCounterexamples.hc0_needed_mpr fun _ _ _ _ _ _ hrow hc hl he h x =>
    (H hrow hc (fun hf => nomatch hf) (fun _ => hl) (fun _ => he) h x).mpr

/-- Without `hl`: false, and each direction on its own is false. -/
example : ¬ MainStatement true false true := fun H =>
  PivotCounterexamples.hl_needed_mp fun _ _ _ _ _ _ hrow hc hc0 he h x =>
    (H hrow hc (fun _ => hc0) (fun hf => nomatch hf) (fun _ => he) h x).mp

example : ¬ MainStatement true false true := fun H =>
  PivotCounterexamples.hl_needed_mpr fun _ _ _ _ _ _ hrow hc hc0 he h x =>
    (H hrow hc (fun _ => hc0) (fun hf => nomatch hf) (fun _ => he) h x).mpr

/-- Without `he`: false. -/
example : ¬ MainStatement true true false := fun H =>
  PivotCounterexamples.he_needed fun _ _ _ _ _ _ hrow hc hc0 hl h x =>
    (H hrow hc (fun _ => hc0) (fun _ => hl) (fun hf => nomatch hf) h x).mp

/-- The three witnesses are the dictionaries the report describes, and in each the dropped
hypothesis does fail (it has to: `pivot_sat_iff` is a theorem). -/
example : PivotCounterexamples.rowC.varMapSum[1]? = some 0 := PivotCounterexamples.rowC_getElem?

example : coeff PivotCounterexamples.rowL.varMapSum 0 = 1 := by
  rw [PivotCounterexamples.rowL, coeff_insert, ite_eq_right (by decide), coeff_insert,
    ite_eq_left rfl]

example : 1 ∈ PivotCounterexamples.dictE :=
  mem_of_getElem?_eq_some PivotCounterexamples.dictE_getElem?_one

end ReviewStatements
