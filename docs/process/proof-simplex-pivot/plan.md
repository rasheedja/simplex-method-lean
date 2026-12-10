# Plan: `simplexPivot` gives true answers about its dictionary

Branch `proof/simplex-pivot`, stacked on `proof/pivot` (and `proof/fuel`, once
the two are linearised). Third proof branch: step (i) of the road to `Sound`.

## Intention

`simplexPivot fuel z d` returns `some d'` ("optimal"), `none` ("unbounded") or
an error. Prove that, started on a feasible dictionary, the first two answers
are true statements about the solutions of `d`, and that the only error is
running out of fuel. Everything is at the level of dictionaries; nothing here
mentions constraints, phases or transforms. Phase one and phase two will each
apply these theorems once.

No algorithm, spec or test file is edited.

## Definitions (`Linear/Simplex/Proofs/Feasible.lean`)

```lean
/-- A dictionary the simplex loop may be started on: well formed, the
objective variable `z` is basic, and every other row has a non-negative
constant. -/
structure Dict.Feasible (z : Var) (dict : Dict) : Prop where
  wellFormed : dict.WellFormed
  objective_mem : z ∈ dict
  constant_nonneg : ∀ (var : Var) (row : DictValue), dict[var]? = some row → var ≠ z →
    0 ≤ row.constant

/-- `x` solves the dictionary and every variable other than the objective
variable is non-negative. -/
def Dict.FeasiblePoint (z : Var) (dict : Dict) (x : Assignment) : Prop :=
  Dict.Sat dict x ∧ ∀ var, var ≠ z → 0 ≤ x var
```

The objective variable is not sign-constrained: its value is the objective
value. These two definitions appear in the statements below and in the
phase-one and phase-two branches, so they are fixed by this plan (use exactly
these, or stop and say why not).

## Theorems (`Linear/Simplex/Proofs/SimplexPivot.lean`)

Notation: `d.Feasible z`; `rowz` is the row of `z`.

1. **The ratio test.**
   - `ratioTest z d e = some l` gives: `l ≠ z`, a row `d[l]? = some row` with
     `coeff row.varMapSum e < 0` (so the pivot coefficient is nonzero) and
     `0 ≤ row.constant`; and minimality: for every `v ≠ z` with
     `d[v]? = some r`, `coeff r.varMapSum e < 0`, `0 ≤ r.constant`:
     `row.constant / (-coeff row.varMapSum e) ≤ r.constant / (-coeff r.varMapSum e)`.
   - `ratioTest z d e = none` gives: for every `v ≠ z` with `d[v]? = some r`
     and `0 ≤ r.constant`: `0 ≤ coeff r.varMapSum e`.
   Stated with `coeff`, not lookups (an absent key is coefficient 0). Uses
   `minimumBy_not_lt` from the library with the solver's order; prove once
   that the order is irreflexive and transitive.
2. **One step.** For `d.Feasible z`, `d[z]? = some rowz`,
   `(rowz.varMapSum.filter (fun _ c => c > 0)).minKey? = some e`,
   `ratioTest z d e = some l`:
   - the pivot does not throw: `∃ d', pivot l e d = .ok d'`;
   - `d'.Feasible z` (in particular `z` is still basic);
   - `∀ x, Dict.Sat d' x ↔ Dict.Sat d x`;
   - the objective constant does not decrease:
     `rowz.constant ≤ rowz'.constant` where `d'[z]? = some rowz'`
     (it is `rowz.constant + coeff rowz.varMapSum e * step` with both factors
     non-negative).
3. **The loop** (induction on fuel), for `d.Feasible z`:
   - `simplexPivot fuel z d = .ok (some d')` gives `d'.Feasible z`,
     `∀ x, Dict.Sat d' x ↔ Dict.Sat d x`, and for `d'[z]? = some rowz'`:
     `∀ v, coeff rowz'.varMapSum v ≤ 0`.
   - `simplexPivot fuel z d = .ok none` gives `d'`, `rowz'`, `e` with
     `d'.Feasible z`, `∀ x, Dict.Sat d' x ↔ Dict.Sat d x`, `d'[z]? = some rowz'`,
     `0 < coeff rowz'.varMapSum e`, and for every `v ≠ z` with
     `d'[v]? = some r`: `0 ≤ coeff r.varMapSum e`.
   - `simplexPivot fuel z d = .error err` gives `err = .outOfFuel`.
   - the objective constant of the result is at least that of the start.
4. **What the certificates mean** (no `simplexPivot` in these; pure
   dictionary facts, using `Dict.extend` and the sign lemmas of the library):
   - Optimal: if `d.Feasible z`, `d[z]? = some rowz` and
     `∀ v, coeff rowz.varMapSum v ≤ 0`, then the basic solution
     `d.extend (fun _ => 0)` is a `FeasiblePoint`, its value at `z` is
     `rowz.constant`, and every `FeasiblePoint z d y` has `y z ≤ rowz.constant`.
   - Unbounded: if `d.Feasible z`, `d[z]? = some rowz`,
     `0 < coeff rowz.varMapSum e` and every other row has
     `0 ≤ coeff r.varMapSum e`, then for every `t ≥ 0` the point
     `d.extend (fun w => if w = e then t else 0)` is a `FeasiblePoint` with
     value `rowz.constant + coeff rowz.varMapSum e * t` at `z`; hence
     `∀ bound, ∃ y, Dict.FeasiblePoint z d y ∧ bound < y z`.
5. **The packaged results**, which are what the phase branches will cite. For
   `d.Feasible z`:
   ```lean
   theorem simplexPivot_optimal (hf : d.Feasible z) (h : simplexPivot fuel z d = .ok (some d')) :
       ∃ rowz', d'[z]? = some rowz' ∧ d'.Feasible z ∧ (∀ x, Dict.Sat d' x ↔ Dict.Sat d x) ∧
         Dict.FeasiblePoint z d (Dict.extend d' (fun _ => 0)) ∧
         Dict.extend d' (fun _ => 0) z = rowz'.constant ∧
         ∀ y, Dict.FeasiblePoint z d y → y z ≤ rowz'.constant

   theorem simplexPivot_unbounded (hf : d.Feasible z) (h : simplexPivot fuel z d = .ok none) :
       ∀ bound, ∃ y, Dict.FeasiblePoint z d y ∧ bound < y z

   theorem simplexPivot_error (hf : d.Feasible z) (h : simplexPivot fuel z d = .error err) :
       err = .outOfFuel
   ```

Statements may be adjusted in form but not weakened; each adjustment and its
reason goes in the report.

## Rules

As for `proof/pivot`: core and `Std` only (no Mathlib without the
orchestrator's decision), no `sorry`/`axiom`/`native_decide`/`unsafe`/`partial`,
standard axioms only, no warnings, `autoImplicit false`, a doc comment on
every definition and theorem, `simp only` and named lemmas. Use
`simplexPivot_succ` and its four conditional equations from `Proofs/Fuel.lean`
to unfold the loop, `ExceptLemmas` for the bind, `Proofs/Pivot.lean` for the
pivot, `LinearExpr.lean` for values and signs. A missing general lemma goes
into the library file where it belongs and is listed in the report.

## Out of scope

Termination and anything specific to Bland's rule beyond what the solver
computes (which variable enters among the improving ones is irrelevant to
soundness); phases; transforms; `Spec.Sound`.

## Verification and report

Clean-directory `lake build` and `lake build Test`; banned-word grep;
`#print axioms` for every new theorem in `axioms.out`. Report: every
definition and theorem with its final statement, deviations, library
additions, what was hard. No git writes.

---

# Revision 2: changes agreed in plan review round 1

Every point of `plan-review-round1.md` is accepted as proposed; its exact
statements are the deliverables. **Where this section and the text above
differ, this section wins.** The branch is stacked on `proof/pivot`, which now
includes `proof/fuel`.

1. **`Dict.Feasible` (point 1)** has no `objective_mem` field: the dictionary
   phase one returns without artificial variables has no objective row.
   ```lean
   structure Dict.Feasible (z : Var) (dict : Dict) : Prop where
     wellFormed : dict.WellFormed
     constant_nonneg : ∀ (var : Var) (row : DictValue), dict[var]? = some row → var ≠ z →
       0 ≤ row.constant
   ```
   `simplexPivot_error` takes `(hz : z ∈ d)` as an extra hypothesis. Item 2
   drops "(in particular `z` is still basic)"; it already takes and concludes
   the row of `z`.
2. **`Dict.FeasiblePoint` (point 2)** is unchanged. Its doc comment adds: a
   point handed to these theorems must be non-negative at every variable other
   than `z`, including variables the dictionary does not mention; set those
   to 0.
3. **Item 1 (point 4)** is proved from `mem_ratios`, stated as in the review,
   which is the only place `ratios` is unfolded. Keep the tie-break conjunct
   of `minimumBy_not_lt` available (state `ratioTest_eq_some` so that it also
   gives `l ≤ v` when the ratios are equal): termination will want it.
4. **Item 2 (point 5)** gains `pivot_feasible` and
   `pivot_feasible_of_constant_eq_zero`, before "One step"; the step's
   feasibility bullet is the first with its hypotheses from the ratio test.
5. **Item 4 (point 6)** is replaced by the five statements of the review
   (`Dict.feasiblePoint_congr`, `Dict.Feasible.feasiblePoint_extend_zero`,
   `Dict.FeasiblePoint.le_constant`, `Dict.Feasible.feasiblePoint_extend_single`,
   `Dict.Feasible.exists_feasiblePoint_gt`) and lives in `Feasible.lean`, which
   imports `Proofs/Dict.lean` only. `SimplexPivot.lean` has items 1, 2, 3, 5.
6. **Library additions (point 6):** `le_div_iff_mul_le` and `div_nonneg_of_pos`
   in `MapLemmas.lean`, in a section "Order and division on `Rat`" before
   `signum`; `getElem?_eq_some_coeff_of_coeff_ne_zero` in `LinearExpr.lean`
   after `getElem?_eq_some_coeff`; `add_mul_nonneg_of_le_div` and
   `exists_nonneg_lt_add_mul` stay in the new files.
7. **Item 3 (point 8)** drops its fourth bullet (the whole-run objective
   constant). Item 2 keeps its fourth bullet (one step).

The reviewer's `scratch/PlanB.lean` is the whole development with the
definition of item 1 above, in scratch style; start from it.
