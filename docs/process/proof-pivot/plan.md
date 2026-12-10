# Plan: what a dictionary means, and `pivot` preserves it

Branch `proof/pivot`, stacked on `proof/linear-expr`. Second proof branch.

## Intention

Give dictionaries a meaning and prove that `pivot` does not change it. Every
later result (optimality, unboundedness, phase one, Bland's termination
argument) is a statement about the solutions of a dictionary, and reaches a
new dictionary only through `pivot`.

No algorithm changes: `Solver/TwoPhase.lean`, `Util.lean`, the spec files and
`Test/` are not edited.

## Definitions (`Linear/Simplex/Proofs/Dict.lean`)

```lean
/-- The right-hand side of a row at `x`: `constant + varMapSum(x)`. -/
def DictValue.value (row : DictValue) (x : Assignment) : SimplexNum :=
  row.constant + evalLinear row.varMapSum x

/-- `x` satisfies every equation `basicVar = row` of the dictionary. -/
def Dict.Sat (dict : Dict) (x : Assignment) : Prop :=
  ∀ var row, dict[var]? = some row → x var = row.value x

/-- No basic variable has a nonzero coefficient in any row. -/
def Dict.WellFormed (dict : Dict) : Prop :=
  ∀ var row, dict[var]? = some row → ∀ basic, basic ∈ dict → coeff row.varMapSum basic = 0

/-- Extend a choice of values for the non-basic variables to all variables by
reading each basic variable off its row. -/
def Dict.extend (dict : Dict) (y : Assignment) : Assignment :=
  fun var => match dict[var]? with
    | some row => row.value y
    | none => y var
```

Design decisions, all deliberate:

- **Coefficients, not keys.** `WellFormed` says the coefficient is 0, not that
  the key is absent. The solver keeps explicit zeros, and `coeff` from the
  lemma library identifies the two.
- **All assignments.** `Sat` has no sign condition and the main theorem below
  is for every `x`. Feasibility (non-negativity) is a later, separate
  predicate. Bland's termination argument evaluates the equations at points
  that are not feasible, so a sign-restricted theorem would have to be redone.
- **The objective row is an ordinary row.** Nothing here mentions an objective
  variable.

## Theorems

About `pivot` (`Linear/Simplex/Proofs/Pivot.lean`). Throughout,
`row` is the leaving row, `d[l]? = some row`.

1. **Inversion.** `pivot l e d = .ok d'` iff there are `row`, `c` with
   `d[l]? = some row`, `row.varMapSum[e]? = some c` and
   `d' = pivot.updatedRows l e d (pivot.pivotEnteringRow l e row c)`.
   And the two error cases, each with its exact message.
2. **Lookups in the result.** `d'[e]? = some (pivotEnteringRow ...)`; for
   `v ≠ e`: `d'[v]? = (if v = l then none else d[v]?.map (substitute e pivotRow))`.
   Hence `v ∈ d' ↔ v = e ∨ (v ∈ d ∧ v ≠ l)`.
3. **Row values** (these use only the lemma library; no unfolding of
   `evalLinear` or `combineVarLitMapSums`):
   - `(pivotEnteringRow l e row c).value x = (x l - (row.value x - c * x e)) / c`
     when `c ≠ 0` and `coeff row.varMapSum l = 0` (state the exact algebraic
     form that falls out; the point is: under those hypotheses,
     `x l = row.value x ↔ x e = (pivotEnteringRow l e row c).value x`).
   - `(substitute e pivotRow r).value x = r.value x + coeff r.varMapSum e * (pivotRow.value x - x e)`,
     for every `r` (both branches of the `match`).
4. **Main theorem: `pivot` preserves the solutions.**
   ```lean
   theorem pivot_sat_iff {l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum}
       (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c) (hc0 : c ≠ 0)
       (hl : coeff row.varMapSum l = 0) (he : e ∉ d)
       (h : pivot l e d = .ok d') (x : Assignment) : d'.Sat x ↔ d.Sat x
   ```
   Each hypothesis is needed; the report gives a counterexample for dropping
   each of `hc0`, `hl`, `he` (a concrete small dictionary, checked by
   `decide`/`#guard` or a short proof).
5. **`WellFormed` is preserved**, under the same hypotheses plus
   `d.WellFormed`: `d'.WellFormed`. (`hl` then follows from `WellFormed` and
   `l ∈ d`; provide the corollary that takes only `WellFormed`, `hrow`, `hc`,
   `hc0`, `he`.)
6. **`extend`.** For `d.WellFormed`:
   - `row.value (d.extend y) = row.value y` for every row of `d`
     (a row only reads non-basic variables);
   - `d.Sat (d.extend y)`;
   - `d.extend y v = y v` for `v ∉ d`;
   - if `d.Sat x` then `d.extend x = x`;
   - hence: `d.Sat x ↔ x = d.extend x`, and two solutions that agree on the
     non-basic variables are equal.
7. **The basic solution.** With `y = fun _ => 0`: `d.extend (fun _ => 0) v` is
   the row's constant for a basic `v` and 0 otherwise.

Statements may be adjusted in form but not weakened; every adjustment is
listed in the report. If a statement is false as written, fix it and give the
counterexample.

## Rules

As in `docs/process/proof-linear-expr/plan.md` ("Rules" and Revision 2 items 5
and 6): core and `Std` only, no Mathlib on this branch without the
orchestrator's decision; no `sorry`, `axiom`, `native_decide`, `unsafe`,
`partial`; standard axioms only; no warnings; `Rat` arithmetic by `grind` or
named lemmas. Additionally:

- Proofs about expressions go through `Proofs/LinearExpr.lean` and
  `Proofs/MapLemmas.lean`. If a needed lemma about `coeff`, `evalLinear` or a
  stand-in is missing there, add it **to those files** (in the matching
  section, same style) and list it in the report, rather than proving it
  locally.
- Definitions above are part of the trusted reading path for later theorems
  (they appear in theorem statements), so they are fixed by this plan: use
  exactly these, or stop and report why not.

## Out of scope

Feasibility, the ratio test, `simplexPivot`, optimality, unboundedness,
anything about phases or transforms.

## Verification

`nix develop -c lake build` and `lake build Test` from a clean build
directory, no errors or warnings; whole-word grep for the banned words in
`Linear/`; `#print axioms` for every new theorem kept in
`docs/process/proof-pivot/axioms.out`.

## Report

`docs/process/proof-pivot/report.md`: every definition and theorem with its
final statement; deviations; the three counterexamples; lemmas added to the
library; what was hard; build results. No git writes.

---

# Revision 2: changes agreed in plan review round 1

Every point of `plan-review-round1.md` is accepted as proposed; its exact
statements are the deliverables. **Where this section and the text above
differ, this section wins.** The branch has been rebased onto the current
`proof/linear-expr` (which has the fix-round lemmas and the termination spec).

1. **`WellFormed` (point 1)** is written with binder types, since the form
   above does not elaborate:
   ```lean
   def Dict.WellFormed (dict : Dict) : Prop :=
     ∀ (var : Var) (row : DictValue), dict[var]? = some row →
       ∀ basic, basic ∈ dict → coeff row.varMapSum basic = 0
   ```
   Write the same binder types in `Sat`.
2. **Rules (point 2).** `set_option autoImplicit false` in both new files.
3. **Item 2 (point 3)** is stated on `pivot.updatedRows` for any pivot row,
   with no hypothesis on `l`, `e` or `d` (`getElem?_updatedRows`,
   `mem_updatedRows`); the `pivot l e d = .ok d'` forms follow by item 1.
4. **Item 5 (point 4)** is replaced by: `pivot_wellFormed` with no hypothesis
   beyond `d.WellFormed` and `pivot l e d = .ok d'`; "under `WellFormed` the
   entering variable is not basic"; and `pivot_sat_iff_of_wellFormed` from
   `WellFormed`, `hrow`, `hc`, `hc0`, `h` alone, which is the form the callers
   use. Also keep the one-directional `pivot_sat_of_sat`, which needs no `he`.
5. **Item 3 (point 5).** The unconditional value formula for
   `pivotEnteringRow`; with `hc` and `hl`, the short form; with `c ≠ 0` as
   well, the equivalence.
6. **Counterexamples (point 6)** are theorems of the form "the statement
   without this hypothesis is false" (`decide` does not evaluate `Rat`).
7. **Design note (point 7).** "Coefficients, not keys": the solver in fact
   maintains the stronger key-based property at basic variables, but every
   consumer reads coefficients, and the coefficient form is what
   `evalLinear_congr` takes. Include `Dict.WellFormedKeys`, that it implies
   `WellFormed`, and that `pivot` preserves it, as the review proves them.
8. **Notation (point 9).** On the result of a map operation write
   `Dict.Sat (d.insert v row) x`; dot notation finds `Sat` only on a term
   whose type is written `Dict`. Say so in the module doc.
9. **New item 8, "Coefficients and constants" (point 10):**
   `coeff_pivotEnteringRow`, `coeff_substitute`, `pivotEnteringRow_constant`,
   `substitute_constant` in `Pivot.lean`; `DictValue.value_single`,
   `DictValue.value_add_mul` in `Dict.lean`; plus `pivot_constant`.
10. **Also taken from point 11**, because they are already proved and are
    about exactly these definitions: `Dict.extend_single_of_getElem?_eq_some`,
    `Dict.extend_eq_of_sat_iff`, `Dict.row_eq_of_sat_iff`,
    `mem_pivotEnteringRow`, `mem_substitute`. The other rows of point 11 stay
    for later branches.
11. **Item 1 (point 12)** keeps the two error-message lemmas; they are six
    lines each and the fuel branch's `only_error_is_outOfFuel` story may cite
    them.

The reviewer's `scratch/Pivot.lean` proves all of this against the library at
a7cfde0 in scratch style (bare `simp`, `grind` used freely). The implementor
turns it into library-quality proofs on the current library, using the
fix-round lemmas where they shorten things.
