# Planner report: termination of `simplexPivot` under Bland's rule

**Status: incomplete.** The session hit its usage limit partway through. The
sanity check is done, the proof route is worked out on paper in this solver's
sign conventions, and the first three of seven parts are kernel-checked
scratch. The run invariants, the cycle argument, the counting step and
`simplexPivot_terminates` itself are **not** written in Lean. `plan.md` is
**not** written. Nothing below marked "on paper" has been compiled.

No tracked file was edited and no git write was made.

## What exists

| File (under `docs/process/proof-bland/scratch/`) | State |
| --- | --- |
| `Sanity.lean`, `sanity-results.txt` | done, run |
| `Bland.lean` (310 lines) | parts 0 to 2 compile: no errors, no warnings, no `sorry`, standard axioms only (two `#print axioms` at the end) |

Build: `nix develop -c lake build`, then
`nix develop -c lake env lean docs/process/proof-bland/scratch/Bland.lean`
and `... lean --run docs/process/proof-bland/scratch/Sanity.lean 2000`.

## Sanity: the claim is true of this code

`Sanity.lean` traces the loop and checks each run. No cycle and no gap between
the solver's rule and Bland's was found.

| Runs | Count | Most pivots | Bases repeated | Out of fuel / impossible | Trace differs from `simplexPivot` |
| --- | --- | --- | --- | --- | --- |
| Chvátal, Beale, Kuhn: every renumbering of the 7 variables, `z` = 0, 4, 9 | 45,360 | 7 | 0 | 0 | 0 |
| Random degenerate feasible dictionaries, 7 shapes up to 6 rows by 8 columns, random ids, `z` anywhere, explicit zero keys | 14,000 | 16 | 0 | 0 | 0 |

About two thirds of all pivots in these runs were degenerate, so the
tie-break was exercised.

By reading, the three places the brief asks about do not break the argument:

- **Objective row.** `z` never enters (coefficient 0 in its own row, and basic
  so 0 elsewhere, both from `WellFormed`) and never leaves (the ratio test
  skips it). Its position in the variable order does not matter.
- **`constant ≥ 0` filter.** Vacuous on a `Feasible` dictionary.
- **Absent versus zero coefficient.** Both selections read signs of
  coefficients, so the whole argument is in terms of `coeff`.

## Proved (kernel-checked in `Bland.lean`)

- **Part 0, general.** `le_of_minKey?_filter_eq_some` and
  `le_of_coeff_pos_of_minKey?_filter_eq_some` (the selection picks the *least*
  passing key: the entering half of Bland's rule, which the library did not
  have); `not_mul_pos_of_pos_of_neg`, `neg_of_mul_pos_of_nonpos` (`grind` does
  not do signs of products on `Rat`); `exists_mul_pos_of_evalLinear_pos`.
- **Part 1, Bland's identity.** `Dict.direction` (the direction of the ray of
  `e`), `Dict.extend_single_eq_add_mul`, and
  `Dict.coeff_eq_evalLinear_direction`: for `z` basic in `d₁` and `d₂` with
  every solution of `d₁` solving `d₂`,
  `coeff r₁.varMapSum e = evalLinear r₂.varMapSum (d₁.direction e)`. Its sign
  form is `Dict.exists_mul_direction_pos`. It compares two points only (the
  basic solution and the ray at `t = 1`), not an identity in `y`.
- **Part 2, one iteration.** `PivotStep z d e l d'` and its lemmas:
  `simplexPivot_succ`, `entering`, `leaving`, `mem_iff`, `leaving_mem`,
  `entering_not_mem`, `entering_mem`, `leaving_not_mem`, `feasible`,
  `sat_iff`, `constants`, `objective_le`, and `extend_zero_eq` (a step that
  leaves the objective value unchanged leaves the basic solution unchanged).

## Not proved (on paper only)

**Part 3, runs.** `IsRun z n D E L := ∀ k, k < n → PivotStep z (D k) (E k) (L k) (D (k + 1))`
with `D : Nat → Dict`, `E L : Nat → Var`. Needed: `Feasible` and the solutions
at every index; the objective value is monotone; a variable that never leaves
in `[a, b)` stays basic; one that never enters stays non-basic; a run can be
shifted to start at index `i`.

**Part 4, no basis repeats.** For a run with `(D 0).Feasible z` and `0 < n`:
`¬ ∀ v, v ∈ D 0 ↔ v ∈ D n`. The argument, each step with the lemma it uses:

1. Same basis and same solutions give the same basic solution at 0 and `n`
   (`Dict.extend_eq_of_sat_iff`), so by monotonicity the objective value is
   constant, so every basic solution of the run is the same point
   (`PivotStep.extend_zero_eq`).
2. Let `t = E q` be the largest entering variable. It must also leave, at some
   `p` (else it would be basic at `n`, hence at 0, hence at `q`). Let
   `s = E p`; then `s < t`.
3. `Dict.exists_mul_direction_pos` on `D p`, `D q`, `s` gives `r` with
   `0 < c*_r · direction r`. If `r` is not basic in `D p` this forces
   `c*_s > 0`, against `s < t`. So `r` is basic in `D p`, with coefficient
   `a_rs`, and non-basic in `D q`, so it enters somewhere, so `r ≤ t`.
4. `r ≠ t` by `not_mul_pos_of_pos_of_neg`; so `r < t`, `c*_r ≤ 0`, and
   `neg_of_mul_pos_of_nonpos` gives `a_rs < 0`.
5. The row of `r` in `D p` has constant 0 (step 1), as has the row of `t`, so
   the ratios tie and `PivotStep.leaving` gives `t ≤ r`. Contradiction.

**Part 5, counting.** `Dict.VarsBelow N d` (every basic variable and every row
key is below `N`), kept by `pivot` via `mem_updatedRows`,
`mem_pivotEnteringRow`, `mem_substitute`; `basisCode d n` (the basis as a
number below `2 ^ n`), injective on bases below `n`; pigeonhole from
`List.Nodup.length_le_of_subset`, `List.pairwise_map` and
`List.pairwise_lt_range`, all confirmed present in core.

**Part 6.** A run that is out of fuel made `fuel` pivots (induction on fuel,
consing onto `D`, `E`, `L`); with fuel `2 ^ N` that is `2 ^ N + 1` distinct
bases below `2 ^ N`. `simplexPivot_error` turns "not out of fuel" into an
answer.

## Decisions and why

- **The run is three indexed functions, not a relation's closure.** The cycle
  argument quantifies over positions (largest entering variable, where it
  leaves); indices make that direct. No copy of the solver's control flow is
  defined: `PivotStep` is a `Prop` over the solver's own functions.
- **The cycle is stated from index 0** and shifted, so the main proof has no
  wrap-around case split.
- **"Fickle" is replaced by "largest entering variable"**, which needs only
  the two stay-basic and stay-non-basic lemmas.
- **Bases are counted as numbers below `2 ^ N`**, not as lists of subsets.
- **Mathlib is not needed** on the evidence so far. Its gain would be
  `Finset` for part 5 and `nlinarith` for two sign lemmas, perhaps 100 lines.

## Open questions

- Whether `Dict.direction` and Bland's identity belong in `Dict.lean` or in
  the new file. I lean to the new file, since only this branch uses them.
- Library layout I intended but did not fix: one shared-file addition
  (`le_of_minKey?_filter_eq_some` in `LinearExpr.lean`), everything else in
  new files `Proofs/Bland.lean` and `Proofs/Termination.lean`.

## Estimate of what remains

Parts 3 to 6 are roughly 350 to 450 scratch lines. Part 4 is the only one with
real risk, and its two hard ingredients (the identity and the degenerate step)
are already checked; what is left there is index bookkeeping. I expect it to
go through without a new idea, but that is a judgement, not a result. After
that: `plan.md` (not started) and a rewrite of this report.
