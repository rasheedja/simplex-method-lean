# Plan review, round 2: `proof/simplex-pivot`

**Verdict: agree.**

Revision 2 takes all eight points of round 1 with the statements unchanged,
and I have no objection to the two choices of the orchestrator (dropping the
whole-run objective-constant bullet; exposing the tie-break). Nothing of round
1 is missing.

## The one new statement: the tie-break

Revision 2 item 3 asks that `ratioTest_eq_some` also give `l ≤ v` on equal
ratios and leaves the form open. It is true, and this is the form I would fix
(`scratch/TieBreak.lean`, proved; no errors, no warnings):

```lean
theorem ratioTest_eq_some {z e l : Var} {d : Dict}
    (h : simplexPivot.ratioTest z d e = some l) :
    l ≠ z ∧ ∃ row, d[l]? = some row ∧ coeff row.varMapSum e < 0 ∧ 0 ≤ row.constant ∧
      ∀ (v : Var) (r : DictValue), v ≠ z → d[v]? = some r → coeff r.varMapSum e < 0 →
        0 ≤ r.constant →
        row.constant / (-coeff row.varMapSum e) ≤ r.constant / (-coeff r.varMapSum e) ∧
        (row.constant / (-coeff row.varMapSum e) = r.constant / (-coeff r.varMapSum e) →
          l ≤ v)
```

The first conjunct under the quantifier is round 1's minimality; the second
is new. It comes from the second half of the same `minimumBy_not_lt` fact, in
three more lines. `step` uses the first conjunct only.

## Two notes for the implementor, neither needs a plan change

Both are places where `scratch/PlanB.lean` and the statements of round 1
differ, and both resolve in favour of the stronger or the agreed form.

1. **`pivot_feasible` and `pivot_feasible_of_constant_eq_zero` take no
   `l ≠ z`.** Round 1, point 5, wrote them with `(hlz : l ≠ z)`, which the
   plan's original definition needed to keep `z` basic. With `objective_mem`
   gone (Revision 2 item 1) the hypothesis is unused, and keeping it would be
   a linter warning. `PlanB.lean:160` and `:177` already state them without
   it. This is a strengthening, which the plan allows.

2. **The two "is a feasible point" lemmas are the forms of round 1, point 6,
   not the ones in the body of `PlanB.lean`.**
   `Dict.Feasible.feasiblePoint_extend_zero` takes `hf` only and concludes
   `d.FeasiblePoint z (d.extend (fun _ => 0))`; that is `PlanB.lean:428`
   (primed there), not `:328`, which also takes `d[z]? = some rowz` and
   carries the value at `z`. The same for `feasiblePoint_extend_single`: `hf`,
   `hray`, `ht`, and the point only (`:357` has the value as a second
   conjunct). The values at `z` are the library's
   `Dict.extend_zero_of_getElem?_eq_some` and
   `Dict.extend_single_of_getElem?_eq_some`, used where items 4 and 5 need
   them. The version without `hz` is the one `Sound.feasible` needs.

## Checked

- Revision 2 items 1, 2, 4, 5, 6, 7 against round 1's points 1, 2, 5, 6, 6, 8:
  the same statements and the same homes.
- The file split of item 5 is consistent with item 6:
  `exists_nonneg_lt_add_mul` (in `Feasible.lean`) uses `div_nonneg_of_pos`
  (in `MapLemmas.lean`), which `Proofs/Dict.lean` imports through
  `LinearExpr.lean`; `add_mul_nonneg_of_le_div` is used by `step` only, in
  `SimplexPivot.lean`.

No tracked file was edited and no git writes were made; `scratch/TieBreak.lean`
is the only file added.
