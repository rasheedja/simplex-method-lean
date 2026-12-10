# Plan review, round 2

**Verdict: agree.**

I read `plan-response-round1.md` and "Revision 2" of `plan.md` against my
round 1 review. Every point is taken up as proposed and I have no objection:

| Round 1 point | Revision 2 | Status |
|---|---|---|
| 1. Spine and the four coefficientwise lemmas | item 1 | matches |
| 2. `coeff_map`, `coeff_map'`, `coeff_filter`, `minimumBy_not_lt` | item 2 | matches |
| 3. `signum_eq_signum_iff`, `div_nonneg_of_signum_eq` | item 3 | matches |
| 4. Added deliverables (a) to (i), softened intention | item 4 | matches |
| 5. Later-branch coverage | carried to later plans | fine |
| 6. Names and `SpecSanity` | item 5 | matches |
| 7. Tactics for `Rat` | item 6 | matches |
| 8. Mathlib | no change was asked | fine |
| 9. `SpecTermination.lean` | item 7 | resolved |

Item 4(f) lists four list-sum lemmas and leaves out `perm_sum_eq`. That is
right: it is reused from `SpecSanity` under its qualified name, not a new
deliverable.

Two notes for the implementor. Neither is an objection and neither needs a
plan change.

- **Scratch names are not the final names.** My files use `evalLinear_insert'`
  and `evalLinear_emptyc` only because they `open SpecSanity`. Under
  Revision 2 item 5 these become `evalLinear_insert` and the plain
  empty-map lemma, and the `open` goes away.
- **`bound` is a generic name** for "a number above every key" in a library
  that also has variable bounds (`lowerBound`, `boundedRange`,
  `addUpperBound`). It is my name, chosen for a scratch file. Something like
  `keyBound` would read better; the implementor's call, to be listed in the
  report if changed.

Nothing was run this round; the scratch files are as left in round 1.
