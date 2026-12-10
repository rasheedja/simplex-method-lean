Reviewed commit: ad76b10

# Review, round 2: `proof/pivot`

**Verdict: approve.** No findings.

All four findings of round 1 are applied as proposed, and
`git diff 478a784..ad76b10 -- Linear/` contains nothing else. The report's
"Fix round 1" section is accurate on everything I checked.

## What the diff does

It touches four files under `Linear/`: `Dict.lean`, `Pivot.lean`,
`MapLemmas.lean`, `LinearExpr.lean`. `Linear.lean`, the solver, the spec files
and `Test/` are unchanged.

| Finding | In the diff | Checked |
|---|---|---|
| 1 sign lemmas | `DictValue.value_le_constant` and `DictValue.constant_le_value` added after `DictValue.value_single`, with the proposed statements | restated and closed by the library lemmas; the optimality bound now goes through with `DictValue.value` left folded |
| 2 lookups | `mem_of_getElem?_eq_some` and `not_mem_of_getElem?_eq_none` removed from `Dict.lean` and added to a new first section of `MapLemmas.lean`, for any `α β cmp` with `[TransCmp cmp]`; used at `LinearExpr.lean:865` | restated generically; they apply to a dictionary, an expression and a map keyed by `ConstraintKey` |
| 3 implicit arguments | `l e row c` in `value_pivotEnteringRow_of_coeff_eq_zero` and `value_pivotEnteringRow_iff`; `e p x` in `value_substitute_of_eq`; `e p r v` in `mem_substitute`; six call sites shortened | the four statements of round 1, fully explicit, are closed by the new forms: the hypotheses and conclusions are the same |
| 4 `@[simp]` note | the "Conventions" paragraph of `Pivot.lean` is three bullets, the first with the proposed text | read |

**No existing statement changed in meaning.** The only edits to existing
declarations are the binder brackets of finding 3, the six call sites that
follow from them, and one proof term in `minKey?_filter_eq_some_coeff`. The
five definitions are untouched (equal by `rfl` to the agreed terms again).
Outside declarations, the diff drops the `universe u` line that only the moved
lemmas used and updates the two module docs' contents lists.

## Other checks

- `lake build` and `lake build Test`: both succeed, no warnings. Each of the
  four changed files run directly gives no output.
- Whole-word `grep` for `sorry`, `axiom`, `native_decide`, `unsafe`,
  `partial`, `admit`, `implemented_by`, `extern`, `opaque`, `csimp` in
  `Linear/` and `Linear.lean`: no hits.
- My own walk over every constant of the four modules under `Proofs/`: 354
  theorems and 29 definitions, none an `axiom`, `opaque` or unsafe, all on
  `propext`, `Classical.choice`, `Quot.sound` only. The counts agree with the
  report (109 + 245 theorems).
- `impl-check/Axioms.lean` re-run: output identical to `axioms.out`.
- Round 1's scratch files at this commit: `NextStep.lean` and `Axioms.lean`
  run clean. `Statements.lean` closes 50 of its 53 examples; the three errors
  (lines 114, 119, 254) are calls with the arguments that finding 3 made
  implicit, as the report says. Those three are restated in `Round2.lean`.
- The case the report says it did not test, `value_substitute_of_eq` at a
  literal assignment with no expected type: it works with `e` and `x` given by
  name (`Round2.lean`, last example of the namespace).

## Evidence

`docs/process/proof-pivot/review-scratch/Round2.lean`, run with
`nix develop -c lake env lean <file>` from the worktree root: no errors, no
warnings, and the two lines of the walk.

Nothing tracked was edited and no git writes were made.
