# Brief: implement the pivot branch

Branch `proof/pivot`, worktree `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-pivot` (rebased onto the current
`proof/linear-expr`). Lean 4.36.0, core and `Std` only;
`nix develop -c lake build` from the worktree root.

Read `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-pivot/docs/process/proof-pivot/plan.md` (its "Revision 2" section overrides the text above it),
then `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-pivot/docs/process/proof-pivot/plan-review-round1.md` (exact statements and the reasons), then
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-pivot/docs/process/proof-pivot/scratch/Pivot.lean` (every statement already proved, in scratch style,
against an older library commit). Read `Linear/Simplex/Proofs/LinearExpr.lean`
and `MapLemmas.lean` before writing anything: they now also contain the sign
lemmas, the `coeff` forms of the `minKey?` lemmas and the `getElem`
companions.

Produce `Linear/Simplex/Proofs/Dict.lean` (definitions, `extend`,
`DictValue.value` lemmas; no dependence on `pivot`) and
`Linear/Simplex/Proofs/Pivot.lean`, and add the two import lines to
`Linear.lean`. Library quality, as in `Proofs/LinearExpr.lean`: sections, a
doc comment on every definition and theorem saying what it is for,
`autoImplicit false`, `Std`-style names, `simp only [...]` and named lemmas
rather than bare `simp`. The four definitions are exactly those of the plan
with Revision 2 item 1.

Rules: the plan's. No `sorry`; no git writes; nothing edited outside those
files, except that a missing lemma about `coeff`/`evalLinear`/a stand-in is
added to the library file where it belongs and listed in the report; no
statement weakened silently.

Finish with the plan's verification (clean build directory, both targets,
grep, `axioms.out`), write `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-pivot/docs/process/proof-pivot/report.md`, and stop.
