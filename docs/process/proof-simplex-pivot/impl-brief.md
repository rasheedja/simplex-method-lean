# Brief: implement the simplexPivot branch

Branch `proof/simplex-pivot`, worktree `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplex-pivot`. Lean 4.36.0,
core and `Std` only; `nix develop -c lake build` from the worktree root.

Read `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplex-pivot/docs/process/proof-simplex-pivot/plan.md` (its "Revision 2" section overrides the text above it),
then `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplex-pivot/docs/process/proof-simplex-pivot/plan-review-round1.md` (exact statements and reasons), then
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplex-pivot/docs/process/proof-simplex-pivot/scratch/PlanB.lean` (the whole development already proved, in scratch
style, with the agreed definition of `Feasible`). Read the library before
writing: `Proofs/MapLemmas.lean`, `LinearExpr.lean`, `ExceptLemmas.lean`,
`Fuel.lean` (`simplexPivot_succ` and its four conditional equations),
`Dict.lean`, `Pivot.lean`.

Produce `Linear/Simplex/Proofs/Feasible.lean` and
`Linear/Simplex/Proofs/SimplexPivot.lean`, the library additions of Revision 2
item 6 in the files it names, and the two import lines in `Linear.lean`.
Library quality, as in `Proofs/Pivot.lean`: sections, a doc comment on every
definition and theorem saying what it is for, `autoImplicit false`,
`Std`-style names, `simp only [...]` and named lemmas rather than bare
`simp`, implicit arguments where a hypothesis determines them. The two
definitions are exactly those of the plan with Revision 2 items 1 and 2.

Rules: the plan's. No `sorry`; no git writes; nothing edited outside those
files; no statement weakened silently (fix and record with the counterexample
if one is false).

Finish with the plan's verification (clean build directory, both targets,
grep, `axioms.out`), write `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplex-pivot/docs/process/proof-simplex-pivot/report.md`, and stop.
