# Brief: implement the simplifySystem branch

Branch `proof/simplify-system`, worktree `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplify`. Lean 4.36.0,
core and `Std` only; `nix develop -c lake build` from the worktree root.

Read `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplify/docs/process/proof-simplify-system/plan.md` (its "Revision 2" section overrides the text above it),
then `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplify/docs/process/proof-simplify-system/plan-review-round1.md` (exact statements, the route, and why), then
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplify/docs/process/proof-simplify-system/scratch/Prove.lean` (items 1 to 6 already proved, in loose style). Read
`Linear/Simplex/Util.lean` and the library (`Proofs/MapLemmas.lean`,
`LinearExpr.lean`) before writing.

Produce `Linear/Simplex/Proofs/SimplifySystem.lean`, add `mem_mapAccumL_snd`
to the `mapAccumL` section of `Proofs/MapLemmas.lean` (do not edit that
file's header contents list), and add the import line to `Linear.lean`.
Library quality, as in `Proofs/Pivot.lean`: sections, a doc comment on every
definition and theorem saying what it is for, `autoImplicit false`,
`Std`-style names, `simp only [...]` and named lemmas rather than bare
`simp`, implicit arguments where a hypothesis determines them. The file sits
in `namespace Linear.Simplex`.

Rules: the plan's. No `sorry`; no git writes; nothing edited outside those
three files; no statement weakened silently.

Finish with the plan's verification (clean build directory, both targets,
grep, `axioms.out`), write `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplify/docs/process/proof-simplify-system/report.md`, and stop.
