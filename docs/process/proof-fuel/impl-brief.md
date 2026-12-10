# Brief: implement the fuel branch

Branch `proof/fuel`, worktree `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-fuel`. Lean 4.36.0, core and `Std`
only; `nix develop -c lake build` from the worktree root.

Read `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-fuel/docs/process/proof-fuel/plan.md` (its "Revision 2" section overrides the text above it),
then `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-fuel/docs/process/proof-fuel/plan-review-round1.md` (exact statements), then
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-fuel/docs/process/proof-fuel/scratch/PlanReview.lean` (every statement already proved against the real
definitions) and the two older scratch files the plan names.

Produce `Linear/Simplex/Proofs/ExceptLemmas.lean` and
`Linear/Simplex/Proofs/Fuel.lean`, add `mapAccumLM_eq_ok_of_forall` to
`Linear/Simplex/Proofs/MapLemmas.lean` beside the other `mapAccumLM` lemmas,
and add the two import lines to `Linear.lean`. Library quality, as in
`Proofs/LinearExpr.lean`: sections, a doc comment on every theorem saying
what it is for, `autoImplicit false`, `Std`-style names, robust proofs.

Rules: the plan's. No `sorry`; no git writes; nothing edited outside those
four files; no statement weakened silently (fix and record with the
counterexample if one is false).

Finish with the plan's verification (clean build directory, both targets,
grep, `axioms.out`), write `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-fuel/docs/process/proof-fuel/report.md`, and stop.
