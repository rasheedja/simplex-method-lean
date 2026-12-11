# Brief: implement the Lean mirror of change 4 (two commits' worth)

Worktree `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups`, branch `mirror/transforms-in-result`, head
`b047bcc` (the plan records; code is that of `24cdc5d`). It is a verified
Lean 4 mirror of a Haskell two-phase simplex library (read `README.md`).
The Haskell change being mirrored is commit `59b3d1a` in
`/Users/junaid/Documents/personal/git/simplex-worktrees/hs-followups` (branch `feat/transforms-in-result`): `SimplexResult`
gains `transforms` and `originalVars`.

The plan is agreed after two review rounds: `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/transforms-in-result/plan.md` (same text as
`/Users/junaid/Documents/personal/git/simplex-worktrees/_orchestration/change4/plan.md`). Read "Branches and order", "Rules", "Lean:
mirror/transforms-in-result", "Lean, commit 1", "Lean, commit 2" and
"Verification". The planner made the change in scratch: `/Users/junaid/Documents/personal/git/simplex-worktrees/_orchestration/change4/scratch/`
(`NOTES.md`, `rebuild.sh`, `scripts/lean_c4.py` with stages `core`,
`docs1 <hash>`, `recipe`, `docs2`; `new/FurtherObjective.lean`,
`new/AxiomsFurther.lean`).

Two stages. STOP after each and wait.

**Stage 1 (commit 1, the mirror).** Apply `core` and `docs1 59b3d1a`;
regenerate the recorded Haskell outputs and the tests from an export
(`git archive`) of Haskell `59b3d1a`, as the plan says (never hand-edit an
expected value). Compare with the planner's first-commit tree. Read the diff
as an implementor: every doc sentence true at this commit. Verify as the
plan's Verification lists for commit 1: delete `.lake/build`, then
`nix develop -c lake build` and `nix develop -c lake build Test` with no
warning; the six main theorems' statements unchanged and on the three
standard axioms; `Spec.lean` and `SpecTermination.lean` byte for byte
unchanged; the two sanity files changed only in the twelve constructions the
plan lists; no `sorry`, `native_decide`, local `axiom`; the generator's
mutation check; `grep '<H4>' README.md` finds nothing. Report
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/transforms-in-result/lean-stage1-report.md` with the proposed commit message under
"## Proposed commit message" in a fenced block. Stop.

**Stage 2 (commit 2, the theorems), only when told.** Apply `recipe` and
`docs2`; put `AxiomsFurther.lean` and its output under `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/transforms-in-result/` as the plan
says; the same verification, plus the four new theorems on the three
standard axioms. Report `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/transforms-in-result/lean-stage2-report.md`, same form. Stop.

Rules: no git writes at all (no add, commit, stash). Scratch under
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/transforms-in-result/scratch/` only; leave no `build` directory and no `.lake` under
`docs/`. Do not edit `Spec.lean`, `SpecTermination.lean` at all, nor the
sanity files or `Types.lean` beyond the plan. No statement of a main theorem
may change. If the plan and the code disagree, stop and report; do not
improvise. Commit messages carry no co-author trailer and mention no tool.
