# Brief: phase-one implementor X (commits 1, 2, then 3, 4, then 7)

Branch `proof/phase-one`, worktree `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one`. Lean 4.36.0, core and
`Std` only; `nix develop -c lake build` from the worktree root.

Read `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one/docs/process/proof-phase-one/plan.md`: its "Revision 2" section at the end overrides the text
above it; read that section first, then the plan sections for your commits.
Read `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one/docs/process/proof-phase-one/plan-review-round1.md` points 3c, 4, 5, 6, 7 (exact statements,
the staging table with scratch line ranges, shared-file rules). The proofs are
in `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one/docs/process/proof-phase-one/scratch/All.lean` (the planner's, scratch style) and
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one/docs/process/proof-phase-one/review-scratch/Review.lean.in` (the reviewer's additions: `simplifyFacts`,
the stronger `phaseOneFinish_error`, `exists_dict_findFeasibleSolutionReserving_ok`).
Where the plan text and `All.lean` differ, `All.lean` is right. Read the
library files you build on before writing.

You work in stages and **stop after each**, writing a short stage report; the
orchestrator checks, commits and prompts you for the next.

- **Stage 1 = commits 1 and 2:** Part 0 (additions to `Proofs/Dict.lean`,
  `Feasible.lean`, `ExceptLemmas.lean`, and `mem_ofList_iff` in
  `MapLemmas.lean` exactly where Revision 2 item 5 says) and
  `Proofs/PhaseOneDefs.lean`; the import line in `Linear.lean`. Report:
  `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one/docs/process/proof-phase-one/stage1-report.md`, with the exact final statements of everything in
  `PhaseOneDefs.lean` and Part 0 (a second implementor builds on them from
  this commit).
- **Stage 2 = commits 3 and 4:** `Proofs/PhaseOneFinish.lean` (Part B), with
  the error theorem of Revision 2 item 3. Report: `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one/docs/process/proof-phase-one/stage2-report.md`.
- **Stage 3 = commit 7:** `Proofs/PhaseOne.lean` (Part C and the checks),
  after the orchestrator has merged the other implementor's
  `PhaseOneRows.lean` and `PhaseOneStart.lean`. Final report:
  `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one/docs/process/proof-phase-one/report.md`.

Library quality throughout, as in `Proofs/Pivot.lean` and
`Proofs/SimplexPivot.lean`: sections, a doc comment on every definition and
theorem saying what it is for, `autoImplicit false`, `Std`-style names,
`simp only [...]` and named lemmas rather than bare `simp`, implicit arguments
where a hypothesis determines them, "Contents" bullets kept up to date.
Definitions exactly as the plan with Revision 2 item 2.

Rules: the plan's. No `sorry`; no git writes; do not edit `LinearExpr.lean`,
the solver, the spec files or `Test/`; do not create `PhaseOneRows.lean` or
`PhaseOneStart.lean` (the other implementor owns them); no statement weakened
silently. Each stage ends with `nix develop -c lake build` and
`lake build Test` passing with no warnings, and a whole-word grep for
`sorry`, `axiom`, `native_decide`, `unsafe`, `partial` in `Linear/`.

Start with stage 1 now.
