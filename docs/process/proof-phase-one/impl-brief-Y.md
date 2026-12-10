# Brief: phase-one implementor Y (commits 5 and 6)

Side branch `proof/phase-one-start`, worktree `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one-start`,
branched from `proof/phase-one` at 576da6f (which has Part 0 and
`Proofs/PhaseOneDefs.lean`). Lean 4.36.0, core and `Std` only;
`nix develop -c lake build` from the worktree root. Another implementor (X) is
writing `Proofs/PhaseOneFinish.lean` in a different worktree at the same time;
the orchestrator merges the two.

Read `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one-start/docs/process/proof-phase-one/plan.md`: its "Revision 2" section at the end overrides the text
above it; read that first, then Part A of the plan. Read
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one-start/docs/process/proof-phase-one/plan-review-round1.md` points 4 (the staging table: your commits are 5 and
6, with the scratch line ranges), 5 (shared files) and 6 (plan text: one
statement is truncated in the plan). Read `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one-start/docs/process/proof-phase-one/stage1-report.md` for the exact
statements of what stage 1 put in the library. The proofs are in
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one-start/docs/process/proof-phase-one/scratch/All.lean` (`:1089-1350` for commit 5, `:1354-1947` for commit 6)
and the reviewer's `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one-start/docs/process/proof-phase-one/review-scratch/Review.lean.in` (`simplifyFacts`: the
scratch hypothesis `S : SimplifyFacts` is discharged by the real theorems of
`Proofs/SimplifySystem.lean`, so no theorem of yours keeps that hypothesis).
Where the plan text and `All.lean` differ, `All.lean` is right. Read the
library files you build on before writing.

Produce:
- **Commit 5:** `Linear/Simplex/Proofs/PhaseOneRows.lean` (A1, A2, A3: one
  constraint, one row).
- **Commit 6:** `Linear/Simplex/Proofs/PhaseOneStart.lean` (A4, A5: the lists
  and the start state, ending with `phaseOneStart_ok` and
  `phaseOneStart_spec`), including `max?_getD_bounds`, `pairwise_forall_mem`
  and `le_maxVar` in that file.
- Two import lines in `Linear.lean`.

Stop after commit 5's file builds and write `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one-start/docs/process/proof-phase-one/stageY1-report.md`; the
orchestrator commits and prompts you for commit 6. Final report:
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one-start/docs/process/proof-phase-one/stageY2-report.md`, with the exact final statements of
`phaseOneStart_ok` and `phaseOneStart_spec` (implementor X's last stage
builds on them).

Library quality, as in `Proofs/Pivot.lean` and `Proofs/SimplexPivot.lean`:
sections, a doc comment on every definition and theorem saying what it is
for, `autoImplicit false`, `Std`-style names, `simp only [...]` and named
lemmas rather than bare `simp`, implicit arguments where a hypothesis
determines them.

Rules: the plan's. No `sorry`; no git writes; edit only your two new files
and `Linear.lean`. If you need a lemma in another library file, do not add it
there: put it in your own file, and list it in the report for the
orchestrator to move later. Do not create `PhaseOneFinish.lean` or
`PhaseOne.lean`. No statement weakened silently. Each stage ends with
`nix develop -c lake build` and `lake build Test` passing with no warnings and
a whole-word grep for `sorry`, `axiom`, `native_decide`, `unsafe`,
`partial` in `Linear/`.
