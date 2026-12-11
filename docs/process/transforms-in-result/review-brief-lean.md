# Brief: review the Lean implementation of change 4

In `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups`, branch `mirror/transforms-in-result`, on
`24cdc5d`: `b047bcc` (records only), `2db4457` (the mirror of Haskell
`59b3d1a`), `06263d9` (the theorems about a further objective). Reports:
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/transforms-in-result/lean-stage1-report.md`, `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/transforms-in-result/lean-stage2-report.md` (not proof). Work
on exports (`git archive`), never in a worktree; scratch under
`/Users/junaid/Documents/personal/git/simplex-worktrees/_orchestration/change4/review-scratch/impl-lean/`; leave no build directory in the worktree.

For each of the two code commits:
1. The tree is the agreed plan's (`/Users/junaid/Documents/personal/git/simplex-worktrees/_orchestration/change4/plan.md`) and nothing else.
2. Faithful mirror of Haskell `59b3d1a` (commit 1).
3. Kernel-level inventory against the parent: the six main theorems keep
   their statements; list every changed statement and say whether the plan
   announced it; commit 2 changes no existing statement. Standard axioms
   only; no `sorry`, `native_decide`, local `axiom`.
4. `Spec.lean` and `SpecTermination.lean` byte for byte unchanged; the two
   sanity files changed only in the twelve constructions; `Types.lean` as
   planned.
5. Tests: every regenerated expected value is what the recording scripts
   print on Haskell `59b3d1a`; the generator's mutation check.
6. The new theorems: statements as the README and module doc describe them,
   nothing vacuous (hypotheses satisfiable: exhibit a concrete instance if
   cheap), what is not proved is said.
7. README and module docs true at each commit; `axioms-further.out` is what
   `AxiomsFurther.lean` prints.
8. Clean build of each commit from an export, both targets, no warnings.
9. Commit messages accurate, no co-author trailer, no mention of any tool.

Read-only otherwise; no git writes. Write `/Users/junaid/Documents/personal/git/simplex-worktrees/_orchestration/change4/review-lean-round1.md`: first
line `Reviewed commits: 2db4457 06263d9`, verdict per commit and overall,
numbered findings with severity, evidence and exact proposed change. Do not
invent findings. Then the single line `done` in
`/Users/junaid/Documents/personal/git/simplex-worktrees/_orchestration/change4/review-lean-round1.done`, and stop.
