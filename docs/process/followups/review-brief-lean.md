# Brief: review the three Lean mirror branches

You reviewed the plan, wrote the amendment and reviewed the Haskell commits;
now review the Lean mirrors. In `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups`, three stacked commits on
`proof/total` (`b487869`):

- `4caa73c` mirror/phase-one-unbounded-is-impossible (mirrors Haskell `67ac229`)
- `6d0c04a` mirror/optimal-map-without-objective-row (mirrors `e335e38`)
- `dae37f9` mirror/reject-clashing-objective (mirrors `dc67b06`, amended rule)

Context: `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/followups/plan.md` with Revisions 2 and 3, `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/followups/amendment.md`, the stage
reports `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/followups/lean-stage1-report.md`, `lean-stage2-report.md`,
`lean-stage3-report.md` (not proof). Work on exports of the commits
(`git archive`), never in the worktree; scratch under
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/followups/impl-review-lean/` (do not leave a `build` directory behind).

For each commit:
1. **Faithful mirror.** The Lean code edit against the Haskell commit's diff:
   same check, same order, same message text.
2. **Nothing weakened.** Kernel-level inventory against the parent
   (`docs/process/proof-bland/impl-review-scratch/Inventory.lean`): the six
   main theorems (`solve_sound`, `solve_correct`,
   `twoPhaseSimplexTotal_sound`, `twoPhaseSimplexTotal_agrees`,
   `exists_fuel_twoPhaseSimplex_eq_ok`, `twoPhaseSimplex_error`) have the
   same statements; list every statement that changed and say for each
   whether it is stronger, weaker or different, and whether the plan or the
   amendment announced it. Standard axioms only; no `sorry`, `native_decide`,
   local `axiom`/`opaque`.
3. **Protected files.** `Spec.lean`, `SpecSanity.lean`,
   `SpecTermination.lean`, `SpecTerminationSanity.lean`, `Types.lean`
   unchanged across all three.
4. **Tests.** Every changed or added guard's expected value is what the
   recording scripts print on the mirrored Haskell commit (rerun the scripts
   on an export of each Haskell commit from `/Users/junaid/Documents/personal/git/simplex-worktrees/hs-followups`); no expected
   value was edited by hand; the generator's mutation check.
5. **Docs.** The module docs the plan and amendment list are rewritten and
   true; the README is true at each commit, including the count of guards and
   recorded runs and the reference to the mirrored Haskell commit.
6. **Clean build** of each commit from an export, both targets, no warnings.

Read-only otherwise; no git writes. Write `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/followups/review-lean-round1.md`: first
line `Reviewed commits:` with the three hashes, a verdict per commit and
overall, numbered findings with severity, evidence and exact proposed change.
Do not invent findings. Then the single line `done` in
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/followups/review-lean-round1.done`, and stop.
