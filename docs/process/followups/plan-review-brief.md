# Brief: review the plan for three follow-up changes

You are the plan reviewer. A planner wrote `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/followups/plan.md` (1659 lines) and
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/followups/planner-report.md` for three behaviour changes to a Haskell two-phase
simplex library and their mirrors in its verified Lean 4 port; its brief is
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/followups/planner-brief.md`, and the orchestrator's decisions on its open questions,
including two additions to the plan, are `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/followups/orchestrator-decisions.md`. Read
those four first, then `README.md` in the Lean worktree.

Worktrees: Haskell `/Users/junaid/Documents/personal/git/simplex-worktrees/hs-followups` (on `refactor/var-natural`); Lean
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups` (on `proof/total`, where `solve_sound`, `solve_correct`
and `twoPhaseSimplexTotal_sound` are proved). The planner made each change in
scratch copies of both code bases and kept the edits as scripts and diffs
(`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/followups/scratch/`: `rebuild.sh`, `lean_c1.py`, `lean_c2.py`, `lean_c3.py`,
`c2.diff`, `c3.diff`, inventories; Haskell scratch in
`/Users/junaid/Documents/personal/git/simplex-method/.local-reviews/followups/`).

Review:
1. **The Haskell edits, as changes to a published library.** For each of the
   three: is the edit right, minimal, and in the code's style; does the suite
   really pass; are the new tests meaningful (do they fail without the
   change); are the README and changelog texts accurate? For change 3, attack
   the check: an input the solver answered correctly before and now rejects
   that a reasonable caller would write; an input that still gets a wrong
   answer. For the orchestrator's addition to change 1 (the "RHS is positive"
   branch), write the exact edit and confirm by evaluation that an `error` in
   the old position is skipped in `NoLoggingT Identity` and that the new shape
   is not. Is the same lazy-monad shape anywhere else in `src/`
   (every `error` call that is a statement and not the result)? List all.
2. **The Lean mirrors.** Rerun `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/followups/scratch/rebuild.sh` and confirm each stage
   builds, the kernel-level inventory shows the six main theorems unchanged at
   every stage, and the spec files are untouched. Is each Lean edit a faithful
   mirror of its Haskell edit (same check, same order, same message text)?
   For change 3, read the changed statements: are the theorems that lose
   `hkeys` really stronger, and is anything weaker than before?
3. **Test regeneration.** Expected values come from rerunning the recording
   scripts on the changed Haskell, never from editing. Check the planner's
   regenerated outputs against a rerun of your own for change 2 and change 3.
4. **Staging.** Three Haskell branches and three Lean branches, stacked. Can
   one implementor per repository carry each out from the plan and the
   scratch scripts? What is missing from the plan for that?
5. **The orchestrator's decisions**: say where you disagree.

Read-only apart from `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/followups/review-scratch/` and
`/Users/junaid/Documents/personal/git/simplex-method/.local-reviews/followups/review/`; no git writes; never edit a worktree's
tracked files (work in copies). Write `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/followups/plan-review-round1.md`: verdict
(`agree` / `changes needed`), numbered points with evidence and the exact
change to the plan. Do not invent points. Then stop.
