# Brief: amend change 3 so that a zero-coefficient clash is accepted

The owner has seen your measurement (26,934 of 26,934 objectives rejected only
for a zero-coefficient key were answered correctly before) and prefers that the
algorithm handle such objectives rather than reject them, provided the cost on
the proving side stays small. You know change 3 best; work out the amendment.

**The rule to try.** `optimizeFeasibleSystem` rejects an objective when a key
**with a nonzero coefficient** is a slack, artificial or objective variable id
of the feasible system. A clashing key with coefficient 0 is accepted. The
objective handed to the rest of the function is unchanged (zeros are not
stripped from it: the algorithm already handles them); only the check's
predicate changes.

Find out, by trying it in scratch copies of both code bases (as the planner
did; start from its stage-3 scratch state):

1. **Haskell.** The exact edit to the check, in the code's style, and to the
   doc comment, README and changelog sentences that currently say a key with
   coefficient 0 counts. Rerun the suite and your enumeration: every case
   accepted under the new rule must agree with `twoPhaseSimplex`; give the
   counts. Which of the planned tests change, and what test pins the new
   behaviour (the dense objective `Max 1·x1 + 0·x2` over `x1 <= 5` now answers
   `x1 = 5`; a nonzero clash still throws)?
2. **Lean.** The mirror of that edit, and what happens to the proofs. In the
   planner's stage 3 the phase-two theorems `optimizeFeasibleSystem_optimal`
   and `_unbounded` hold with no hypothesis because the check gives "no key
   of the objective is a slack, artificial or objective id". Under the new
   rule the check gives that only for keys with a nonzero coefficient. Do the
   two theorems still hold with no hypothesis? Prove it in scratch, or show
   exactly where it fails. The library is coefficient-based throughout
   (`coeff`, `evalLinear_congr`, `Dict.WellFormed`), which should help; say
   which lemma statements change from keys to coefficients, with old and new
   statements. The six main theorems' statements must not change, and
   `optimizeFeasibleSystem_error` / `exists_dict_optimizeFeasibleSystem_ok`
   must still serve `Proofs/Termination.lean` unedited.
3. **Cost and verdict.** Lines changed against the planner's stage 3 in each
   code base, and your recommendation: take the amended rule, or keep the
   original one (reject any clashing key) because the proof cost is too high.
   If you recommend the amendment, leave the edits as scripts and diffs that
   apply on top of the planner's stage-3 scratch (Haskell and Lean), so the
   implementors can use them.

Scratch under `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/followups/amendment-scratch/` (Lean) and `/Users/junaid/Documents/personal/git/simplex-method/.local-reviews/followups/amendment/` (Haskell).
Read-only otherwise; no git writes; never edit a worktree's tracked files (two
implementors are working in `/Users/junaid/Documents/personal/git/simplex-worktrees/hs-followups` and `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups` now:
work in copies and do not run builds inside those worktrees' own `.lake` or
`dist-newstyle`). Write `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/followups/amendment.md` (the amendment to the plan: exact
edits, statements, tests, texts) and then the single line `done` in
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/followups/amendment.done`. Then stop.
