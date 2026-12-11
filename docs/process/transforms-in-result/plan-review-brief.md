# Brief: review the plan for change 4

You are the plan reviewer. A planner wrote `/Users/junaid/Documents/personal/git/simplex-worktrees/_orchestration/change4/plan.md` (1860 lines) and
`/Users/junaid/Documents/personal/git/simplex-worktrees/_orchestration/change4/planner-report.md` for a fourth follow-up change to a Haskell two-phase
simplex library and its verified Lean 4 mirror: `SimplexResult` gains the
transform list and the set of original variables, so a caller can optimise a
further objective over a returned feasible system. Its brief is
`/Users/junaid/Documents/personal/git/simplex-worktrees/_orchestration/change4/planner-brief.md`; the orchestrator's decisions on its questions are
`/Users/junaid/Documents/personal/git/simplex-worktrees/_orchestration/change4/orchestrator-decisions.md`. Read those four first.

Where things are:
- Haskell: `/Users/junaid/Documents/personal/git/simplex-worktrees/hs-followups`, branch `fix/reject-clashing-objective`, head
  `bb587b1` (pull requests #46 to #50 of rasheedja/simplex-method). Change 4
  will be a new branch on top.
- Lean: `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups`, branch `mirror/reject-clashing-objective`, head
  `24cdc5d` (pull requests #1 to #16 of rasheedja/simplex-method-lean; read
  its `README.md`). `solve_sound`, `solve_correct`,
  `twoPhaseSimplexTotal_sound` are proved there.
- The planner's scratch: `/Users/junaid/Documents/personal/git/simplex-worktrees/_orchestration/change4/scratch/` (Lean: `NOTES.md`, `rebuild.sh`,
  `scripts/lean_c4.py`, `new/FurtherObjective.lean`) and
  `/Users/junaid/Documents/personal/git/simplex-method/.local-reviews/followups/change4/` (Haskell: `notes.md`,
  `scripts/hs_c4.py`, `scripts/verify.sh`, `scripts/Recipe.hs`).

Review:
1. **The Haskell change as a change to a published library.** The two fields
   (names, order, types, doc comments), every refactored construction and
   pattern, the tests (do the new ones fail without the change; is any
   existing assertion weakened by the refactoring of the four
   `SimplexResult Nothing []` comparisons), README recipe and changelog:
   true sentence by sentence. Rerun `verify.sh` and the enumeration.
2. **The recipe's claims.** "Exact for an objective over the problem's own
   variables": try to break it (objectives with zero coefficients, variables
   fixed by coincident bounds, variables only in a constant constraint,
   variables with an empty domain, several transforms, id 0). "An objective
   with a variable the problem never had can be answered wrongly": confirm
   the example and the three outcomes, and check that the README's stated
   condition and one-line check are sufficient for a caller to stay safe.
   "The order of the transforms does not matter": is the README's wording
   careful enough.
3. **The Lean mirror.** Rerun `rebuild.sh`. The six main theorems
   (`solve_sound`, `solve_correct`, `twoPhaseSimplexTotal_sound`,
   `twoPhaseSimplexTotal_agrees`, `exists_fuel_twoPhaseSimplex_eq_ok`,
   `twoPhaseSimplex_error`) keep their statements at the kernel level;
   `Spec.lean` and `SpecTermination.lean` are byte for byte unchanged; the
   edits to the two sanity files are exactly the twelve constructions and
   change no statement's meaning (list each changed line and say so).
4. **The new theorems** (`Proofs/FurtherObjective.lean`): are the statements
   the right ones (they say an answer of the recipe is true of the solved
   problem, for an objective over `result.originalVars`); is the hypothesis
   the README's check; is anything vacuous; what is deliberately not proved,
   and does the module doc say so.
5. **The orchestrator's decisions**: say where you disagree, in particular on
   dropping the test that pins the wrong answer, and on leaving a guarded
   library function for later.
6. **Staging**: one Haskell branch, one Lean branch; can one implementor per
   repository carry each out from the plan and the scripts; what is missing.

Read-only apart from `/Users/junaid/Documents/personal/git/simplex-worktrees/_orchestration/change4/review-scratch/` and
`/Users/junaid/Documents/personal/git/simplex-method/.local-reviews/followups/change4/review/`; no git writes; never build or
edit inside a worktree (work on exports; leave no `build` directory behind).
Write `/Users/junaid/Documents/personal/git/simplex-worktrees/_orchestration/change4/plan-review-round1.md`: verdict (`agree` / `changes needed`),
numbered points with evidence and the exact change to the plan. Do not invent
points. Then the single line `done` in `/Users/junaid/Documents/personal/git/simplex-worktrees/_orchestration/change4/plan-review-round1.done`, and stop.
