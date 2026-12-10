# Brief: review a short plan

You are the plan reviewer. Read `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-fuel/docs/process/proof-fuel/plan.md` (worktree `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-fuel`). It
lifts two reviewers' existing scratch proofs into the development: that more
fuel never changes the port's answer, and that a terminating solver never
reports an "impossible" state.

Read `Linear/Simplex/SpecTermination.lean`, the fueled functions of
`Linear/Simplex/Solver/TwoPhase.lean` (`simplexPivot`, `runPhaseOne`,
`findFeasibleSolutionReserving`, `optimizeFeasibleSystem`,
`optimizeAllObjectives`, `twoPhaseSimplex`, `solve`), and the two scratch
files the plan names. Lean 4.36.0, no Mathlib,
`nix develop -c lake env lean <file>` from the worktree root (run
`nix develop -c lake build` first); scratch in `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-fuel/docs/process/proof-fuel/scratch/`.

Decide, briefly:
1. Is every statement in the plan true as written, and do the scratch proofs
   still compile against the current `TwoPhase.lean` on this branch?
2. Is `Refines` the right notion, and are the "plain consequences" of item 2
   the forms later proofs (soundness of each phase; termination) will want?
3. Is the `ExceptLemmas` list the right shared toolkit: what is missing that
   proofs about `runPhaseOne`, `removeArtificialBasics` (`foldlM`),
   `systemWithArtificialVars` (`mapAccumLM`, already covered in
   `Proofs/MapLemmas.lean`) and `optimizeAllObjectives` (`mapM`) will need?
   Give exact statements.
4. Anything to cut.

Read-only apart from the scratch folder; no git writes. Write
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-fuel/docs/process/proof-fuel/plan-review-round1.md`: verdict (`agree` / `changes needed`), numbered
points with evidence and exact proposed changes. Do not invent points. Stop.
