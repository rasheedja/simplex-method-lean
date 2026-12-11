# Brief: review the plan for phase two and the soundness assembly

You are the plan reviewer for branch `proof/sound` (worktree `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-sound`,
on `proof/transforms`) of a verified Lean 4 port of a Haskell two-phase
simplex solver. A planner wrote `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-sound/docs/process/proof-sound/plan.md` (835 lines) and proved every
statement, including `theorem solve_sound (fuel : Nat) : Sound (solve fuel)`,
in `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-sound/docs/process/proof-sound/scratch/All.lean`; its account is `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-sound/docs/process/proof-sound/planner-report.md`, its brief
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-sound/docs/process/proof-sound/planner-brief.md`. An implementor will turn the scratch into library
files. The phase-one library it stands on is being finished on
`proof/phase-one` (`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one`, head bab42c3 plus one file in
progress); the scratch takes phase one from that branch's planner scratch.

The Lean kernel has checked the scratch (confirm it compiles: the three
commands in the planner's report). So do not re-prove. Review what the kernel
cannot check:

1. **The final theorem is the right one.** `solve_sound` is stated against
   `Linear/Simplex/Spec.lean`'s `Sound` and `solve` from
   `Linear/Simplex/Solver/TwoPhase.lean`, with no hypothesis. Confirm with
   `#check` and `#print axioms` in a scratch file of your own that nothing
   else is assumed anywhere on its dependency path **except** the phase-one
   prelude, and list exactly which statements are taken from that prelude
   rather than from a committed library file. Compare each of those with
   what is committed on `proof/phase-one` now
   (`Linear/Simplex/Proofs/PhaseOneDefs.lean`, `PhaseOneFinish.lean`,
   `PhaseOneRows.lean`, `PhaseOneStart.lean`): are the four theorems the
   assembly needs derivable from those files as they stand (try it, in a
   scratch file in that worktree's `docs/process/proof-sound-check/`)?
2. **The termination interface.**
   `terminates_of_simplexPivot` reduces `Terminates solve` to
   `∀ z d, d.Feasible z → z ∈ d → ∃ fuel r, simplexPivot fuel z d = .ok r`.
   Is that hypothesis true (Bland's rule over exact rationals: think about
   whether `Dict.Feasible` as defined in `Proofs/Feasible.lean` is enough,
   or whether a provable version needs more, such as finiteness facts that
   are automatic for a `TreeMap`)? Is it the natural statement for a
   separate branch to prove? The planner's open question 1.
3. **Statements against their consumers and the spec.** The five
   `twoPhaseSimplex_*` theorems against the six fields of `Sound`;
   `twoPhaseSimplex_error`; the phase-two theorems. Anything weaker than it
   looks, or awkward for a later reader?
4. **The plan as a brief for one implementor**: staging (four commits),
   shared-file edits (`foldr_induction` in `LinearExpr.lean`; the transforms
   and phase-one branches have both touched shared files recently), naming
   (`FeasibleSystem.Represents.*` lemmas outside the defining file), the
   planner's six open questions. The orchestrator's provisional answers:
   (1) to be settled by your point 2; (2) start `PhaseTwo.lean` as soon as the
   base exists, the rest after phase one lands; (3) leave `Fuel.lean` alone;
   (4) `foldr_induction` may go in `LinearExpr.lean`; (5) dot-notation names
   are fine; (6) the total solver waits for termination.

Read-only apart from `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-sound/docs/process/proof-sound/review-scratch/` (and the one check folder named
above); no git writes. Write `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-sound/docs/process/proof-sound/plan-review-round1.md`: verdict (`agree` /
`changes needed`), numbered points with evidence and the exact change to the
plan. Do not invent points. Then stop.
