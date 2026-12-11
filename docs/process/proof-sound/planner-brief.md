# Brief: write the plan for phase two and the assembly of `Sound`

You reviewed the phase-one plan and, in your sections R2 to R5
(`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one/docs/process/proof-phase-one/review-scratch/Review.lean.in`), proved phase two's "optimal" and
"unbounded" on the real `optimizeFeasibleSystem`, and all six fields of the
assembly's `PhaseShape`, from `FeasibleSystem.Represents`. You are now the
planner for the branch that turns that into the project's soundness theorem.
Another agent will review your plan and a third will implement it.

Worktree: `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-sound`, branch `proof/sound`, currently on
`proof/transforms` (commit c3f0752), so the transforms library is real here:
`Linear/Simplex/Proofs/Nonneg.lean`, `Transforms.lean`, `Preprocess.lean`.
The phase-one library is being implemented now on `proof/phase-one`
(`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one`: Part 0 and `PhaseOneDefs.lean` are committed at
576da6f; `PhaseOneFinish.lean`, `PhaseOneRows.lean`, `PhaseOneStart.lean`,
`PhaseOne.lean` follow). The orchestrator will put this branch on top of both
before implementation. Until then, for scratch work, take phase one's
definitions and main theorems from the planner's scratch
(`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one/docs/process/proof-phase-one/scratch/All.lean`) as you did before, and say exactly which statements
of the finished phase-one library the plan relies on (names as in
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one/docs/process/proof-phase-one/plan.md` with its Revision 2). Scratch files go in `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-sound/docs/process/proof-sound/scratch/`.

## What the branch must establish

1. **Phase two** (`Proofs/PhaseTwo.lean`): the three facts about
   `phase2ObjectiveRow`; `displayResults`; then `optimizeFeasibleSystem`
   returning `.optimal m` or `.unbounded` means what your `phaseTwo_optimal`
   and `phaseTwo_unbounded` say, for an objective whose keys are reserved; and
   `optimizeAllObjectives` over a list. Also the error side, in the form
   termination needs (compare your point 3c for phase one): which
   `.impossible` sites phase two can reach (none, presumably), and "phase two
   answers with every fuel with which its `simplexPivot` run answers", stated
   without helper definitions.
2. **The assembly** (`Proofs/Sound.lean`): the final theorem

   ```lean
   theorem solve_sound (fuel : Nat) : Sound (solve fuel)
   ```

   from the transforms theorems (`not_feasible_of_preprocess`,
   `feasible_decode`, `postprocess_eq_optimal`, `isUnbounded_of_preprocess` /
   `postprocess_unbounded`, `length_of_preprocess`, the bridge lemmas of
   `Nonneg.lean`), phase one's three main theorems, and phase two. The
   transforms planner's Part 6 and the transforms reviewer's Part 7
   (`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-transforms/docs/process/proof-transforms/scratch/Transforms.lean`,
   `review-scratch/TransformsPlus.lean`: `twoPhaseSimplex_eq_ok`,
   `optimizeOne_eq_ok`, `sound_of_phaseSpec`, `sound_of_phaseShape`) did this
   against an assumed `PhaseShape`; your R4 proved `PhaseShape`. Decide
   whether `PhaseShape` should exist in the library at all or whether the
   assembly should cite the phase theorems directly; prefer whatever leaves
   the fewest definitions between a reader and `solve_sound`.
   Every field of `Sound` in `Linear/Simplex/Spec.lean`: `infeasible`,
   `feasible`, `objectives`, `optimal`, `keys`, `unbounded`.
3. **The termination interface**, stated but not proved here unless it is
   cheap: what remains to prove `Terminates solve` once "`simplexPivot`
   answers with some fuel on every feasible dictionary that has its objective
   row" is available (Bland's rule; nobody has proved it). Ideally one theorem
   of the form "if every feasible dictionary with its objective row has a fuel
   at which `simplexPivot` answers, then `Terminates solve`", using
   `exists_dict_findFeasibleSolutionReserving_ok`, the phase-two analogue, and
   `Proofs/Fuel.lean`. If it is cheap, include it in this branch as a
   conditional theorem: it reduces the rest of the project to one statement
   about `simplexPivot`.

Things to settle and write down: the `whnf` timeout the transforms planner met
when unfolding `twoPhaseSimplex` (its report, open question 5); how
maximise/minimise enters (`signedObjective`, `restoreSign`); the reserved set
(`objectiveVars` and `fixedVars` in `twoPhaseSimplex`) and why the transformed
objectives' keys are reserved; zero objectives; several objectives sharing one
feasible system. **If you find an input on which the port's answer looks
wrong, stop and report that first.**

## What to produce

1. Scratch files that state `solve_sound` and prove it, or as much as shows
   the route works, with the phase-one statements as the only assumptions.
2. `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-sound/docs/process/proof-sound/plan.md`, in the format of `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one/docs/process/proof-phase-one/plan.md` with its Revision 2 and your
   own review's corrections to that format: intention; definitions fixed
   exactly (as few as possible); every theorem with its exact Lean statement,
   copied from the scratch by script so it cannot be truncated; the route;
   staging as commits of at most about 500 library lines each with what each
   needs; shared-file rules; rules (same as the other proof branches); out of
   scope; verification; report.
3. `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-sound/docs/process/proof-sound/planner-report.md`: findings, decisions and why, open questions, an
   honest size estimate.

Rules: no edits to tracked files; no git writes. Then stop.
