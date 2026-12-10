# Brief: review the phase-one plan

You are the plan reviewer for branch `proof/phase-one` (worktree
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one`, now on `proof/simplify-system`, which contains every
earlier proof branch) of a verified Lean 4 port of a Haskell two-phase simplex
solver. A planner agent wrote `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one/docs/process/proof-phase-one/plan.md` (1000 lines) and proved every
statement in `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one/docs/process/proof-phase-one/scratch/All.lean` (about 2100 lines, scratch style); its
account is `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one/docs/process/proof-phase-one/planner-report.md`, its brief `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one/docs/process/proof-phase-one/planner-brief.md`. An
implementor will turn the scratch into library-quality files.

The Lean kernel has checked the scratch proofs (confirm they still compile on
this base: `nix develop -c lake build`, then the two commands in the planner's
report). So do not re-prove. Review what the kernel cannot check:

1. **Assumptions now real.** The scratch assumed three statements of
   `proof/simplify-system`, which is now underneath
   (`Linear/Simplex/Proofs/SimplifySystem.lean`). Do the library theorems
   match the assumed forms exactly, so the hypotheses can simply be
   discharged? Show it in a scratch file.
2. **The definitions**, which phase two and the assembly will cite:
   `NonnegSolution`, `FeasibleSystem.Represents` (each of its seven fields),
   `phaseOneStart`, `phaseOneFinish` and the theorem that
   `runPhaseOne = phaseOneStart >>= phaseOneFinish`. Does each say what its
   doc comment says; is any field vacuous, over-strong, or unusable? Are
   computing definitions in a proof file a sound device here (they are proved
   equal to the solver's code, which is not edited)?
3. **The three main theorems against their consumers.** (a) The assembly will
   need, per the transforms plan review
   (`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-transforms/docs/process/proof-transforms/plan-review-round1.md`,
   point 2, `PhaseShape`): "none" means no everywhere-non-negative solution
   of `cs`; "some" means one exists; a reserved id or a key of `cs` is not
   `fs.objectiveVar`. (b) Phase two (`optimizeFeasibleSystem`,
   `phase2ObjectiveRow`, `displayResults` in
   `Linear/Simplex/Solver/TwoPhase.lean`) starts from `fs`: read it and decide
   whether `Represents` is enough to prove phase two's "optimal" (the reported
   map satisfies `cs`, is non-negative off the objective variable, and is no
   worse than every everywhere-non-negative solution) and "unbounded". The
   planner's Part 6 assumed three facts about the phase-two objective row
   without checking them against `phase2ObjectiveRow`: check them, at least
   by evaluation on examples and ideally by a scratch proof, because a wrong
   interface here costs a whole branch. (c) The error theorem: is "the only
   error is out of fuel" stated in the form the termination work needs
   (`Proofs/Fuel.lean`, `SpecTermination.lean`)?
4. **Split and order.** The planner estimates 2700 to 3050 library lines and
   proposes Parts 0, Defs, A, B, C. Recommend how to stage it for
   implementors with limited context: which parts are separate commits, what
   each needs from the others as exact statements, what can be cut or
   deferred without weakening the three main theorems.
5. **Shared files.** The transforms branch is being implemented in parallel
   and also adds to `LinearExpr.lean` and `MapLemmas.lean` (see the
   "Revision 2" section of
   `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-transforms/docs/process/proof-transforms/plan.md`): list the
   overlaps (`holds_congr`, `le_max?_getD`, anything else) and say which
   branch should own each.

Read-only apart from `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one/docs/process/proof-phase-one/review-scratch/`; no git writes. Write
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one/docs/process/proof-phase-one/plan-review-round1.md`: verdict (`agree` / `changes needed`), numbered
points with evidence and the exact change to the plan. Do not invent points.
Then stop.
