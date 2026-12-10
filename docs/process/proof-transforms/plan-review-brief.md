# Brief: review the transforms plan

You are the plan reviewer for branch `proof/transforms` (worktree
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-transforms`) of a verified Lean 4 port of a Haskell two-phase simplex
solver. A planner agent wrote `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-transforms/docs/process/proof-transforms/plan.md` (930 lines, 93 Lean statements) and
proved every statement in `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-transforms/docs/process/proof-transforms/scratch/Transforms.lean` in scratch style; its
account is `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-transforms/docs/process/proof-transforms/planner-report.md`, and its brief was `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-transforms/docs/process/proof-transforms/planner-brief.md`.
An implementor will turn the scratch into library-quality files.

The Lean kernel has checked the scratch proofs (confirm they still compile:
`nix develop -c lake build`, then `nix develop -c lake env lean` on the
scratch files). So do not re-prove. Review what the kernel cannot check:

1. **The definitions**, which later branches will cite: `decode`, the
   interface predicates in the planned `Proofs/Nonneg.lean`
   (`FeasibleNonneg`, `IsOptimalNonneg`, `IsUnboundedNonneg`), `FreshFor`,
   `GenInv`, `Block`. Does each say what its doc comment says; is any
   vacuous, over-strong, or awkward for its consumers? The planner chose
   "non-negative on the mentioned variables" over "non-negative everywhere"
   for the interface: is that right for the phases (read
   `optimizeFeasibleSystem`/`displayResults` in
   `Linear/Simplex/Solver/TwoPhase.lean`: the result map holds the objective
   variable's row), and is it what a phase-one/phase-two soundness theorem can
   actually deliver? The dictionary-level results those phases will be built
   from are on branch `proof/simplex-pivot`
   (`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplex-pivot/Linear/Simplex/Proofs/Feasible.lean` and
   `SimplexPivot.lean`): `Dict.FeasiblePoint z d x` demands non-negativity at
   every variable other than `z`. Say exactly how the two meet, and what
   bridging lemma is needed and where it belongs.
2. **The main theorems against the spec.** Read `Linear/Simplex/Spec.lean`.
   Do the transport theorems (infeasible, optimal, unbounded, the map level,
   `keys`) give exactly what each field of `Sound` needs? The planner's
   "Part 6" derives `Sound (solve fuel)` from them plus an assumed
   `PhaseSpec`: is `PhaseSpec` a reasonable thing to ask of the phase
   branches, and is anything smuggled into it that is really the transforms'
   job?
3. **Adequacy of the evidence** for "no wrong answer": the fuzz and edge
   cases (`Fuzz.lean`, `EdgeCases.lean`). Try a few inputs of your own that
   they may have missed (an id that is both fixed and in a constant
   constraint; a variable only in an objective with an empty domain; many
   splits so that fresh ids interleave; a domain-map entry for an id above
   every mentioned id).
4. **The plan as a brief for an implementor**: organisation into files, what
   goes into the shared library files (`LinearExpr.lean`, `MapLemmas.lean`;
   other branches are adding to these too, so additions should be few and in
   named sections), the rules, the size estimate, and the planner's six open
   questions. The orchestrator's provisional answers: (1) to be settled by
   your point 1; (2) no exact "iff" needed; (3) no counterexample theorems;
   (4) item 9 skipped; (5) Part 6 goes to the assembly branch, not this one;
   (6) keep `Nonneg.lean` separate so the phase branches can import it. Say
   where you disagree.

Read-only apart from `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-transforms/docs/process/proof-transforms/review-scratch/`; no git writes. Write
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-transforms/docs/process/proof-transforms/plan-review-round1.md`: verdict (`agree` / `changes needed`), numbered
points with evidence and the exact change to the plan. Do not invent points.
Then stop.
