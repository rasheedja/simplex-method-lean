# Brief: review the transforms branch

You are the reviewer. Head commit of `proof/transforms` in
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-transforms` against `proof/simplify-system`
(`git diff proof/simplify-system...HEAD -- Linear/`): new files
`Proofs/Nonneg.lean`, `Proofs/Transforms.lean`, `Proofs/Preprocess.lean`, and
additions to `Proofs/MapLemmas.lean` and `Proofs/LinearExpr.lean`.

Context: `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-transforms/docs/process/proof-transforms/plan.md` (the "Revision 2" section at the end overrides the text
above it), `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-transforms/docs/process/proof-transforms/plan-review-round1.md` and `-round2.md` (the plan debate, with
exact statements of the additions), `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-transforms/docs/process/proof-transforms/report.md` (the implementor's report;
not proof). The plan's statements were all proved earlier in scratch
(`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-transforms/docs/process/proof-transforms/scratch/Transforms.lean`, `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-transforms/docs/process/proof-transforms/review-scratch/TransformsPlus.lean`), and
the Lean kernel has checked the library proofs. So review what the kernel
cannot:

1. **Definitions**, on the trusted reading path of the final theorem:
   `decode`, `FeasibleNonneg`, `IsOptimalNonneg`, `IsUnboundedNonneg`, and
   the proof-side `FreshFor`, `GenInv`, `Block`, `encode`. Each exactly as
   agreed, each doc comment true.
2. **Statements.** Every deliverable of the plan and the review present and at
   least as strong as agreed, no hypothesis added. The report says 14
   theorems have different binders (implicit where a hypothesis determines
   them): check each is the same statement. Restate the main theorems
   (`not_feasible_of_preprocess`, `feasible_decode`, `postprocess_optimal`,
   `postprocess_eq_optimal`, `isUnbounded_of_preprocess`,
   `postprocess_unbounded`, `length_of_preprocess`, the four bridge lemmas,
   `mem_collectAllVars`) from the plan and review in a scratch file and close
   each with the library theorem. Use the implementor's
   `impl-check/Statements.lean` as a starting point, not as proof.
3. **No cheating.** No `sorry`/`axiom`/`native_decide`/`unsafe`; nothing
   edited outside the three new files, the named sections of the two library
   files and `Linear.lean`; `#print axioms` of a sample you choose.
4. **Usability: the assembly.** The plan reviewer derived
   `Sound (solve fuel)` from these theorems plus a `PhaseShape` hypothesis
   about the two phases (`review-scratch/TransformsPlus.lean` Part 7,
   `sound_of_phaseShape`; `review-scratch/Bridge.lean`). Redo that derivation
   against the **library** theorems in a scratch file under
   `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-transforms/docs/process/proof-transforms/impl-review-scratch/`: does it still go through, and is anything
   awkward (for example the `whnf` timeout the planner met when unfolding
   `twoPhaseSimplex` with the reserved set as a metavariable)? Report the
   exact lemma you would add or restate.
5. **Quality**, briefly: organisation, names, docs, `simp` attributes, proof
   robustness, build time of the three files.

Read-only apart from `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-transforms/docs/process/proof-transforms/impl-review-scratch/`; no git writes. Lean 4.36.0:
`nix develop -c lake build` first, then `nix develop -c lake env lean <file>`.
Write `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-transforms/docs/process/proof-transforms/review-round1.md`: first line
`Reviewed commit: <git log -1 --format=%h>`, verdict (`approve` /
`changes needed`), numbered findings with severity (must-fix / should-fix /
nit), evidence, exact proposed change. Do not invent findings. Then stop.
