# Brief: implement the linear-expression lemma library

Branch `proof/linear-expr`, worktree `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-linear-expr`. Lean 4.36.0, core
and `Std` only. Build with `nix develop -c lake build` from the worktree root.

Read, in this order:
1. `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-linear-expr/docs/process/proof-linear-expr/plan.md`, including "Revision 2" at the end, which overrides the text
   above it.
2. `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-linear-expr/docs/process/proof-linear-expr/plan-review-round1.md`: the exact statements of many deliverables, and
   why.
3. The scratch proofs: `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-linear-expr/docs/process/proof-linear-expr/scratch/Master.lean`, `Edits.lean`, `Helpers.lean`,
   and `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-linear-expr/docs/process/port-algorithm/review-scratch/Prove.lean`
   and `Probe.lean`. Nearly every deliverable is already proved there.
4. `Linear/Simplex/Spec.lean`, `SpecSanity.lean`, `Util.lean`, and skim
   `Linear/Simplex/Solver/TwoPhase.lean` so you know how the lemmas will be
   used.

Produce `Linear/Simplex/Proofs/MapLemmas.lean` and
`Linear/Simplex/Proofs/LinearExpr.lean`, the one docstring sentence in
`Util.lean`, and the two import lines in `Linear.lean`. This is a library
other agents will build on for weeks: organise it into sections with a short
doc comment on every theorem saying what it is for, use consistent
`Std`-style names, keep proofs robust (`simp only [...]`, named lemmas), and
make every statement as general as agreed.

Rules (the plan's "Rules" section, in full), and:
- Do not edit `Spec.lean`, `SpecSanity.lean`, `Types.lean`,
  `Solver/TwoPhase.lean`, or anything under `Test/`.
- No git writes. Do not edit the scratch folders; copy from them.
- If a statement in the plan or review turns out false or unprovable as
  written, do not weaken it silently: fix it and record it in the report with
  the counterexample.

Finish with the plan's "Verification" (clean build directory, both targets,
the grep, `axioms.out`) and write `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-linear-expr/docs/process/proof-linear-expr/report.md` as the plan's "Report"
section says. Then stop.
