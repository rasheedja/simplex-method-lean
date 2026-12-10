# Brief: implement the transforms branch

Branch `proof/transforms`, worktree `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-transforms` (now on
`proof/simplify-system`). Lean 4.36.0, core and `Std` only;
`nix develop -c lake build` from the worktree root.

Read `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-transforms/docs/process/proof-transforms/plan.md` (its "Revision 2" section at the end overrides the text
above it), then `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-transforms/docs/process/proof-transforms/plan-review-round1.md` (exact statements of the additions
and moves), then the proofs: `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-transforms/docs/process/proof-transforms/scratch/Transforms.lean` Parts 0 to 5 (every
statement of the plan, in scratch style) and `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-transforms/docs/process/proof-transforms/review-scratch/Bridge.lean`
and `TransformsPlus.lean` Part 7 (the additions). Read the library before
writing: `Proofs/MapLemmas.lean`, `LinearExpr.lean` (both have grown since
the scratch was written), `ExceptLemmas.lean`.

Produce the plan's new files (`Proofs/Nonneg.lean`, `Proofs/Transforms.lean`,
`Proofs/Preprocess.lean`, as the plan with Revision 2 item 4 assigns their
contents), the few library additions in the sections Revision 2 names, and the
import lines in `Linear.lean`. Do **not** port Part 6, `PhaseSpec` or
`PhaseShape`. Library quality, as in `Proofs/Pivot.lean`: sections, a doc
comment on every definition and theorem saying what it is for,
`autoImplicit false`, `Std`-style names, `simp only [...]` and named lemmas
rather than bare `simp` (the reviewer's `simp?` probe shows the `Block`
lemmas convert case by case), implicit arguments where a hypothesis determines
them. The definitions are exactly the plan's.

Rules: the plan's. No `sorry`; no git writes; nothing edited outside those
files; no statement weakened silently (fix and record with the counterexample
if one is false). This is a large conversion (the planner estimates 1700 to
2100 lines): work file by file and keep the build green as you go.

Finish with the plan's verification (clean build directory, both targets,
grep, `axioms.out`), write `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-transforms/docs/process/proof-transforms/report.md`, and stop.
