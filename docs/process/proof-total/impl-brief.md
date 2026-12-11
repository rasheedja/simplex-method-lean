# Brief: implement the final branch

Branch `proof/total`, worktree `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-total`, on `proof/bland`. Lean
4.36.0, core and `Std` only; `nix develop -c lake build` from the worktree
root.

Read `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-total/docs/process/proof-total/plan.md`: its "Revision 2" section at the end overrides the text
above it; read that first. Then
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-total/docs/process/proof-bland/review-round1.md`: its findings 1 to 7
(comment fixes you apply here, each with exact text) and its section "Review
of the final-branch plan" (P1 to P6, with exact text for P2). The Lean you
need is already written and compiling in
`docs/process/proof-bland/impl-review-scratch/Total.lean` and `TotalAlt.lean`.
Read `Linear/Simplex/Spec.lean`, `SpecTermination.lean`,
`SpecTerminationSanity.lean`, `Proofs/Termination.lean`, `Proofs/Sound.lean`
and `Test/TwoPhase.lean` before writing.

Produce the plan's six deliverables with Revision 2. Points to be careful
about:
- **No statement or proof of an existing theorem changes.** In the existing
  proof files you edit comments only, and add the two theorems to
  `Proofs/Termination.lean`.
- **The spec files are not touched**: `Spec.lean`, `SpecSanity.lean`,
  `SpecTermination.lean`. In `SpecTerminationSanity.lean` you change exactly
  the one header sentence the plan gives.
- **The README is the first thing a stranger reads.** Write it plainly, state
  exactly what is proved and what is not, and claim nothing more. It must be
  true sentence by sentence: for each factual claim, know where in the
  repository it is established. The Haskell library is
  `simplex-method` by the same author; do not invent URLs, version numbers
  or publication details. If you need a fact you cannot verify from the
  repository, leave it out and list it in the report.
- **Tests:** expected values in `Test/Total.lean` are copied from the existing
  guards of `Test/TwoPhase.lean`, not recomputed.

Rules: the plan's. No `sorry`; no git writes; nothing edited except the
files the plan with Revision 2 names.

Finish with the plan's verification, including Revision 2 item 5 (the
inventory comparison and the unchanged-files check), keep outputs under
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-total/docs/process/proof-total/`, write `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-total/docs/process/proof-total/report.md`, and stop.
