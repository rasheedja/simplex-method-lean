# Brief: apply the agreed spec changes

Worktree `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-spec-review`, branch `spec-review`. Lean 4.36.0, no Mathlib; build with
`nix develop -c lake build` from the worktree root.

Read `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-spec-review/docs/process/spec-review/review-round1.md` (findings 1 to 5, each with exact proposed Lean)
and `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-spec-review/docs/process/spec-review/response-round1.md` (all five accepted). The reviewer's working files
are in `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-spec-review/docs/process/spec-review/scratch/`: `Proposed.lean`, `Sanity.lean`, `Weak.lean`.

Do exactly this, and nothing else:
1. `Linear/Simplex/Spec.lean`: add the `keys` field to `Sound` after
   `optimal` (finding 1); replace the doc comments of `Sound`, `Feasible` and
   `Solver` with the proposed ones (findings 3, 4, 5); add to the file's
   header comment one sentence pointing to `SpecSanity.lean` as the
   machine-checked facts about these definitions. No other definition changes
   by a single character.
2. Create `Linear/Simplex/SpecSanity.lean` from `scratch/Sanity.lean`: drop
   the review header, keep every theorem, add `junkSolver`, its soundness
   under the old fields restated honestly if still meaningful (otherwise drop
   that one), and `junkSolver_not_soundWithKeys` renamed to say it is not
   `Sound` (the `keys` field is now part of `Sound`). Give the file a short
   header explaining to a reader who is not a Lean expert what it is for.
   It must compile whether `Var` is `Int` (this branch) or `Nat` (a later
   branch changes it): check by temporarily switching `abbrev Var` in
   `Types.lean`, building, and switching back. Leave `Types.lean` unchanged.
3. Import it from `Linear.lean`.

Rules: no `sorry`, no new `axiom`, no warnings. No git writes. Do not touch
`docs/` except to write your report.

Write `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-spec-review/docs/process/spec-review/impl-report.md`: the exact diff of `Spec.lean` (paste
`git diff -- Linear/Simplex/Spec.lean`), the list of theorems in
`SpecSanity.lean`, build results under both `Var` types, and
`#print axioms` output for three of the theorems. Then stop.
