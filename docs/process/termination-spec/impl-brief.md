# Brief: apply the agreed termination spec changes

Worktree `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-spec-review`, branch `spec-review`. Lean 4.36.0, no Mathlib; build with
`nix develop -c lake build` from the worktree root.
`Linear/Simplex/SpecTermination.lean` exists uncommitted (written by the
orchestrator) and `Linear.lean` already imports it.

Read `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-spec-review/docs/process/termination-spec/review-round1.md` (findings 1 to 4, with exact proposed Lean and doc
text) and `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-spec-review/docs/process/termination-spec/response-round1.md` (all accepted). The reviewer's files are in
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-spec-review/docs/process/termination-spec/scratch/`: `Facts.lean`, `Port.lean`, `Compose.lean`, `README.md`.

Do exactly this:
1. `SpecTermination.lean`: add `TotalSolver` and `TotalSolver.toSolver` after
   `Correct` exactly as proposed (finding 1); add to the header one sentence
   saying that the end result of the project is `Sound` of a total solver and
   that `Correct` is the step towards it; replace `Correct`'s doc comment
   (finding 3); replace the header's last sentence (finding 4). `Terminates`,
   `FuelMonotone` and the fields of `Correct` do not change by a character.
2. Create `Linear/Simplex/SpecTerminationSanity.lean` from `scratch/Facts.lean`
   in the header and namespace style of `SpecSanity.lean`: keep every theorem
   and definition about the spec (`answer_unique`, the rejected solvers,
   `correct_delay`, `terminates_iff_exists_bound`, `firstFrom`, `totalOf`,
   `totalByDoubling` and their theorems, `correct_of_sound_total`, ...). It
   must not import or mention the port (`Solver/TwoPhase.lean` is not on this
   branch); if `Facts.lean` has anything that does, leave it out and say so.
   It must compile whether `Var` is `Int` (this branch) or `Nat`: check by
   temporarily switching `abbrev Var` in `Types.lean`, building, and switching
   back.
3. Import it from `Linear.lean`.

Rules: no `sorry`, no new `axiom`, no warnings, no git writes, nothing else
edited. `Spec.lean` and `SpecSanity.lean` are not touched.

Write `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-spec-review/docs/process/termination-spec/impl-report.md`: the final text of `SpecTermination.lean`, the list
of declarations in `SpecTerminationSanity.lean`, anything left out and why,
build results under both `Var` types, `#print axioms` for three theorems.
Then stop.
