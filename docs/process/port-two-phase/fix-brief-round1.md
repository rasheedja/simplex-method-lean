# Fix round 1 (implementor B)

Your port is committed and has been rebased; the worktree head is now
cb16cfc. Review: `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-two-phase/docs/process/port-two-phase/review-round1.md` (the port itself needs no change; it
matched the Haskell on 1.4 million cases). Triage: `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-two-phase/docs/process/port-two-phase/responses.md`. All four
findings are accepted. Tests only:

1. **Finding 1.** Add the four `gap-remove-*` blocks from
   `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-two-phase/docs/process/port-two-phase/review-scratch/tests/gaps.ghci` / `gaps.out` to your provenance files
   and regenerate.
2. **Finding 2.** Add the four error blocks from
   `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-two-phase/docs/process/port-two-phase/review-scratch/tests/errors.ghci` / `errors.out`; extend the generator
   so an `error:` line renders as `== .error (.impossible "<text>")`. The plan
   sentence about inputs on which the Haskell throws applies to division by
   zero only; at an `error` site the exception text is the provenance.
3. **Finding 3.** Add the eight remaining blocks of `gaps.ghci`.
4. **Finding 4.** Amend your report: the banned-word search has one hit,
   `Linear/Simplex/SpecSanity.lean:281`, the word "unless" in a docstring.

Rerun the Haskell yourself for every added block (do not copy the reviewer's
`.out` without rerunning) and confirm it matches theirs. Do not touch
`Linear/Simplex/Solver/TwoPhase.lean` or any file you do not own. No git
writes. Confirm, as the reviewer did, that the three wrong ports of finding 1
(`maxKey?`, `coeff > 0`, `reverse`) now fail at least one guard each, in a
copy outside the tracked files.

Finish with `nix develop -c lake build` and `lake build Test`, then append a
"Fix round 1" section to `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-two-phase/docs/process/port-two-phase/report.md` with guard counts before and after and
the wrong-port results, write the single line `done` to `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-two-phase/docs/process/port-two-phase/fix-round1.done`,
and stop.
