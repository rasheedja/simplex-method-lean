# Brief: review the port of `Util`

You are the reviewer. Review branch `port/algorithm` in worktree
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-port` against `spec-review` (`git diff spec-review...HEAD`), limited
to: `Linear/Simplex/Types.lean`, `Linear/Simplex/Util.lean`, `Test/`,
`Test.lean`, `Linear.lean`, `lakefile.toml`. (`Solver/TwoPhase.lean` and
`Test/TwoPhase.lean` are placeholders another implementor is replacing on a
stacked branch; ignore them.)

Context: `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-port/docs/process/port-algorithm/plan.md` (agreed plan, revision 3; implementor A's part),
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-port/docs/process/port-algorithm/step0-report.md` and `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-port/docs/process/port-algorithm/report.md` (A's reports; do not accept them as
proof). The Haskell source of truth is `/Users/junaid/Documents/personal/git/simplex-worktrees/hs-fix/src/Linear/Simplex/Util.hs`
and `Types.hs` (commit 7e29aee for `src`). Later branches will prove theorems
about this code, so fidelity and provability both matter.

Decide:
1. **Fidelity.** Compare every Lean definition with its Haskell original line
   by line: same checks, same order, same argument order (`f new old`),
   same fold direction, same treatment of zero coefficients and missing keys.
   List every behaviour difference, however small. Try to find an input on
   which the Lean and the Haskell disagree: run both (Haskell through
   `nix develop -c cabal repl -v0 lib:simplex-method < script.ghci` from
   `hs-fix`; Lean through `nix develop -c lake env lean <file>` from the
   worktree). A randomised or enumerated comparison of `simplifySystem` on
   many small inputs would be worth more than reading.
2. **Plan conformance.** Translation rules 1 to 11, the fixed definition
   bodies, the scoped instances, no banned constructs.
3. **Tests.** Do the 77 guards assert what they claim; does each expected
   value really come from the recorded Haskell output
   (`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-port/docs/process/port-algorithm/haskell-expected/`); gaps that matter?
4. **Provability.** Anything in how these are written that will make proofs
   about them needlessly hard (for example a definition shape `simp` cannot
   unfold, or a helper with no usable lemmas) where an equally faithful shape
   would be easier. Give evidence: try to state and prove one small lemma
   about each of `insertWith`, `combineVarLitMapSums`, `withoutKeys` and
   `mapAccumL` in a scratch file and report what happened.

Rules: read-only apart from `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-port/docs/process/port-algorithm/review-scratch/`; no edits to tracked files;
no git writes; do not modify `hs-fix`.

Write `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-port/docs/process/port-algorithm/review-round1.md`: first line `Reviewed commit: <git log -1 --format=%h>`,
verdict (`approve` / `changes needed`), numbered findings with severity
(must-fix / should-fix / nit), location, evidence, expected behaviour. Do not
invent findings. Then stop.
