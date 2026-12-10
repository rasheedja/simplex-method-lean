# Brief: implementor B, branch `port/two-phase`

Worktree: `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-two-phase`. Lean 4.36.0, no Mathlib. Build with
`nix develop -c lake build` and `nix develop -c lake build Test` from the
worktree root.

Read, in this order:
1. `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-two-phase/docs/process/port-algorithm/plan.md` (agreed plan, revision 3). You are implementor B: you own
   `Linear/Simplex/Solver/TwoPhase.lean` and `Test/TwoPhase.lean`, which are
   one-line placeholders now, and nothing else.
2. `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-two-phase/docs/process/port-algorithm/step0-report.md`: what implementor A built for you, exact signatures,
   and a "What B must know" section. Read `Linear/Simplex/Util.lean` and
   `Test/Support.lean` too.
3. `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-two-phase/docs/process/port-algorithm/plan-review-round1.md` and `plan-review-round2.md`: the plan reviewer
   read the Haskell closely (laziness, partial functions, which `Std`
   functions have lemmas) and left working probes in `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-two-phase/docs/process/port-algorithm/scratch/`,
   including `ExceptProbe.lean` (shape of `pivot`, fuel, `minimumBy`) and
   `haskell-probe.ghci` (how to get whole results out of the Haskell).
4. The Haskell: `/Users/junaid/Documents/personal/git/simplex-worktrees/hs-fix/src/Linear/Simplex/Solver/TwoPhase.hs` and
   `/Users/junaid/Documents/personal/git/simplex-worktrees/hs-fix/test/Linear/Simplex/Solver/TwoPhaseSpec.hs`. The plan's line
   numbers refer to these.

Do the plan's B part: port every function of `TwoPhase.hs` under the
translation rules, end the file with `solve`, and write the tests in the
plan's "B's coverage" and "Fuel" items with provenance under
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-two-phase/docs/process/port-two-phase/haskell-expected/`.

Rules:
- Do not edit any file you do not own. If you need a helper in `Util.lean` or
  an instance in `Test/Support.lean`, write the request (exact signature and
  why) to `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-two-phase/docs/process/port-two-phase/request-to-A.md` and continue with other work; if you are
  blocked on it, stop.
- Do not edit `Linear/Simplex/Spec.lean`.
- No git writes (no commit, stash, checkout, reset). `git diff`/`status` are fine.
- Where the plan fixes a shape (fuel match, `(m.filter p).minKey?`,
  `minimumBy` with the given `lt`, where `removeArtificialBasics` is bound,
  helper naming and parameter order), use exactly that.
- No `sorry`, `partial`, `unsafe`, `panic!`, `axiom`.
- A failing `#guard` means the port is wrong until shown otherwise. Never
  edit an expected value to make a guard pass; expected values only come from
  the Haskell output files.
- Do not run cabal in `hs-fix` concurrently with heavy rebuilds if you see
  lock errors; just retry. Do not modify anything in `hs-fix`.

Write `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-two-phase/docs/process/port-two-phase/report.md` as the plan's "Report" section describes, including a
table mapping every Haskell function and `where` helper to its Lean name, and
the list of every `error` site with its Lean `throw`. Then stop.
