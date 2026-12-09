# Brief: implementor A, branch `port/algorithm`

Worktree: `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-port`. Lean 4.36.0, no Mathlib. Build with
`nix develop -c lake build` and `nix develop -c lake build Test` from the
worktree root.

Read, in this order:
1. `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-port/docs/process/port-algorithm/plan.md` (agreed plan, revision 3). You are implementor A.
2. `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-port/docs/process/port-algorithm/plan-review-round1.md` and `plan-review-round2.md`: the reviewer
   probed the Lean 4.36 `Std` API and left working probes in
   `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-port/docs/process/port-algorithm/scratch/` (`OrdProbe.lean`, `Round2Probe.lean`, `ExceptProbe.lean`,
   `SimplifyProbe.lean`, `ApiProbe*.lean`, `modprobe/`). Use them.
3. The Haskell at `/Users/junaid/Documents/personal/git/simplex-worktrees/hs-fix/src/Linear/Simplex/` (`Types.hs`, `Util.hs`) and
   `/Users/junaid/Documents/personal/git/simplex-worktrees/hs-fix/test/Linear/Simplex/UtilSpec.hs`.

Work in two stages.

**Stage 1 = step 0 of the plan.** Everything B needs: the `Types.lean` edit,
all of `Util.lean`'s library code, `Test/Support.lean`, the two `#guard`s,
`Linear.lean`/`Test.lean`/`lakefile.toml`, and one-line placeholder modules
`Linear/Simplex/Solver/TwoPhase.lean` and `Test/TwoPhase.lean`. When both
builds pass, write `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-port/docs/process/port-algorithm/step0-report.md` (what exists, exact signatures, build
results, anything B must know) and **stop**. The orchestrator commits and
prompts you again.

**Stage 2.** The rest of A's tests (plan, "A's coverage") with their Haskell
provenance under `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-port/docs/process/port-algorithm/haskell-expected/`, then `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-port/docs/process/port-algorithm/report.md` as the plan's
"Report" section describes, and stop. In stage 2 do not change any signature
in `Util.lean` or `Types.lean`; if a test exposes a bug in stage 1 code, fix
it and say so prominently in the report (B is building on it).

Rules:
- Do not edit `Linear/Simplex/Spec.lean`. If the `Var := Nat` change breaks
  it, stop and report.
- No git writes (no commit, stash, checkout, reset). `git diff`/`status` are fine.
- Stay inside the plan's translation rules; where the plan fixes a definition
  body, use exactly that body.
- No `sorry`, `partial`, `unsafe`, `panic!`, `axiom`.
