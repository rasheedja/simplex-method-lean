# Brief: review the port of `TwoPhase`

You are the reviewer. Review branch `port/two-phase` in worktree
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-two-phase` against `port/algorithm`
(`git diff port/algorithm...HEAD`): `Linear/Simplex/Solver/TwoPhase.lean`
(722 lines, the port) and `Test/TwoPhase.lean` (generated guards), plus
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-two-phase/docs/process/port-two-phase/haskell-expected/`.

Context: `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-two-phase/docs/process/port-algorithm/plan.md` (agreed plan, revision 3; implementor B's part),
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-two-phase/docs/process/port-two-phase/report.md` (B's report; not proof), `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-two-phase/docs/process/port-algorithm/review-round1.md` (the review of
the `Util` half, as a model of the evidence wanted). Haskell source of truth:
`/Users/junaid/Documents/personal/git/simplex-worktrees/hs-fix/src/Linear/Simplex/Solver/TwoPhase.hs` (`src` at 7e29aee). Later
branches prove soundness (`Linear/Simplex/Spec.lean`) and termination about
exactly this code, so a silent difference from the Haskell here would be
proved "correct" later and nobody would notice.

Decide:
1. **Fidelity, by reading.** Every Lean definition against its Haskell
   original, line by line: same checks in the same order, same fold
   directions, same argument orders, same treatment of zero coefficients and
   missing keys, same ids allocated. Table of every difference, however small.
   Pay particular attention to: `runPhaseOne` (id allocation, which constraint
   list each quantity is computed from, where `removeArtificialBasics` is
   bound), `systemWithArtificialVars`, `createArtificialObjectiveRow`,
   `phase2ObjectiveRow` (`foldr` order and `insertWith`/`unionWith` operand
   order), `displayResults`, `preprocess`/`generateTransform` (`foldr` and
   fresh id order), `getTransform`, `unapplyTransformsToVarMap` (`foldl`),
   `ratioTest`, `pivot`.
2. **Fidelity, by running.** Try hard to find an input where the Lean and the
   Haskell give different whole results. B reports 600 random systems agree
   (`haskell-expected/random.ghci`, README there). Do your own, larger and
   nastier: more variables and constraints, sparse ids and id 0, zero
   coefficients, empty left-hand sides, constant constraints, duplicate and
   opposite constraints (`simplifySystem` paths), every domain shape including
   empty and coincident bounds, degenerate and cycling-prone LPs, unbounded
   and infeasible cases, several objectives, and direct calls of the exported
   lower-level functions. Compare canonical printed output of both sides, as
   the `Util` review did. Tens of thousands of cases if time allows.
3. **Plan conformance.** Rules 1 to 11, the fixed shapes, no banned
   constructs. B's ten departures (report, "Departures"): accept or reject
   each with a reason. The orchestrator's view: 1 (value bindings as `let`) is
   acceptable unless you see a proof problem; 3 (`List.sum` right fold) is
   fine over exact rationals.
4. **Tests.** Is the generated file trustworthy: does the generator copy
   expected values faithfully from the recorded Haskell output, do the
   recorded outputs reproduce when the scripts are rerun, is coverage per the
   plan's list complete? B's open point 2: three `error` sites could be pinned
   with provenance (the Haskell exception text). The orchestrator intends to
   ask for those; say if you disagree.
5. **Provability.** Try to state and prove, in a scratch file, two or three
   small facts that the soundness proofs will need early, to see whether the
   definitions unfold cleanly. Suggested: `simplexPivot 0 _ _` is
   `.error .outOfFuel`; if `pivot l e d = .ok d'` then `d'` has key `e` and
   not `l`; `simplexPivot` returning `.ok d'` implies the objective row of
   `d'` has no positive coefficient. Report what was easy and what fought
   back, and any equally faithful reshaping that would help.

Rules: read-only apart from `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-two-phase/docs/process/port-two-phase/review-scratch/`; no edits to tracked files;
no git writes; do not modify `hs-fix`. Build with
`nix develop -c lake env lean <file>` from the worktree root; Haskell through
`nix develop -c cabal repl -v0 lib:simplex-method < script.ghci` from `hs-fix`.

Write `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-two-phase/docs/process/port-two-phase/review-round1.md`: first line `Reviewed commit: <git log -1 --format=%h>`,
verdict (`approve` / `changes needed`), numbered findings with severity
(must-fix / should-fix / nit), location, evidence, expected behaviour. Do not
invent findings. Then stop.
