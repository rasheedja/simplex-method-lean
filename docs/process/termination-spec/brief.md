# Brief: confirm the applied spec changes, then review the termination spec

Two tasks, in this order. Same worktree (`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-spec-review`), same rules as before
(scratch only under `docs/process/`, no git writes, evidence beats argument).

## Task 1: confirm the applied changes

The five findings of your round 1 were all accepted
(`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-spec-review/docs/process/spec-review/response-round1.md`) and applied in commit 9093a20
(`git show 9093a20 -- Linear/`; implementor's report `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-spec-review/docs/process/spec-review/impl-report.md`).
Check that `Spec.lean` changed only as agreed and that `SpecSanity.lean` is
what you intended. Write `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-spec-review/docs/process/spec-review/review-round2.md`: first line
`Reviewed commit: 9093a20`, verdict (`agree` / `changes needed`), anything
wrong. Keep it short.

## Task 2: review the termination spec

The owner asked for a second specification, for termination, reviewed in the
same way. I wrote `Linear/Simplex/SpecTermination.lean` (uncommitted in the
worktree; `Linear.lean` imports it; it builds). It defines `FueledSolver`,
`Terminates`, `FuelMonotone` and `Correct`, in terms of `Spec.lean` only.

The port it will be proved about is on branch `port/two-phase`, worktree
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-two-phase`: `Linear/Simplex/Solver/TwoPhase.lean` ends with
`solve (fuel : Nat) : Solver`, built from
`twoPhaseSimplex fuel ... : Except SolverError SimplexResult` with
`.toOption`. Fuel is per `simplexPivot` call (each descent gets the full
amount; `0` throws `.outOfFuel` on entry). `SolverError` is
`outOfFuel | impossible message`. The pivoting rule is Bland's (least-index
entering variable, least-index leaving variable among minimum-ratio ties),
over exact rationals.

Review it as you reviewed `Spec.lean`:
1. **Too weak.** Can a solver that a user would not call terminating satisfy
   `Correct`? In particular: is `∃ fuel` enough, or should the spec demand a
   bound a caller can compute (and if so, stated how, without dragging the
   algorithm into the spec)? Does `Correct` pin down a unique answer per
   problem (it should follow from monotonicity; prove it or refute it)?
   Should "impossible states are never reached" be its own statement, given
   that with too little fuel the two kinds of `none` are indistinguishable in
   these terms?
2. **Too strong.** Is there any input on which the real algorithm (Haskell
   `twoPhaseSimplex`, Bland's rule) does not terminate or hits an `error`
   call, which would make `Terminates` unprovable? Your fuzzer reached no
   `error` in 8.5 million cases; is there a structural reason one could be
   reachable? Is `FuelMonotone` true of the port as written (read
   `simplexPivot` and how fuel is passed)?
3. **Says something other than intended**, quantifier order especially
   (fuel may depend on the problem; should it be allowed to?).
4. **Design.** Is `Correct` the right top-level statement? Would a total
   function (no fuel) with `Sound` be a better final theorem, with this as a
   stepping stone? Should `sound` live in `Correct` at all?
5. **Provability.** What will the proof of `Terminates` need (Bland's
   anti-cycling argument, finiteness of bases, the unreachability of each
   `.impossible` site)? Anything in the statement that makes that needlessly
   hard?

As before, a file of machine-checked facts is welcome
(`docs/process/termination-spec/scratch/`): for example that `Correct`
implies a unique answer, that a solver ignoring its fuel and never answering is
rejected, and that a trivially wrong "terminating" solver is rejected by
`sound`.

Write `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-spec-review/docs/process/termination-spec/review-round1.md`: first line `Reviewed commit: <git log -1 --format=%h> plus uncommitted SpecTermination.lean`,
verdict, numbered findings with severity, evidence and exact proposed Lean.
"It is right as it stands" is an acceptable verdict. Then stop.
