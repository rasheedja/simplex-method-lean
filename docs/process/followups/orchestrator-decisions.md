# Orchestrator decisions on the planner's questions

Taken as defaults so the work can proceed; each is reported to the owner, who can overrule.

1. **Exception text of change 3:** static, with the clashing ids in the `LevelError` log line,
   as the plan has it.
2. **A key with coefficient 0 is rejected**, as planned: it is the simple rule, the one the
   proofs use, and what "mentions" means in the specification.
3. **The stronger phase-two theorems are in the mirror branch** (`optimizeFeasibleSystem_optimal`
   and `_unbounded` lose `hkeys`).
4. **Changes 2 and 3 are marked breaking** (`fix(simplex)!:` with a `BREAKING CHANGE` footer);
   the package version is not changed.
5. **The Lean README** names the mirrored Haskell commit of each stage as the plan words it.
6. **Two additions to the plan** (the planner noticed both and did not plan them):
   - **Change 1 also covers the neighbouring branch.** In `runPhaseOne`, "Objective RHS is
     positive after pivoting" is `unless (row.constant < 0) $ do … error errMsg` followed by
     more statements. By the planner's finding for change 3, in a lazy monad such as
     `NoLoggingT Identity` an `error` in that position is skipped. Rewrite it so that the branch
     ends in its `error` (an `if`/guard whose impossible branch is the `error`), with the log
     line kept. No behaviour changes on reachable paths, and the Lean, which already throws
     there, does not change. The Haskell branch for change 1 is then "the impossible branches of
     phase one fail in every monad".
   - **The Haskell README's `MonadIO`** is removed from the `twoPhaseSimplex` signature under
     "Solving" too, in the README edit of change 3.

No commit in either repository carries a co-author trailer.
