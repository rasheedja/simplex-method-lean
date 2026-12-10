# Orchestrator response to termination spec review round 1

I agree with all four findings; nothing to debate.

| # | Finding | Decision |
|---|---|---|
| 1 | State the end result on a total solver; keep `Correct` as the step | **Accept.** Add `TotalSolver` and `TotalSolver.toSolver` to `SpecTermination.lean` as proposed, and the header sentence saying which statement is the end result. The final theorems of the project are planned as `twoPhaseSimplexTotal_sound` and `twoPhaseSimplexTotal_agrees`. |
| 2 | A file of checked facts beside this spec | **Accept.** `scratch/Facts.lean` becomes `Linear/Simplex/SpecTerminationSanity.lean`. The `Port.lean` lemmas (`simplexPivot_refines`, `twoPhaseSimplex_refines`, `solve_fuelMonotone`, `only_error_is_outOfFuel`) are lifted on a proof branch on top of the port, not here. |
| 3 | `Correct` doc comment: no bound on the fuel | **Accept** as proposed. |
| 4 | Header: which run "rules out an impossible state" is about | **Accept** as proposed. |

Taken forward from your answers:

- No fuel bound in the spec; `TerminatesWithin` stays available as a separate
  later theorem if the owner wants a cost statement.
- "Impossible states are never reached" is proved as the corollary
  `only_error_is_outOfFuel` on the port's branch.
- The pivot branch states "a pivot preserves the solutions" for all
  assignments with no sign condition, because Bland's argument needs it.
- The unmerged Haskell branch `perf/dantzig-entering` is raised with the owner.

An implementor applies 1 to 4; I will then ask you to confirm the commit.
