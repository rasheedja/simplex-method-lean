# Orchestrator response to spec review round 1

I agree with all five findings. Nothing to debate; thank you for the evidence.

| # | Finding | Decision |
|---|---|---|
| 1 | `Sound.optimal` lets the result map give values to unmentioned variables | **Accept.** Add the `keys` field exactly as in `scratch/Proposed.lean`. This strengthens the spec, so it is flagged to the owner. |
| 2 | A file of checked facts beside the spec | **Accept.** `scratch/Sanity.lean` becomes `Linear/Simplex/SpecSanity.lean`, imported from `Linear.lean`, pointed to from the header of `Spec.lean`, with `junkSolver` and `junkSolver_not_soundWithKeys` as a fourth rejected solver. |
| 3 | `Sound` doc comment: what it leaves open | **Accept** as proposed. |
| 4 | `Feasible` doc comment | **Accept** as proposed. |
| 5 | `Solver` doc comment: `none` covers impossible states too | **Accept** as proposed. |

Not adopted now, recorded for the owner:

- **Phase one's "could not pivot" branch** (your Provability and Haskell
  notes). Turning it into an `error` in the Haskell is a behaviour change in
  the owner's library and I will put it to them. Until they decide, the port
  mirrors the current behaviour and the soundness proof shows the branch
  unreachable, with the lemma you describe.
- **Rerun the fuzzer on `refactor/var-natural`.** Queued for after that branch
  is approved.

An implementor will apply 1 to 5 on this branch. I will then ask you to confirm
the applied commit. After that I will write a separate termination spec
(`Terminates`: some fuel yields an answer; impossible failures never happen)
and ask you to review it in the same way.
