# Plan review, round 2: `proof/pivot`

**Verdict: agree.**

Revision 2 takes every point of round 1 as proposed, and I have no objection
to the two choices of the orchestrator.

## What I checked

- **Revision 2 against round 1.** Items 1 to 9 and 11 are points 1 to 7, 9,
  10 and 12 with the statements unchanged. Nothing of round 1 is missing or
  weakened. Item 4 keeps the main theorem of `plan.md:72-75` and adds the
  `WellFormed` forms beside it, which is what point 4 asked.
- **The extra lemmas (item 10).** All five are proved in `scratch/Pivot.lean`
  and none needs a hypothesis that this branch does not have. Taking them now
  is fine.
- **The error-message lemmas (item 11).** Kept; point 12 was optional and I
  did not know of the fuel branch's use for them.
- **The base.** `proof/pivot` is at `1d1d262`, the tip of `proof/linear-expr`,
  with a clean tree.
- **The scratch files on the new base.** The implementor starts from
  `scratch/Pivot.lean`, which I wrote against a7cfde0, so I compiled it
  against `1d1d262`: no errors, no warnings, the same 12 axiom lines.
  `CallSites.lean` gives the same two summaries (`mismatches := 0`,
  `violations := []`). I ran both in an exported copy of `1d1d262` outside
  the worktree, so as not to build under the implementor.

## Two notes, neither needs a plan change

1. **Where the extra lemmas go.** Revision 2 does not say, and the brief asks
   that `Dict.lean` not depend on `pivot`. The proofs allow this split:
   - `Dict.lean`: `Dict.WellFormedKeys` and that it implies `WellFormed`;
     `Dict.extend_single_of_getElem?_eq_some`; `Dict.extend_eq_of_sat_iff`;
     `Dict.row_eq_of_sat_iff`.
   - `Pivot.lean`: `mem_pivotEnteringRow`, `mem_substitute`,
     `pivot_wellFormedKeys` (which uses the two before it), `pivot_constant`.

2. **The rebase was in flux when I started this round.** My first
   `git status` showed an interactive rebase stopped on conflicts in
   `Linear.lean`, `Util.lean`, `Solver/TwoPhase.lean` and the two test files.
   A minute later it had been aborted, and the branch was then reset to
   `proof/linear-expr`. That end state is right: `proof/pivot` had no commits
   of its own, only old copies of commits that `proof/linear-expr` has since
   rewritten. I mention it in case the implementor read or built the tree
   during that window. I made no git writes.
