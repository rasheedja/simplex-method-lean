# Orchestrator decisions on the planner's questions (change 4)

Defaults so the work can proceed; each is reported to the owner, who can overrule.

1. **The edits to `SpecSanity.lean` and `SpecTerminationSanity.lean` are made.** The owner asked
   for the two fields "and all the other refactoring required"; twelve constructions of a
   `SimplexResult` gain `, [], ∅`, with no proof and no meaning changed. `Spec.lean` and
   `SpecTermination.lean` stay byte for byte unchanged. Reported to the owner prominently.
2. **`Spec.lean`'s doc comment is not touched.**
3. **No library function for the recipe on this branch**: README with the check, as the owner
   decided. The measured risk (a further objective with a variable the problem never had can be
   answered wrongly without an error when its id is a fresh shift or split id) is put to the
   owner as a possible later change.
4. **The test that pins the wrong answer is dropped.** A test suite should not assert a result
   the README calls wrong. The other two tests for a variable the problem never had stay. The
   suite is then 376 examples.
5. **The Lean theorems are in the mirror branch** (`Proofs/FurtherObjective.lean`), as two
   commits if the `core` state builds clean on the real base, otherwise one.

No commit carries a co-author trailer or mentions a tool.

## On plan review round 1

Points 1 to 8: **accepted as proposed** (point 1 with the replacement test, so the count stays
377; point 7: two Lean commits).

Point 8c and the note after it: this change's records are committed in the Lean repository under
`docs/process/transforms-in-result/` (plan, planner report, these decisions, the plan reviews,
the implementation reports and reviews, and `AxiomsFurther.lean` with its output). The README
sentence about the axioms stays and points there.

Point 9: **accepted.** The README's function carries the check and calls `error` for an objective
with a variable outside `originalVars`. It is README text, not a library function, so the owner's
decision (fields on the result, callers may write their own) stands; the README says what happens
without the check. Reported to the owner.

Branch names: Haskell `feat/transforms-in-result`, Lean `mirror/transforms-in-result`.

## After the planner's response

- The README function's check stays on keys (the hypothesis of the Lean theorems). The owner was
  told that a check on nonzero coefficients is a one-line alternative.
- Added on the owner's question: the README says how to declare a variable in the first call, and
  one test pins it.

## On plan review round 2 (verdict: agree)

- N1: accepted, first form. The orchestrator commits the records it has (plan, planner report,
  decisions, plan reviews and response) under `docs/process/transforms-in-result/` on the Lean
  branch before the mirror commit.
- N2: accepted as proposed.
