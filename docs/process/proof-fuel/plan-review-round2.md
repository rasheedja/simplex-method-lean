# Plan review, round 2: `proof/fuel`

**Verdict: agree.**

Revision 2 takes all eight points of round 1 as stated, and its seven items
match the review's statements. The three choices are fine:

1. `mapAccumLM_eq_ok_of_forall` in `MapLemmas.lean`: confirmed. Its proof in
   `scratch/PlanReview.lean` uses only `mapAccumLM_cons_eq_ok`, which is
   already in that file, so `MapLemmas.lean` needs no new import. It may be
   restated with that section's universe variables (`ε σ α β` each in its own
   universe) instead of the scratch's `Type v` for all three; that is a
   generalisation, not a deviation.
2. `exists_of_mapM_eq_error` kept: no objection.
3. `twoPhaseSimplex_ok_unique` taken: no objection.

One note for the report, not a change to the plan: `MapLemmas.lean` belongs to
`proof/linear-expr`, so the new lemma there should appear in this branch's
`axioms.out` and in the report's "what is new" list like the others.

Nothing new was compiled this round; the evidence is round 1's
`scratch/PlanReview.lean` (exit 0, no warnings).
