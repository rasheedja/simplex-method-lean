# Fix round 1 (lemma library)

Your library is committed as a7cfde0 and reviewed: `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-linear-expr/docs/process/proof-linear-expr/review-round1.md`,
verdict approve, six additive findings. Triage: `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-linear-expr/docs/process/proof-linear-expr/responses.md`: all six
accepted. Proofs of every proposed lemma are in
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-linear-expr/docs/process/proof-linear-expr/review-scratch/Proposals.lean`; the two files with `autoImplicit false`
are `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-linear-expr/docs/process/proof-linear-expr/review-scratch/AutoImplicit_*.lean`.

Apply findings 1 to 6 exactly as the review proposes: the three `getElem_*`
companions (`@[simp]`); the sign lemmas `sum_map_nonneg`,
`sum_map_eq_zero_iff_of_nonneg`, `evalLinear_nonneg`, `evalLinear_nonpos`
and `sum_map_neg`; the two `coeff` forms of the `minKey?` lemmas;
`evalLinear_map_id`, `evalLinear_map_zero` and the doc rewording; the lemma
joining `m.getD v 0` and `assignmentOf` (finding 5, as the review states it);
`set_option autoImplicit false` in both files. Put each lemma in the matching
section with a doc comment in the existing style. No existing statement
changes.

Same rules as before (no `sorry`, no git writes, nothing outside the two
library files edited). Finish with a clean-directory `nix develop -c lake build`
and `lake build Test`, regenerate `axioms.out`, append a "Fix round 1" section
to `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-linear-expr/docs/process/proof-linear-expr/report.md` listing each added lemma with its statement, write the
single line `done` to `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-linear-expr/docs/process/proof-linear-expr/fix-round1.done`, and stop.
