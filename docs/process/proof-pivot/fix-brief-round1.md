# Fix round 1 (pivot branch)

Your work is committed as 478a784 and reviewed: `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-pivot/docs/process/proof-pivot/review-round1.md`,
verdict approve, four additive findings. Triage `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-pivot/docs/process/proof-pivot/responses.md`: all four
accepted. Proofs of the proposed lemmas are in
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-pivot/docs/process/proof-pivot/review-scratch/Proposals.lean`.

Apply findings 1 to 4 exactly as the review proposes:
1. Add `DictValue.value_le_constant` and `DictValue.constant_le_value` to
   `Dict.lean` after `DictValue.value_single`.
2. Move `mem_of_getElem?_eq_some` and `not_mem_of_getElem?_eq_none` to
   `Proofs/MapLemmas.lean`, generalised to any `α β cmp` with
   `[TransCmp cmp]`, in the matching section with doc comments; use the
   first at the inline proof in `Proofs/LinearExpr.lean` the review names.
   Call sites should not need to change.
3. Make the named arguments implicit in the four lemmas; update the uses.
4. Reword the `@[simp]` note in `Pivot.lean` as the review gives it.

No existing statement changes meaning. Same rules as before (no `sorry`, no
git writes; only `Dict.lean`, `Pivot.lean`, `MapLemmas.lean`,
`LinearExpr.lean` edited). Finish with a clean-directory
`nix develop -c lake build` and `lake build Test`, regenerate `axioms.out`,
append a "Fix round 1" section to `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-pivot/docs/process/proof-pivot/report.md`, write the single line
`done` to `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-pivot/docs/process/proof-pivot/fix-round1.done`, and stop.
