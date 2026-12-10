# Brief: review a plan

You are the plan reviewer. Read `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-linear-expr/docs/process/proof-linear-expr/plan.md`: the first proof branch of a
verified Lean 4 port of a Haskell simplex solver. It plans a lemma library
about `evalLinear` (the meaning of a coefficient map, defined in
`Linear/Simplex/Spec.lean`) and the map helpers in `Linear/Simplex/Util.lean`.

Read, in this worktree (`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-linear-expr`): `Linear/Simplex/Spec.lean`,
`SpecSanity.lean`, `Util.lean`, and `Linear/Simplex/Solver/TwoPhase.lean`
(the solver the later proofs are about; 722 lines). Also
`docs/process/port-algorithm/review-round1.md` section 4 and
`docs/process/port-algorithm/review-scratch/Prove.lean`, where a reviewer
already proved sample lemmas about the helpers. Lean 4.36.0, no Mathlib;
`nix develop -c lake env lean <file>` from the worktree root; scratch files in
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-linear-expr/docs/process/proof-linear-expr/scratch/`.

Decide whether an implementor could carry the plan out and whether the result
is the library the later proofs need:

1. **Truth.** Is every statement in the plan true as written? Check the
   suspicious ones by proving or refuting them in a scratch file (for example
   the `insert` and `erase` formulas, the `map` forms with division, the
   `withoutKeys` splits, the update-of-assignment formula, `minimumBy`'s
   minimality hypotheses).
2. **Design.** Is the coefficient-function master lemma the right spine, and
   is the suggested proof route workable in core Lean 4.36 without Mathlib?
   Prove the master lemma, or enough of it to know, in a scratch file. If a
   different spine is clearly better, say which and show it.
3. **Coverage.** Go through `TwoPhase.lean` function by function and list
   every map operation whose effect on `evalLinear`, `coeff` or membership a
   soundness proof will need. Is each covered by the plan? Name what is
   missing (for example `splitVarInMap`/`shiftVarInMap` shapes, sums over a
   dictionary, `M.singleton` as `(∅).insert`, `keys`/`toList` facts,
   `minKey?` on a filtered map) and say whether it belongs here or in a later
   branch.
4. **Scope.** Anything that should be cut, or split into its own branch.
5. **Mathlib.** Is staying on core plus `Std` realistic for this branch?

Read-only apart from the scratch folder; no git writes.

Write `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-linear-expr/docs/process/proof-linear-expr/plan-review-round1.md`: verdict (`agree` / `changes needed`), then
numbered points with evidence (scratch file, file:line) and the exact change to
the plan you propose. Do not invent points. Then stop. The orchestrator answers
in `plan-response-round1.md` and prompts you again.
