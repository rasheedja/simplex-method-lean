# Brief: review the linear-expression lemma library

You are the reviewer. Review the head commit of `proof/linear-expr` in
worktree `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-linear-expr` against `port/two-phase`
(`git diff port/two-phase...HEAD -- Linear/`):
`Linear/Simplex/Proofs/MapLemmas.lean` and `Linear/Simplex/Proofs/LinearExpr.lean`.

Context: `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-linear-expr/docs/process/proof-linear-expr/plan.md` (agreed plan; "Revision 2" at the end overrides),
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-linear-expr/docs/process/proof-linear-expr/plan-review-round1.md` (exact agreed statements), `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-linear-expr/docs/process/proof-linear-expr/report.md`
(implementor's report, not proof). The Lean kernel has checked the proofs, so
do not re-check them. Review what the kernel cannot:

1. **Statements.** For every deliverable of the plan and review, is the
   theorem present and does it say what was agreed, at least as strongly? The
   report lists renames and "equivalent forms"; verify each really is
   equivalent or stronger (state the equivalence in a scratch file where it is
   not obvious). Anything silently weakened, or with a hypothesis that makes
   it vacuous or unusable (for example an unsatisfiable or over-strong
   precondition)?
2. **No cheating.** No `sorry`, `axiom`, `native_decide`, `unsafe`; no edits
   to `Spec.lean`, `SpecSanity.lean`, `Types.lean`, `Solver/TwoPhase.lean`,
   `Test/`; `#print axioms` clean for a sample you choose yourself.
3. **Usability, the main question.** These lemmas exist for the proofs about
   `Linear/Simplex/Solver/TwoPhase.lean`. Take the hardest consumers and try
   them in a scratch file using only this library (no unfolding of
   `evalLinear`, `foldl`, `toList` or a `Util` stand-in):
   (a) for `pivot.substitute` and `pivot.pivotEnteringRow`, the value of the
   new row's expression in terms of the old rows';
   (b) `evalLinear (shiftVarInMap ...)` and `evalLinear (splitVarInMap ...)`;
   (c) `phase2ObjectiveRow` via `foldr_eq_add_evalLinear`;
   (d) the optimality condition from `minKey?_filter_eq_none`.
   Report what went through, what was missing or awkward, and the exact lemma
   you would add or restate.
4. **`simp` set.** Are the `@[simp]` choices safe (no loops, no lemma that
   rewrites away something later proofs need to see, confluent enough)? Try
   `simp` on a few goals mixing these lemmas.
5. **Quality.** Organisation, names, doc comments, proof robustness (bare
   `simp` or `grind` calls likely to break on a toolchain bump), build time
   of the two files.

Rules: read-only apart from `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-linear-expr/docs/process/proof-linear-expr/review-scratch/`; no edits to tracked files;
no git writes. `nix develop -c lake env lean <file>` from the worktree root.

Write `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-linear-expr/docs/process/proof-linear-expr/review-round1.md`: first line `Reviewed commit: <git log -1 --format=%h>`,
verdict (`approve` / `changes needed`), numbered findings with severity
(must-fix / should-fix / nit), location, evidence, the exact change proposed.
Do not invent findings. Then stop.
