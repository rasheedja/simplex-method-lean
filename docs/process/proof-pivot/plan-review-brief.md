# Brief: review a plan

You are the plan reviewer. Read `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-pivot/docs/process/proof-pivot/plan.md`: the second proof branch of a
verified Lean 4 port of a Haskell simplex solver. It defines what a dictionary
means (`Dict.Sat`, `Dict.WellFormed`, `Dict.extend`) and plans the proof
that `pivot` preserves the solutions.

Read, in this worktree (`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-pivot`): `Linear/Simplex/Solver/TwoPhase.lean`
(start with `pivot` and its helpers, then `simplexPivot`, `removeBasic`,
`runPhaseOne`, `optimizeFeasibleSystem`, which are the callers the later
proofs are about), `Linear/Simplex/Proofs/LinearExpr.lean` and
`MapLemmas.lean` (the lemma library this branch builds on; a fix round is
adding sign lemmas and a few lookup companions, listed in
`docs/process/proof-linear-expr/review-round1.md`), `Linear/Simplex/Spec.lean`.
Also `docs/process/proof-linear-expr/review-scratch/Consumers.lean`, where a
reviewer already proved the row-value facts for `pivotEnteringRow` and
`substitute`. Lean 4.36.0, no Mathlib; `nix develop -c lake env lean <file>`
from the worktree root; scratch files in `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-pivot/docs/process/proof-pivot/scratch/`.

What comes after this branch, so you can judge whether these definitions are
the right foundation: (i) `simplexPivot` returns a dictionary with the same
solutions, and "no positive objective coefficient" gives optimality while a
failed ratio test gives unboundedness along a ray; (ii) phase one and phase
two soundness against `Spec.Sound`; (iii) termination by Bland's rule, whose
argument evaluates the dictionary equations at points that are not feasible
and compares two dictionaries of the same run.

Decide:
1. **Truth.** Is every statement true as written, and is each hypothesis of
   the main theorem (`hc0`, `hl`, `he`) necessary and sufficient? Prove the
   main theorem, or enough of it to know, in a scratch file; give the
   counterexamples for dropping each hypothesis. Is the lookup statement of
   item 2 right when `l = e` or when `e` is already basic?
2. **Definitions.** These will appear in the statements of the main soundness
   and termination theorems' supporting lemmas for the rest of the project.
   Are `Sat`, `WellFormed`, `value`, `extend` the right ones? Consider:
   coefficient-based vs key-based `WellFormed`; whether `WellFormed` should
   also record anything else the callers maintain; whether `extend` is the
   right way to say "the non-basic variables are free" for the ray argument
   and for Bland; whether the callers' actual dictionaries satisfy
   `WellFormed` (check the initial dictionaries built by
   `tableauInDictionaryForm` in `runPhaseOne`, the inserted objective rows in
   phase one and phase two, and `removeBasic`'s pivots: is `he : e ∉ d` true
   at every call site of `pivot`, and `hc0`?).
3. **Coverage.** What else about `pivot` will the next three steps need that
   belongs on this branch (for example: the row of the objective variable
   after a pivot; how a row's constant changes, for the feasibility and
   objective-increase arguments; what the pivot does to the coefficient of
   the leaving variable in the objective row, for Bland)? Name each with a
   proposed statement and say whether it belongs here or later.
4. **Scope.** Anything to cut or split.

Read-only apart from the scratch folder; no git writes.

Write `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-pivot/docs/process/proof-pivot/plan-review-round1.md`: verdict (`agree` / `changes needed`), then
numbered points with evidence (scratch file, file:line) and the exact change
to the plan you propose. Do not invent points. Then stop. The orchestrator
answers in `plan-response-round1.md` and prompts you again.
