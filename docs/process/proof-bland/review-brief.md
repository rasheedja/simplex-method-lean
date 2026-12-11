# Brief: review the termination branch

You reviewed the plan; now review the implementation. Head fd728b2 of
`proof/bland` in `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-bland` against `proof/sound`
(`git diff proof/sound...HEAD -- Linear/`): `Proofs/Bland.lean`,
`Proofs/SimplexPivotTermination.lean`, four lemmas in `Proofs/LinearExpr.lean`
and `Proofs/MapLemmas.lean`, two import lines. Context: `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-bland/docs/process/proof-bland/plan.md`
(Revision 2 overrides), your plan review, `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-bland/docs/process/proof-bland/report.md` and
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-bland/docs/process/proof-bland/stage-notes.md` (not proof). New scratch under `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-bland/docs/process/proof-bland/impl-review-scratch/`.

Review it as the thing a sceptical reader will check:
1. **The theorem.** `simplexPivot_terminates` in the library has the agreed
   statement; walk its kernel closure as you did for the scratch (three
   standard axioms only; no `sorry`, `native_decide`, local `axiom`/`opaque`;
   no instance, notation or attribute introduced). Same for
   `simplexPivot_terminates_of_varsBelow`.
2. **Faithful conversion.** The report says all 44 statements and all 6
   definition bodies are the scratch's, unchanged: check it by script against
   `scratch/Bland.lean`. Definitions marked as Revision 2 item 3 says; the
   corrected `basisCode` comment.
3. **No cheating.** Nothing edited in the spec files, the solver, `Test/`,
   `Proofs/Termination.lean`, `Proofs/Sound.lean` or any other proof file
   beyond the four named lemmas; a clean build of an exported copy; rerun your
   adversarial evaluation against the library (a sample is enough).
4. **Composition.** `impl-check/Compose.lean` gives no output; state
   `solve_correct : Correct solve` and the total solver's theorems from the
   library alone in a scratch file and report their axioms.
5. **Readability.** The module docs explain Bland's argument to a reader who
   knows the simplex method but not Lean: are they true and followable? Exact
   wording for anything false.
6. **The final branch.** Read
   `/Users/junaid/Documents/personal/git/simplex-worktrees/_orchestration/next-plans/proof-total-plan.md` (the orchestrator's plan
   for the last branch, built on your specification) and review it as a plan:
   anything wrong, missing, or better placed. Put this in a separate section
   "Review of the final-branch plan" with a verdict of its own
   (`agree` / `changes needed`).

Read-only apart from `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-bland/docs/process/proof-bland/impl-review-scratch/`; no git writes. Write
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-bland/docs/process/proof-bland/review-round1.md`: first line `Reviewed commit: <git log -1 --format=%h>`,
verdict (`approve` / `changes needed`), numbered findings with severity,
evidence, exact proposed change. Do not invent findings. Then stop.
