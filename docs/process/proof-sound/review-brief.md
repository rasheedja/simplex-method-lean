# Brief: review the soundness branch

You reviewed the plan; now review the implementation. Head 440ae9c of
`proof/sound` in `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-sound` against `proof/phase-one`
(`git diff proof/phase-one...HEAD -- Linear/`): `Proofs/PhaseTwo.lean`,
`Proofs/Sound.lean`, `Proofs/Termination.lean`, one lemma in
`Proofs/LinearExpr.lean`, three import lines. Context: `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-sound/docs/process/proof-sound/plan.md`
(Revision 2 overrides), your two plan reviews, `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-sound/docs/process/proof-sound/report.md` and
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-sound/docs/process/proof-sound/stage-notes.md` (not proof). Write new scratch under
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-sound/docs/process/proof-sound/impl-review-scratch/`.

This commit contains the project's soundness theorem, so review it as the
thing a sceptical reader will check:

1. **The theorem.** `solve_sound : ∀ fuel, Sound (solve fuel)` in the library:
   `Sound` is `Linear.Simplex.Sound` of `Linear/Simplex/Spec.lean` (unchanged
   since the spec review: `git diff spec-review -- Linear/Simplex/Spec.lean`
   must be empty apart from nothing), `solve` is the solver's own
   (`Linear/Simplex/Solver/TwoPhase.lean`, unchanged since the port review:
   compare with branch `port/two-phase`), no hypothesis. Walk the kernel
   closure as you did for the plan: only the three standard axioms, no local
   `axiom`/`opaque`, no `sorry`, no `native_decide`, and list every
   definition of the proof files that a reader of the statement would have to
   trust (there should be none beyond the spec's and the solver's).
   Same for `twoPhaseSimplex_error`, `terminates_of_simplexPivot`,
   `solve_correct_of_simplexPivot`.
2. **Statements.** Every deliverable of the plan with Revision 2 present and
   at least as strong as agreed (the widened `hkeys`, the rename, the split
   `twoPhaseSimplex_keys`); the six fields of `Sound` each have their named
   theorem; no new `def`/`structure`/`abbrev`/`instance`.
3. **No cheating.** Nothing edited in the spec files, the solver, `Test/` or
   any proof file other than the one lemma in `LinearExpr.lean`; a clean
   build of an exported copy of the commit; negative controls of your choice
   (for example: a deliberately wrong variant of one field's statement must
   fail to be closed by the library theorem).
4. **Readability of the result.** The module doc of `Sound.lean` is what the
   project's owner (not a Lean expert) will read: does it say plainly and
   truthfully what is proved and what is not (soundness for every fuel; no
   claim that an answer is given; termination conditional on one statement)?
   Propose exact wording where it does not.
5. **Composition with termination.** `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-bland/docs/process/proof-bland/scratch/Bland.lean`
   proves `simplexPivot_terminates` in scratch. In a scratch file here, put it
   together with the library's `solve_correct_of_simplexPivot` and state
   `theorem solve_correct : Correct solve`. Report whether it compiles and
   its axioms. (Another reviewer is checking `Bland.lean` itself.)
6. **Quality**, briefly.

Read-only apart from `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-sound/docs/process/proof-sound/impl-review-scratch/`; no git writes. Write
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-sound/docs/process/proof-sound/review-round1.md`: first line `Reviewed commit: <git log -1 --format=%h>`,
verdict (`approve` / `changes needed`), numbered findings with severity,
evidence, exact proposed change. Do not invent findings. Then stop.
