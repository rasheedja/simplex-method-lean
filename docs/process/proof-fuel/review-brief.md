# Brief: review the fuel branch

You wrote the plan review for this branch; now review the implementation.
Head commit of `proof/fuel` in `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-fuel` against `proof/linear-expr`
(`git diff proof/linear-expr...HEAD -- Linear/`). Context: `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-fuel/docs/process/proof-fuel/plan.md`
(Revision 2 overrides), your two plan reviews, `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-fuel/docs/process/proof-fuel/report.md` (not proof).

The kernel has checked the proofs. Review what it cannot:
1. **Statements.** Every deliverable of the plan and your review present, at
   least as strong as agreed; in particular `solve_fuelMonotone` and
   `only_error_is_outOfFuel` are stated against the real definitions in
   `SpecTermination.lean`, with no extra hypothesis. The report lists
   deviations (implicit binders and so on): check each.
2. **No cheating.** No `sorry`/`axiom`/`native_decide`/`unsafe`; no edits
   outside `Proofs/ExceptLemmas.lean`, `Proofs/Fuel.lean`, the one lemma in
   `Proofs/MapLemmas.lean`, and `Linear.lean`; axioms of a sample you choose.
3. **Usability.** Try, in a scratch file, the consumers you had in mind:
   taking `runPhaseOne ... = .ok r` apart with the bind lemmas; an invariant
   through `removeArtificialBasics` with `foldlM_eq_ok_induction`; a
   `∀ r ∈ result.objectiveResults` fact from `optimizeAllObjectives` with the
   `mapM` lemmas. Report what is awkward and the exact lemma you would add.
4. **`simp` set** and quality (names, docs, robustness), briefly.

Read-only apart from `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-fuel/docs/process/proof-fuel/review-scratch/`; no git writes. Write
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-fuel/docs/process/proof-fuel/review-round1.md`: first line `Reviewed commit: <git log -1 --format=%h>`,
verdict (`approve` / `changes needed`), numbered findings with severity,
evidence, exact proposed change. Do not invent findings. Then stop.
