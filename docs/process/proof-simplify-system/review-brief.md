# Brief: review the simplifySystem branch

You reviewed the plan; now review the implementation. Head commit of
`proof/simplify-system` in `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplify` against `proof/pivot`
(`git diff proof/pivot...HEAD -- Linear/`): `Proofs/SimplifySystem.lean` and
one lemma in `Proofs/MapLemmas.lean`. Context: `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplify/docs/process/proof-simplify-system/plan.md` (Revision 2
overrides), your two plan reviews, `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplify/docs/process/proof-simplify-system/report.md` (not proof). Your scratch
`Prove.lean` may no longer compile here; write new files under
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplify/docs/process/proof-simplify-system/review-scratch/`.

The kernel has checked the proofs. Review what it cannot:
1. **Statements.** Items 1 to 6 and the corollaries present and at least as
   strong as agreed, no hypothesis added; `c.lhs = c'.lhs` is equality of
   maps; the filter of item 5 is the term `runPhaseOne` uses (redo your `rw`
   test against the library theorem). The report says
   `evalLinear_eq_of_constraintKey_eq` became two lemmas: check they give the
   agreed fact. Restate each agreed statement in a scratch file and close it
   with the library theorem.
2. **No cheating.** No `sorry`/`axiom`/`native_decide`/`unsafe`; nothing
   edited outside the new file, the one lemma in `MapLemmas.lean` (header
   list untouched) and `Linear.lean`; axioms of a sample you choose.
3. **Usability.** In a scratch file, take
   `findFeasibleSolutionReserving fuel reserved cs = .ok r` apart with
   `Proofs/ExceptLemmas.lean` and use items 4 and 5 in its two branches, as
   the phase-one proof will. Report what is missing or awkward, with exact
   statements.
4. **Quality**, briefly: are `SummaryOf`, `SummariesInv` and
   `RelationKind.Rel` (definitions that only serve this file's proofs)
   clearly marked as internal; names, docs, robustness.

Read-only apart from `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplify/docs/process/proof-simplify-system/review-scratch/`; no git writes. Write
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplify/docs/process/proof-simplify-system/review-round1.md`: first line `Reviewed commit: <git log -1 --format=%h>`,
verdict (`approve` / `changes needed`), numbered findings with severity,
evidence, exact proposed change. Do not invent findings. Then stop.
