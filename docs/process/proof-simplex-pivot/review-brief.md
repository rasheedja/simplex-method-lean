# Brief: review the simplexPivot branch

You reviewed the plan; now review the implementation. Head commit of
`proof/simplex-pivot` in `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplex-pivot` against `proof/pivot`
(`git diff proof/pivot...HEAD -- Linear/`): `Proofs/Feasible.lean`,
`Proofs/SimplexPivot.lean`, and three library lemmas. Context: `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplex-pivot/docs/process/proof-simplex-pivot/plan.md`
(Revision 2 overrides), your two plan reviews, `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplex-pivot/docs/process/proof-simplex-pivot/report.md` (not proof).
Your scratch files no longer compile here; write new ones under
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplex-pivot/docs/process/proof-simplex-pivot/review-scratch/`.

The kernel has checked the proofs. Review what it cannot:
1. **Definitions.** `Dict.Feasible` and `Dict.FeasiblePoint` exactly as
   agreed (they are on the trusted reading path of later theorems).
2. **Statements.** Every deliverable present and at least as strong as agreed,
   no hypothesis added: `mem_ratios`, the two ratio-test theorems with the
   tie-break, `pivot_feasible`, `pivot_feasible_of_constant_eq_zero`, the
   step, the loop theorems, `simplexPivot_optimal`, `simplexPivot_unbounded`,
   `simplexPivot_error`, the five certificate lemmas, the library additions.
   Restate each agreed statement in a scratch file and close it with the
   library theorem.
3. **No cheating.** No `sorry`/`axiom`/`native_decide`/`unsafe`; nothing
   edited outside the two new files, the three named library lemmas and
   `Linear.lean`; axioms of a sample you choose.
4. **Usability for the phase branches.** Sketch, in a scratch file, the two
   consumers: (a) phase one's verdict from the result's objective constant,
   assuming as a hypothesis that at every solution of the start dictionary
   `z` equals minus the sum of the artificial variables (infeasible when the
   optimum is negative; feasible when zero; the positive case and the
   "unbounded" answer impossible); (b) phase two's optimal answer, assuming as
   a hypothesis that at every solution `z` equals the signed objective's
   value. Report what is missing or awkward, with exact statements, and say
   which belong in this branch.
5. **Quality**, briefly.

Read-only apart from `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplex-pivot/docs/process/proof-simplex-pivot/review-scratch/`; no git writes. Write
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplex-pivot/docs/process/proof-simplex-pivot/review-round1.md`: first line `Reviewed commit: <git log -1 --format=%h>`,
verdict (`approve` / `changes needed`), numbered findings with severity,
evidence, exact proposed change. Do not invent findings. Then stop.
