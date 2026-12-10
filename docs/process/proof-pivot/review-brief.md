# Brief: review the pivot branch

You reviewed the plan; now review the implementation. Head commit of
`proof/pivot` in `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-pivot` against `proof/linear-expr`
(`git diff proof/linear-expr...HEAD -- Linear/`):
`Linear/Simplex/Proofs/Dict.lean` and `Pivot.lean`. Context: `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-pivot/docs/process/proof-pivot/plan.md`
(Revision 2 overrides), your two plan reviews, `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-pivot/docs/process/proof-pivot/report.md` (not proof).
Your scratch files predate the library's definitions and no longer compile
here; write new ones under `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-pivot/docs/process/proof-pivot/review-scratch/`.

The kernel has checked the proofs. Review what it cannot:
1. **Definitions.** `DictValue.value`, `Dict.Sat`, `Dict.WellFormed`,
   `Dict.extend`, `Dict.WellFormedKeys` are exactly as agreed. These are on
   the trusted reading path of every later theorem.
2. **Statements.** Every deliverable of the plan and your review is present
   and at least as strong as agreed; no hypothesis added. In particular
   `pivot_sat_iff`, `pivot_sat_iff_of_wellFormed`, `pivot_wellFormed`, the
   lookups on `pivot.updatedRows`, the six coefficient/constant lemmas, the
   `extend` lemmas, and the three "hypothesis is needed" counterexamples
   (are they really the negation of the statement without the hypothesis?).
   Restate each agreed statement in a scratch file and close it with the
   library theorem.
3. **No cheating.** No `sorry`/`axiom`/`native_decide`/`unsafe`; nothing
   edited outside the two new files and `Linear.lean`; axioms of a sample you
   choose.
4. **Usability for the next step.** The next branch proves, by induction on
   fuel, that `simplexPivot` keeps a dictionary feasible with the same
   solutions and that its two answers are true. Try the heart of it in a
   scratch file with this library plus `Proofs/LinearExpr.lean`: one loop
   step (entering variable from `minKey?` of the positive objective
   coefficients, leaving variable with a negative coefficient) preserves
   `WellFormed` and `Sat`, and keeps the other rows' constants non-negative
   given the ratio-test minimality as a hypothesis; and the optimality bound
   from "no positive objective coefficient" via `Dict.extend`. Report what
   was missing or awkward, with the exact lemma you would add.
5. **Quality**, briefly: organisation, names, docs, `simp` attributes, proof
   robustness.

Read-only apart from `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-pivot/docs/process/proof-pivot/review-scratch/`; no git writes. Write
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-pivot/docs/process/proof-pivot/review-round1.md`: first line `Reviewed commit: <git log -1 --format=%h>`,
verdict (`approve` / `changes needed`), numbered findings with severity,
evidence, exact proposed change. Do not invent findings. Then stop.
