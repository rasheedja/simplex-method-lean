# Plan review, round 2: `proof/phase-one`

**Verdict: agree.**

Revision 2 of `plan.md` carries every change of round 1: the stronger
`phaseOneFinish_error` and `exists_dict_findFeasibleSolutionReserving_ok`
(item 3), the seven commits with `PhaseOneRows.lean` (item 4), the shared-file
rules (item 5), the base, the rename, the internal marking, the universes, and
the pointer to R2 to R4 for phase two. Nothing was changed on the way in.
Keeping the `objective_mem_iff` theorems is fine.

Two things were done differently from what I wrote, and both are acceptable:

- `phaseOneStart_eq_ok` is not pasted; item 6 points to
  `scratch/All.lean:1722-1749`. That works as long as `All.lean` is not
  edited, which nobody is asked to do.
- The sentence about shortening the proof of `le_maxVar` after both branches
  land is left out. It only matters at linearisation.

## Checked

- Two implementors after commit 2 is consistent with round 1: the scratch of
  Part A uses nothing of commit 1 and nothing of Part B, so commits 5 and 6
  need commit 2's definitions and the base only.
- `SpecSanity.holds_congr c x y h` gives both directions of the scratch's
  `PolyConstraint.holds_congr` on this base
  (`review-scratch/Round2.lean`: exit 0, standard axioms). So item 5 costs the
  implementors nothing but the argument order.

## Two notes, no change to the plan needed

1. **Which text wins.** Revision 2 says it overrides the text above it, and
   its last sentence says `All.lean` is the source "in every case of doubt".
   `impl-brief-X.md` says "where the plan text and `All.lean` differ,
   `All.lean` is right". Read literally, that puts `All.lean` above Revision 2
   as well, and `All.lean` has the old forms: the field `objective_not_key`,
   `phaseOneFinish_error` without the second conjunct, `(S : SimplifyFacts)`
   and `(A : StartFacts)` on the main theorems, `{ε α β : Type}`. The intended
   order is Revision 2 with the review's statements, then `All.lean`, then the
   plan text above. The stage 1 report is the place to catch a slip: the
   second implementor builds on the field name it records.
2. **`Linear.lean` between the two implementors.** The brief for X has X add
   the import line for `PhaseOneDefs.lean`. I have not seen the brief for the
   second implementor. If it also adds import lines on the side branch, the
   rebase before commit 7 conflicts there; it is trivial, keep both sets in
   dependency order (`PhaseOneRows`, `PhaseOneStart` after `PhaseOneDefs`,
   before `PhaseOne`).

Nothing tracked was edited and no git write was made.
