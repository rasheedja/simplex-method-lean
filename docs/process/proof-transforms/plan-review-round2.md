# Plan review, round 2: `proof/transforms`

**Verdict: agree.**

Revision 2 of `plan.md` carries every change of round 1 as proposed: the four
bridge lemmas, the phases' "non-negative at every variable" shape with
`PhaseSpec`, `PhaseShape` and Part 6 left to the assembly, `length_of_preprocess`
and `postprocess_eq_optimal`, the four moves in the shared files, the `Block`
doc sentence, item 9 skipped. Nothing is missing and nothing was changed on
the way in.

## Checked on the new base

The branch now sits on `proof/simplify-system` (97e9b3a), which adds
`Feasible.lean`, `SimplexPivot.lean` and `SimplifySystem.lean` and has grown
`MapLemmas.lean` and `LinearExpr.lean`.

- `nix develop -c lake build` passes.
- `review-scratch/Round2Base.lean` is the planner's scratch file with my
  Part 7, with `import Linear` added, so every file of the library is in
  scope. It compiles with no error and no warning; 13 `#print axioms` lines,
  all standard (`Round2Base.out`). So no name of the plan or of Revision 2
  clashes with a name the new base brought in, and the proofs the implementor
  starts from still hold there.

## One note for the implementor

`feasibleNonneg_of_nonneg_of_ne` exists in two argument orders. The planner's
addendum (`scratch/Bridge.lean`, written in parallel with round 1) has
`hcs h0 hz`; the review has `hz hcs h0`. Revision 2 makes the review's
statements the deliverables, so the review's order is the one to use. The
proofs in `review-scratch/` are written for it.

The addendum arrives at the same two lemmas for the same reason, which
supports point 1. It also proposes `exists_feasibleNonneg_iff`. Revision 2
does not ask for it and the assembly does not need it: `sound_of_phaseShape`
goes through without it.

Nothing tracked was edited and no git write was made.
