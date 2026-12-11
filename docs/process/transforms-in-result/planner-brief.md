# Brief: plan change 4, the transforms in `SimplexResult`

You are the planner. The project: a Haskell two-phase simplex library and its
verified Lean 4 mirror. Three follow-up changes are in progress
(`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/followups/plan.md` with its "Revision 2";
`planner-report.md`, `plan-review-round1.md` there). Haskell changes 1 and 2
are committed (`67ac229`, `e335e38` in `/Users/junaid/Documents/personal/git/simplex-worktrees/hs-followups`); change 3
(`optimizeFeasibleSystem` rejects an objective that clashes with a solver id)
is being amended and will land before yours. Lean mirror 1 is committed
(`e3d21f8` in `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups`); mirrors 2 and 3 follow. Two implementors
are working in those two worktrees now: **do not build or write inside them**.
Work in copies (`git archive <commit>` into your scratch) and keep everything
under `/Users/junaid/Documents/personal/git/simplex-worktrees/_orchestration/change4/` (Lean and notes) and `/Users/junaid/Documents/personal/git/simplex-method/.local-reviews/followups/change4/`
(Haskell).

## The change the owner has decided

`twoPhaseSimplex` computes, by `preprocess`, the list of variable transforms
and uses it, with the set of original variables, in `postprocess` to map each
optimal point back to the caller's variables. Both values are local to
`twoPhaseSimplex` and are dropped when it returns. `SimplexResult` holds
`feasibleSystem` (in the transformed variables) and `objectiveResults`
(already mapped back), and nothing that relates the two. So a caller who wants
to optimise a further objective over the returned feasible system cannot: an
objective in their own variables gives wrong answers when any variable was
shifted, split or fixed (the plan review of the earlier changes measured it).

Decided:
- **`SimplexResult` gains two fields**: the transform list and the set of
  original variables (the two arguments `postprocess` takes). On
  `SimplexResult`, not on `FeasibleSystem` (`findFeasibleSolution` returns a
  `FeasibleSystem` and never transforms). Both are filled in when the problem
  is infeasible too. Choose the field names in the library's style and say
  why.
- **Do all the refactoring that follows**: every construction and pattern
  match of `SimplexResult` in `src/`, `test/` (the suite matches it
  positionally in many places) and the README; the Lean `Types.lean`, the
  solver, the proofs that build or take apart a `SimplexResult`, the test
  support and every recorded expected result (regenerated from the changed
  Haskell, never edited by hand).
- **README recipe** for optimising a further objective over a returned
  feasible system: transform the objective (`applyTransformToObjective` over
  the list, in the order `preprocess` uses), call `optimizeFeasibleSystem`,
  then `postprocess` with the two stored values. With these caveats, stated
  plainly: a variable missing from a value map is 0; the result is restricted
  to the original variables; undo the transforms in the list's order; an
  objective that mentions a variable the original problem never had has no
  transform for it and is treated as a non-negative variable. **No** sentence
  about a hand-written postprocessor not being verified (the owner finds that
  obvious).
- **Tests** that the recipe gives the same result as passing both objectives
  to `twoPhaseSimplex` in the first place, over problems with each kind of
  transform; and that the stored fields are what `preprocess` and
  `collectAllVars` give.
- It is a breaking change to a public type; mark the commit so.

## What to work out

1. **Haskell.** The exact edits; check by evaluation whether the recipe really
   reproduces `twoPhaseSimplex` (the reserved ids: `twoPhaseSimplex` reserves
   the transformed objectives' keys before phase one, and a later objective's
   transformed keys were not reserved; with change 3 a clash is rejected, with
   the amended rule only for a nonzero coefficient: say exactly when the recipe
   works, when it is rejected, and whether it can still answer wrongly; if a
   clash is likely in ordinary use, say so and propose what the README or the
   API should do about it). Does the order of undoing transforms matter (each
   variable gets at most one substituting transform, and fresh ids do not
   overlap)? Find out by evaluation and, if the Lean library already proves
   it, cite the theorem.
2. **Lean.** The mirror: `Types.lean` gains the two fields (this is a type
   the specification files use: `Spec.lean` mentions `SimplexResult` through
   `feasibleSystem` and `objectiveResults` only; confirm that `Spec.lean`,
   `SpecSanity.lean`, `SpecTermination.lean` and `SpecTerminationSanity.lean`
   need no edit, or list exactly which lines construct a `SimplexResult` and
   must gain the fields; an edit to a spec or sanity file is the owner's to
   approve, so report it prominently). Which proofs change; that the six main
   theorems (`solve_sound`, `solve_correct`, `twoPhaseSimplexTotal_sound`,
   `twoPhaseSimplexTotal_agrees`, `exists_fuel_twoPhaseSimplex_eq_ok`,
   `twoPhaseSimplex_error`) keep their statements. Try it in a scratch copy
   and build.
3. **Whether a theorem about the recipe is cheap.** For example: for a result
   of `twoPhaseSimplex`, an objective over the original variables, transformed
   by the stored list, optimised by `optimizeFeasibleSystem` and mapped back by
   `postprocess` with the stored values, is optimal (or unbounded) for the
   original problem. The pieces exist (`Proofs/Preprocess.lean`,
   `Proofs/PhaseTwo.lean`). If it is cheap, plan it; if not, say what it would
   take and leave it out.
4. **Staging and size**, as one Haskell branch and one Lean branch stacked on
   change 3 of each repository.

## What to produce

Scratch copies with the change made and built in both code bases; `/Users/junaid/Documents/personal/git/simplex-worktrees/_orchestration/change4/plan.md`
in the format of the earlier follow-ups plan (exact edits, statements copied
from scratch by script, tests with expected values from runs, README and
changelog text, rules, verification; commits carry no co-author trailer and
mention no tool); `/Users/junaid/Documents/personal/git/simplex-worktrees/_orchestration/change4/planner-report.md` (findings, decisions and why,
anything for the owner, sizes). No edits to tracked files anywhere; no git
writes. Lean 4.36.0, core and `Std` only. Then stop.
