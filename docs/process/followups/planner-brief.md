# Brief: plan three follow-up changes to the Haskell solver and their Lean mirrors

You are the planner. The project: a Haskell two-phase simplex library
(`/Users/junaid/Documents/personal/git/simplex-worktrees/hs-followups`, branch stacked on `refactor/var-natural`, which is
stacked on the id-collision fix) and its verified Lean 4 mirror
(`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups`, branch stacked on `proof/total`, where soundness
`solve_sound`, termination `simplexPivot_terminates`, `solve_correct` and the
total solver `twoPhaseSimplexTotal` are all proved; read `README.md` there
first, then the module docs of `Linear/Simplex/Proofs/Sound.lean`,
`Termination.lean`, `PhaseOne.lean`, `PhaseTwo.lean`).

The rule of the project: the Lean code mirrors the Haskell function for
function, so a behaviour change in the Haskell is made in both, and the Lean
proofs are brought back to green with **no statement of a main theorem
weakened** (`solve_sound`, `solve_correct`, `twoPhaseSimplexTotal_sound`,
`twoPhaseSimplexTotal_agrees`, `exists_fuel_twoPhaseSimplex_eq_ok`,
`twoPhaseSimplex_error`), the spec files untouched, and the tests' expected
values regenerated from the changed Haskell, never edited by hand.

The owner has decided three changes. Plan each as its own Haskell branch and
its own Lean branch, stacked in this order.

## Change 1: phase one's "could not pivot" branch becomes an `error`

Haskell `runPhaseOne` (`src/Linear/Simplex/Solver/TwoPhase.hs`): when
`simplexPivot` returns `Nothing` (unbounded) in phase one, the code logs
"could not pivot" and returns `Nothing`, which `twoPhaseSimplex` reports as
infeasible. That state cannot occur (the phase-one objective is at most 0);
the Lean proves it. The neighbouring impossible branches call `error`. Make
this one call `error` too, with a message in the same style. Lean mirror:
that branch becomes `throw (.impossible "<same static text>")`; the phase-one
proofs already show it unreachable, so the error theorems must absorb one more
site.

## Change 2: the result map no longer holds the objective row

Haskell `optimizeFeasibleSystem`'s `displayResults` builds the reported value
map from the final dictionary and leaves in it the row of the solver's
internal objective variable (key: that variable's id; value: the objective
value, sign-restored for a minimisation). `twoPhaseSimplex` strips it
(`postprocess` restricts to the original variables), but direct callers of
`optimizeFeasibleSystem` get it, and it is what turned an id clash into a
wrong variable value in the bug fixed earlier. Remove it: the map holds
variable values only; callers get the objective value from `computeObjective`.
`restoreSign`/`valueOf` then have no use. Check what in the Haskell tests,
README and changelog depends on the entry (an earlier reviewer found the suite
passes with it excluded). Lean mirror: `displayResults` changes the same way;
`Proofs/PhaseTwo.lean` and the bridge that copes with the objective variable
in the reported map (`feasibleNonneg_of_nonneg_of_ne` and its uses in
`Proofs/Sound.lean`) should get simpler, not just be patched: say what can be
deleted.

## Change 3: `optimizeFeasibleSystem` rejects an objective it cannot handle

The bug: `findFeasibleSolution cs` followed by `optimizeFeasibleSystem obj fs`
answers wrongly when `obj` mentions a variable whose id phase one handed out
as a slack, artificial or objective id (which happens when the variable is in
no constraint: `Max x2` over `x1 <= 5` returns optimal where the truth is
unbounded). `findFeasibleSolution` cannot reserve the objective's ids because
it never sees the objective; `findFeasibleSolutionReserving` and
`twoPhaseSimplex` do, and are right. The README recommends the wrong pairing.

The orchestrator's proposed fix, for you to test and improve: in
`optimizeFeasibleSystem`, if a key of the objective is one of
`fs.slackVars`, `fs.artificialVars` or `fs.objectiveVar`, call `error` with a
message that names the remedy (`findFeasibleSolutionReserving`). A variable
that is in no constraint and collides with nothing is already handled
correctly (it is a free non-negative column: check this by evaluation). Fix
the README to recommend `findFeasibleSolutionReserving` whenever an objective
may mention a variable outside the constraints, and add tests. Consider
alternatives and say why you keep or replace the proposal (for example a
checked `Either`/`Maybe` result would change a public type; removing the
non-reserving function would break callers who only want feasibility).
Lean mirror: the check and a `throw (.impossible ..)`; the phase-two theorems
already take `hkeys` (the objective's keys are reserved or are keys of a
constraint), which with `Represents.fresh` makes the new branch unreachable;
`twoPhaseSimplex_error` and the termination interface
(`exists_dict_optimizeFeasibleSystem_ok`) must still hold.

## What to produce

1. For each change: try it. Make the Haskell edit in a scratch copy (not in
   the worktree), run the suite (`nix develop -c cabal test` from a copy, as
   earlier reviewers did), and say exactly which tests change and why. Make
   the Lean edit in a scratch copy of the library and find out what breaks:
   list every theorem whose statement must change (with old and new
   statement) and every proof that must change, and prove enough in scratch
   to know the route works. Keep the main theorems' statements unchanged; if
   one cannot be kept, stop and report that first.
2. `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/followups/plan.md`: for each of the three changes, the Haskell branch (name,
   exact edit, tests to add with expected values from a run, README and
   changelog text; commits carry no co-author trailer) and the Lean branch
   (name, exact code edit, statement changes, proof changes, tests to
   regenerate and how, docs to update including the README's reference to the
   mirrored Haskell commit); rules as for the other branches; verification.
   Statements copied from scratch by script.
3. `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/followups/planner-report.md`: findings, decisions and why, anything the owner
   should decide, size estimates.

Haskell scratch and notes go under
`/Users/junaid/Documents/personal/git/simplex-method/.local-reviews/followups/`; Lean scratch under `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/followups/scratch/`. No edits to
tracked files; no git writes. Lean 4.36.0, core and `Std` only:
`nix develop -c lake build`, then `nix develop -c lake env lean <file>`.
Then stop.
