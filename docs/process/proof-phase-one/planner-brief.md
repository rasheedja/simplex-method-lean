# Brief: write the plan for the phase-one soundness proof

You are the planner for branch `proof/phase-one`. You reviewed the pivot and
`simplexPivot` branches and already traced how phase one uses them
(`docs/process/proof-simplex-pivot/review-scratch/Consumers.lean`,
`docs/process/proof-simplex-pivot/scratch/StartDicts.lean`, points 3 and 7 of
your `simplexPivot` plan review, point 8 of your pivot plan review). The
orchestrator normally writes plans; this one is delegated to you because the
statements cannot be fixed without that close reading and trial proofs.
Another agent will review your plan and a third will implement it, so the plan
must stand on its own.

Worktree: /Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one (branch `proof/phase-one`, on top of `proof/simplex-pivot`).
Run `nix develop -c lake build` there first. Scratch files go in
`docs/process/proof-phase-one/scratch/`.

## What the branch must establish

Soundness of `findFeasibleSolutionReserving` (hence `findFeasibleSolution` and
`runPhaseOne`) as a statement about a constraint list over non-negative
variables. This is the level at which the transforms branch hands over: its
transformed problem has every variable non-negative.

The orchestrator's sketch; improve it where the code says otherwise.

1. **The problem solved.** A predicate for "`y` is non-negative everywhere and
   satisfies every constraint of `cs`" (fix its exact definition and name; the
   transforms branch's plan, being written in parallel in
   `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-transforms/docs/process/proof-transforms/`, will need to state its
   results with the same predicate, so read that folder if a plan is there and
   say in your report how the two meet).
2. **Infeasible.** `findFeasibleSolutionReserving fuel reserved cs = .ok none`
   implies no such `y` exists. This covers the constant-contradiction branch,
   the negative phase-one optimum, and the "could not pivot" branch (where
   `simplexPivot` answers unbounded: prove it cannot happen, or that the answer
   is still right).
3. **Feasible.** `= .ok (some fs)` implies such a `y` exists, and gives the
   postcondition phase two needs about `fs`: at least
   - `Dict.Feasible fs.objectiveVar fs.dict` (and what is known about the row
     of `fs.objectiveVar`: present with artificial variables, absent without;
     phase two overwrites or inserts it);
   - how the solutions of `fs.dict` (without the objective row) correspond to
     the solutions of `cs`: every non-negative solution of `cs` extends, by
     values for the slack variables, to a `FeasiblePoint` of the dictionary
     (with artificial variables at 0, or absent), and every `FeasiblePoint`
     restricts to a non-negative solution of `cs`;
   - freshness: slack, artificial and objective ids are above every id of `cs`
     and of `reserved`, and distinct, in the form phase two and the assembly
     can use; artificial variables do not occur in the returned dictionary's
     rows.
   State the correspondence so that phase two can transport "optimal" and
   "unbounded" for an objective over the variables of `cs` and `reserved`.
4. **Errors.** Which `.impossible` sites of phase one are unreachable. State
   and prove what is cheap here; the termination branch needs all of them
   eventually (the table in
   `docs/process/termination-spec/review-round1.md` lists the nine sites and
   why each is unreachable).

Available: `Proofs/SimplexPivot.lean` (`simplexPivot_optimal`,
`simplexPivot_unbounded`, `simplexPivot_error`, `pivot_feasible_of_constant_eq_zero`),
`Proofs/Feasible.lean`, `Proofs/Pivot.lean`, `Proofs/Dict.lean`,
`Proofs/Fuel.lean`, `Proofs/ExceptLemmas.lean`, `Proofs/LinearExpr.lean`,
`Proofs/MapLemmas.lean`. Being implemented in parallel on
`proof/simplify-system` (plan and exact statements in
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplify/docs/process/proof-simplify-system/plan.md` with its
Revision 2): `simplifySystem_holds_iff`,
`not_holds_of_contradictingConstantConstraints_ne_nil`,
`variableConstraints_holds_iff`, `mem_lhs_of_mem_variableConstraints`. Assume
those statements; do not reprove them. Deferred to this branch from the fuel
review: `foldlM_eq_ok_forall_mem` in `ExceptLemmas.lean`
(`docs/process/proof-fuel/review-round1.md`, finding 1).

Things to settle by reading and experiment, and to write down: the invariant
through `systemInStandardForm` (`mapAccumL`) and `systemWithArtificialVars`
(`mapAccumLM`); `tableauInDictionaryForm` and `WellFormed` of the start
dictionary; that at every solution of the start dictionary the objective
variable equals minus the sum of the artificial variables
(`createArtificialObjectiveRow`); the three verdict branches;
`removeArtificialBasics` (pivot on a zero row, erase a redundant row, strip
artificial keys) and why erasing a row loses no solution and gains none; what
`Sat`/`Feasible` do under `insert`, `erase` and the `withoutKeys` map. Whether
this is one branch or should be split (for example: construction of the start
dictionary; the verdict; `removeArtificialBasics`), with the split's
interfaces as exact statements. **If you find an input on which the port's
answer looks wrong, stop and report that first.**

## What to produce

1. Scratch files that state the main theorems and prove enough of them to
   know the statements are true and the route works. Evidence beats argument.
2. `docs/process/proof-phase-one/plan.md`, in the format of
   `docs/process/proof-simplex-pivot/plan.md` with its Revision 2: intention;
   definitions, fixed exactly; every theorem with its exact Lean statement;
   the route; rules (same as the other proof branches); out of scope;
   verification; report. If you recommend a split, one plan section per part.
   Say which statements you proved in scratch and which you did not.
3. `docs/process/proof-phase-one/planner-report.md`: what you found, decisions
   and why, open questions for the orchestrator, an honest size estimate.

Rules: no edits to tracked files; no git writes. Then stop.
