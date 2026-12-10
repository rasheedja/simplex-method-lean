# Brief: write the plan for the variable-transforms proof

You are the planner for branch `proof/transforms` (worktree
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-transforms`, branched from `proof/pivot`). The orchestrator normally
writes plans; this one is delegated to you because it needs a close reading of
the code and trial proofs before the statements can be fixed. Another agent
will review your plan and a third will implement it, so the plan must stand on
its own.

## Background

A verified Lean 4 port of a Haskell two-phase simplex solver. Read:
`Linear/Simplex/Spec.lean` (the soundness spec: `Feasible`, `Mentions`,
`ObjectiveFunction.value`, `IsOptimal`, `IsUnbounded`, `Sound`, including the
`keys` field), `Linear/Simplex/Solver/TwoPhase.lean` from `getTransform` to
the end (`preprocess`, the `apply*` functions, `unapplyTransformsToVarMap`,
`postprocess`, `optimizeAllObjectives`, `twoPhaseSimplex`), and the proof
library under `Linear/Simplex/Proofs/` (`LinearExpr.lean` and `MapLemmas.lean`
especially; `Dict.lean`/`Pivot.lean` for the style of definitions and
statements). For the format and level of a plan, read
`docs/process/proof-pivot/plan.md` with its Revision 2, and
`docs/process/proof-pivot/plan-review-round1.md` to see what a reviewer will
test. Lean 4.36.0, no Mathlib: `nix develop -c lake build` first, then
`nix develop -c lake env lean <file>`; scratch in `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-transforms/docs/process/proof-transforms/scratch/`.

## What the branch must establish

`twoPhaseSimplex` does not solve the caller's problem directly. `preprocess`
rewrites it into one where every variable is non-negative (`Shift`, `Split`,
`Fix`, `AddUpperBound`, generated per variable from its domain, applied with
`foldr`), the phases solve that, and `postprocess` maps an optimal value map
back (`unapplyTransformsToVarMap` with `foldl`, then `restrictKeys` to the
original variables). This branch proves the rewriting faithful, in a form the
final assembly branch can combine with phase-one and phase-two soundness
(which will be stated for the transformed problem: all variables
non-negative, constraints `tCs`, objectives `tObjs`).

The orchestrator's sketch of the shape; improve it where the code says
otherwise. With `originalVars := collectAllVars objs constraints` and
`(tObjs, tCs, transforms) := preprocess originalVars objs domainMap constraints`:

1. **Decode.** A function on assignments, `decode transforms y`, such that for
   every `y` with all values non-negative that satisfies every constraint of
   `tCs`: `Feasible domainMap objs constraints (decode transforms y)`, and
   each original objective's value at `decode transforms y` equals the
   transformed objective's value at `y` plus a constant that depends only on
   the objective and the transforms (a `Shift` drops `coeff * shiftBy` from
   the objective, a `Fix` drops `coeff * value`).
2. **Encode.** For every `x` with `Feasible domainMap objs constraints x`
   there is a non-negative `y` satisfying `tCs` with the same relation between
   objective values. (So optimal for one problem is optimal for the other, and
   unbounded likewise.)
3. **The map level.** What `postprocess` computes on a value map `m` agrees,
   on every mentioned variable, with `decode transforms (assignmentOf m)`; and
   the keys of its result are mentioned variables (this is `Sound.keys`).
   `Mentions objs constraints v ↔ v ∈ collectAllVars objs constraints`.
4. **Freshness**, as far as the above needs it: the ids `preprocess` invents
   are above every original id, distinct from each other, and the transformed
   objectives and constraints mention only original-and-not-replaced ids plus
   those. The phase branches also need to know which ids the transformed
   problem mentions; state that in the form they can use.
5. **Transport of the answers**, as corollaries: from "the transformed problem
   has no non-negative solution" to "no `Feasible` point"; from an optimal
   non-negative solution of the transformed problem to `IsOptimal` for the
   decoded point, for the original objective; from unboundedness to
   `IsUnbounded`. Mind that `Feasible` and `Mentions` depend on the whole
   objective list, and that maximise/minimise is handled later, in phase two,
   not here.

Things to settle by reading and experiment, and to write down in the plan:
the exact definitions of `decode` and of the non-negative transformed
problem's feasibility predicate; whether to prove per-transform lemmas and
compose them along the `foldr`/`foldl` (probably) and what the composition
invariant is; how a variable with no domain entry (unbounded, hence `Split`),
a zero-coefficient key, an empty domain (lower above upper), and coincident
bounds (`Fix`) behave; whether `Sound` could fail on any input because of the
transforms. **If you find an input on which the port's answer looks wrong,
stop and report that first**: evaluate it with `#eval` and describe it; do not
plan around it.

## What to produce

1. Scratch files that state the main theorems and prove enough of them (the
   per-transform lemmas at least, and ideally the composition) to know the
   statements are true and the route works. Evidence beats argument.
2. `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-transforms/docs/process/proof-transforms/plan.md`, in the format of the pivot plan: intention; the definitions,
   fixed exactly; every theorem with its exact Lean statement; the route;
   rules (same as the other proof branches: core and `Std` only, no
   `sorry`/`axiom`/`native_decide`/`unsafe`/`partial`, standard axioms only,
   no warnings, `autoImplicit false`, doc comments, `simp only` and named
   lemmas, general lemmas go into the library files); out of scope;
   verification; report. Say which statements you proved in scratch and which
   you did not.
3. `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-transforms/docs/process/proof-transforms/planner-report.md`: what you found, decisions you made and why, open
   questions for the orchestrator, and an honest estimate of the
   implementation's size.

Rules: no edits to tracked files; no git writes. Then stop.
