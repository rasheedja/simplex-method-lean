# Brief: review a plan

You are the plan reviewer. Read `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplify/docs/process/proof-simplify-system/plan.md` (worktree `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplify`):
a proof branch of a verified Lean 4 port of a Haskell simplex solver. It plans
the proof that `simplifySystem` and the solver's handling of constant
constraints do not change the solutions of a constraint list.

Read `Linear/Simplex/Util.lean` (`simplifySystem` and its helpers),
`Linear/Simplex/Solver/TwoPhase.lean` lines 150 to 180 and `runPhaseOne` /
`findFeasibleSolutionReserving` (how the results are used),
`Linear/Simplex/Spec.lean` (`PolyConstraint.Holds`, `evalLinear`),
`Linear/Simplex/Proofs/LinearExpr.lean` and `MapLemmas.lean` (the library),
and `docs/process/port-algorithm/review-round1.md` with its
`review-scratch/` (a reviewer already proved `mem_simplifySystem` and a few
related facts, and ran `simplifySystem` against the Haskell on 100,000
inputs). Lean 4.36.0, no Mathlib; run `nix develop -c lake build` first, then
`nix develop -c lake env lean <file>`; scratch in `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplify/docs/process/proof-simplify-system/scratch/`.

Decide:
1. **Truth.** Is each statement true as written? Item 1 is the one that
   matters: look for a counterexample first (the documented corner
   `[leq l r, geq l r, leq l r]`, keys that differ only by an explicit zero
   coefficient, maps equal as lists, empty left-hand sides, three relations on
   one key in every order), by evaluating `simplifySystem` on small inputs.
   Then prove it, or enough of it to know the route works, in a scratch file.
   Is the filter in item 5 syntactically what `runPhaseOne` uses?
2. **Route.** Is the suggested invariant workable? If you find a cleaner one,
   give it with the key lemma statements.
3. **Coverage.** What else about these functions will the phase-one soundness
   proof need (for example: the order or count of constraints is irrelevant
   to soundness, but are the *variables* of the surviving constraints needed
   for the fresh-id argument, and in what form)? Exact statements.
4. **Scope and cost.** Is this one branch? Anything to cut?

Read-only apart from the scratch folder; no git writes. Write
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplify/docs/process/proof-simplify-system/plan-review-round1.md`: verdict (`agree` / `changes needed`), numbered
points with evidence and the exact change to the plan. Do not invent points.
Then stop.
