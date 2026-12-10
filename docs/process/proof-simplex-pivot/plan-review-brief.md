# Brief: review the plan for the next branch

You reviewed `proof/pivot` and sketched the next step in
`review-scratch/NextStep.lean`. `proof/pivot` is complete and now sits on
`proof/fuel` (which adds `Proofs/ExceptLemmas.lean` and `Proofs/Fuel.lean`,
including `simplexPivot_succ` and its four conditional equations).

Review `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplex-pivot/docs/process/proof-simplex-pivot/plan.md`, the plan for branch `proof/simplex-pivot`, in the **new
worktree** `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplex-pivot` (not `lean-pivot`): run
`nix develop -c lake build` there first; scratch files go in `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplex-pivot/docs/process/proof-simplex-pivot/scratch/`.
Your `NextStep.lean` is at
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplex-pivot/docs/process/proof-pivot/review-scratch/NextStep.lean`.

Decide:
1. **Definitions.** `Dict.Feasible z d` and `Dict.FeasiblePoint z d x` will
   be cited by the phase-one and phase-two branches. Are they right? Check
   against the callers: is the phase-one start dictionary (with the artificial
   objective row inserted) `Feasible` for the objective variable; is the
   phase-two start (`dict` with the phase-two objective row inserted over the
   old one) `Feasible`; is "every variable other than `z` is non-negative"
   the right sign condition for both phases (slack, artificial and transformed
   decision variables are all non-negative; nothing else is in the
   dictionary)? Does `Feasible` need anything more (or less) for the loop
   invariant to go through?
2. **Truth.** Is every statement of items 1 to 5 true as written? Prove the
   loop invariant and the two packaged theorems, or enough to know, in a
   scratch file (extend `NextStep.lean`). Watch the ratio test's
   `row.constant ≥ 0` filter, the objective row being skipped, ties, and the
   case `coeff = 0` vs absent key.
3. **Coverage.** What will the phase-one and phase-two soundness proofs need
   from `simplexPivot` that is not here (for example: the result's objective
   row and its constant in terms of solutions; that the basis stays within
   the starting dictionary's variables; that `z`'s row is never the leaving
   row)? Exact statements, and whether they belong here.
4. **Scope.** Anything to cut or split; in particular whether item 4 (what the
   certificates mean) should be its own file.

Read-only apart from the scratch folder; no git writes. Write
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-simplex-pivot/docs/process/proof-simplex-pivot/plan-review-round1.md`: verdict (`agree` / `changes needed`), numbered
points with evidence and the exact change to the plan. Do not invent points.
Then stop.
