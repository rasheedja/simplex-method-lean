# Brief: review the termination plan (Bland's rule)

You are the plan reviewer for branch `proof/bland` (worktree `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-bland`,
on `proof/simplify-system`) of a verified Lean 4 port of a Haskell two-phase
simplex solver. A planner wrote `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-bland/docs/process/proof-bland/plan.md` (577 lines, 44 statements) and
proved every one, including

```lean
theorem simplexPivot_terminates (z : Var) (d : Dict) (hf : d.Feasible z) (hz : z ∈ d) :
    ∃ fuel r, simplexPivot fuel z d = .ok r
```

in `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-bland/docs/process/proof-bland/scratch/Bland.lean` (820 lines, scratch style). Its account is
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-bland/docs/process/proof-bland/planner-report.md`; its brief `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-bland/docs/process/proof-bland/planner-brief.md`. This is the last
mathematical step of the project: the rest of total correctness is already
reduced to exactly this statement
(`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-sound/docs/process/proof-sound/plan.md`:
`solve_correct_of_simplexPivot`). An implementor will turn the scratch into
library files.

The Lean kernel has checked the scratch (confirm: `nix develop -c lake build`,
then the commands in `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-bland/docs/process/proof-bland/scratch/README.md`). So do not re-prove. Review what
the kernel cannot check:

1. **The theorem is the one wanted.** Its statement is about the solver's own
   `simplexPivot` from `Linear/Simplex/Solver/TwoPhase.lean` and the library's
   `Dict.Feasible`, with no other hypothesis; `#print axioms` shows only the
   three standard axioms; nothing on its dependency path is assumed
   (walk the constants: no `sorry`, no local `axiom`/`opaque`, no
   `native_decide`; no instance or definition that shadows a library one).
   Does the hypothesis-free composition go through: in a scratch file in the
   soundness worktree's check folder
   (`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-sound/docs/process/proof-sound/review-scratch/` has
   `OnMerged.lean` / `Hkeys.lean` with `solve_correct_of_simplexPivot` proved
   on the merged libraries; the merged library is branch `proof/phase-one`,
   worktree `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one`), put `Bland.lean` and that development
   together and state `theorem solve_correct : Correct solve` with no
   hypothesis. Does it compile? That is the project's final theorem for the
   fueled solver.
2. **The definitions** the proof introduces (`Dict.direction`, `PivotStep`,
   `IsRun`, `Dict.VarsBelow`, `basisCode`, and any other): each says what its
   comment says, none appears in the final statement, and each is a
   reasonable thing to keep in a library (or should be marked as serving this
   file's proofs only, as `Proofs/SimplifySystem.lean` and the phase-one
   files do).
3. **The argument as mathematics.** Read the plan's account of the no-repeat
   argument against the Lean statements. Is each step's claimed reason the
   real one; is anything proved under a hypothesis that happens to be true
   only for the cases tried; does the counting bound (`2 ^ N`) really bound
   the run for every feasible dictionary, including ones with keys of zero
   coefficient and ones where `z` is the largest or smallest id? Try to break
   the theorem by evaluation: adversarial small dictionaries (degenerate,
   with ties, with `z` in every position, rows that mention ids no row is
   keyed by) run with fuel `2 ^ N + 1`.
4. **The plan as a brief for an implementor**: staging (four commits), which
   lemmas go into shared library files (`LinearExpr.lean`, `MapLemmas.lean`,
   `Dict.lean`, `Feasible.lean`, `SimplexPivot.lean`, `Fuel.lean`: other
   branches have added to these; the branch will be rebased onto the stack
   tip, which also has `Proofs/PhaseOne*.lean`, `Nonneg.lean`,
   `Transforms.lean`, `Preprocess.lean` and soon `PhaseTwo.lean`,
   `Sound.lean`, `Termination.lean`), names, rules, the planner's open
   questions.
5. **What should follow.** With this and the soundness branch done, the
   spec's end result is `Sound` of a total solver
   (`Linear/Simplex/SpecTermination.lean`: `TotalSolver`;
   `SpecTerminationSanity.lean`: `totalByDoubling`, `sound_totalByDoubling`,
   `totalOf_agrees`). Say exactly which definitions and theorems the final
   branch should contain (`solve_correct`, `twoPhaseSimplexTotal`,
   `twoPhaseSimplexTotal_sound`, `twoPhaseSimplexTotal_agrees`) and whether
   anything is missing for them.

Read-only apart from `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-bland/docs/process/proof-bland/review-scratch/` (and a scratch file in the check
folder named above); no git writes. Write `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-bland/docs/process/proof-bland/plan-review-round1.md`: verdict
(`agree` / `changes needed`), numbered points with evidence and the exact
change to the plan. Do not invent points. Then stop.
