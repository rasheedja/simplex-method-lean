# Brief: final review

You are the reviewer of the last branch of a verified Lean 4 port of a Haskell
two-phase simplex solver. Branch `proof/total` in `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-total`, head 71bb5e0,
against `proof/bland` (`git diff proof/bland...HEAD`). Every earlier branch
has been reviewed; this one states the final theorems, adds the solver with no
fuel argument, tests, and a README. Lean 4.36.0, core and `Std` only:
`nix develop -c lake build`, then `nix develop -c lake env lean <file>`.
Scratch under `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-total/docs/process/proof-total/review-scratch/`. Read-only otherwise; no git writes.

Context: `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-total/docs/process/proof-total/plan.md` (its "Revision 2" overrides), `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-total/docs/process/proof-total/report.md` (the
implementor's report; not proof), and the previous reviewer's
`docs/process/proof-bland/review-round1.md` (its findings 1 to 7 and points
P1 to P6 were to be applied here) with its tools in
`docs/process/proof-bland/impl-review-scratch/` (`Inventory.lean`,
`Walk.lean`, `Total.lean`).

Review as the last line of defence before the project's owner reads it:

1. **The final theorems.** `solve_correct : Correct solve`,
   `twoPhaseSimplexTotal_sound : Sound twoPhaseSimplexTotal.toSolver`,
   `twoPhaseSimplexTotal_agrees`, `exists_fuel_twoPhaseSimplex_eq_ok`,
   `solve_sound`, `simplexPivot_terminates`: each has the stated type with no
   hypothesis beyond what is shown; walk the kernel closure of each (three
   standard axioms only; no `sorry`, `native_decide`, local
   `axiom`/`opaque`, `unsafe`, `partial`, `implemented_by`, `extern`).
   `Sound`, `Correct`, `Terminates`, `TotalSolver` are those of the two spec
   files, and those files, `Types.lean`, `Util.lean` and
   `Solver/TwoPhase.lean` are byte-identical to the versions their own
   reviews approved (branches `spec-review`, `port/algorithm`,
   `port/two-phase`). `SpecTerminationSanity.lean` differs from
   `spec-review` by exactly one header sentence.
2. **Nothing changed underneath.** Compare the declarations of the library at
   `proof/bland` and at this head at the kernel level (the `Inventory.lean`
   tool): none removed, none changed; the additions are the two theorems in
   `Proofs/Termination.lean`, the definition and three theorems of
   `Solver/Total.lean`, and generated auxiliaries. Existing proof files
   changed in comments only.
3. **The total solver runs and agrees.** `Test/Total.lean`: the expected
   values are copies of guards in `Test/TwoPhase.lean` (check by script), and
   the guards cover the groups the plan names. Run a few inputs of your own
   through `twoPhaseSimplexTotal` and through `solve` with ample fuel and
   compare.
4. **The README, sentence by sentence.** It is the first thing a stranger
   reads. For every factual claim, find where the repository establishes it,
   and report each claim that is false, unsupported, overstated or
   misleading, with exact replacement text. Check in particular: the opening
   sentence; the example (is it verbatim a guard of `Test/Total.lean`, and
   does it build?); the description of `Sound`'s fields against
   `Spec.lean`; the table of theorems (names, files, what each says); the
   Bland's-rule sentence against `simplexPivot.ratioTest` and the entering
   selection; "What is not proved"; the numbers under "Agreement with the
   Haskell library" against the reviews they cite; the listed differences
   from the Haskell (the port was made from Haskell commit 7e29aee, where
   `Var` is `Int`; a later, unmerged Haskell branch makes it `Natural`: is
   the sentence right, and should it say which version?); "What you have to
   trust"; the build commands (run them from a clean export); the layout;
   every path it names exists.
5. **The comment fixes.** Findings 1 to 7 and P2, P3 of the previous review
   are applied as proposed; the module docs of `Proofs/Termination.lean` and
   `Proofs/Sound.lean` no longer say termination is unproved, and say nothing
   false now.
6. **Anything a sceptical outsider would ask that the repository does not
   answer.** A short list, with what you would add and where. This is the one
   place for suggestions; keep it to what matters.

Write `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-total/docs/process/proof-total/review-round1.md`: first line
`Reviewed commit: <git log -1 --format=%h>`, verdict (`approve` /
`changes needed`), numbered findings with severity (must-fix / should-fix /
nit), evidence, exact proposed change. Do not invent findings. Then stop.
