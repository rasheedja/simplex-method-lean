# Brief: implement phase two and the soundness assembly

Branch `proof/sound`, worktree `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-sound`, on the merged base d0c1c82
(every earlier proof branch, transforms and phase one included). Lean 4.36.0,
core and `Std` only; `nix develop -c lake build` from the worktree root.

Read `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-sound/docs/process/proof-sound/plan.md`: its "Revision 2" section at the end overrides the text
above it; read that first. Then `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-sound/docs/process/proof-sound/plan-review-round1.md` (points 1, 5, 6, 7:
the base, the widened objective hypothesis, names, shared files). The proofs:
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-sound/docs/process/proof-sound/review-scratch/Hkeys.lean` is the whole development with Revision 2's
hypothesis applied, compiling against the merged libraries; the planner's
parts `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-sound/docs/process/proof-sound/scratch/PhaseTwo.lean.in`, `Sound.lean.in`, `Termination.lean.in`
have the doc comments. Read the library files you build on before writing
(`Proofs/PhaseOneDefs.lean`, `PhaseOne.lean`, `Nonneg.lean`,
`Preprocess.lean`, `SimplexPivot.lean`, `Feasible.lean`, `Fuel.lean`,
`ExceptLemmas.lean`, `LinearExpr.lean`).

Produce, as the plan's four commits, in order, stopping after each to write a
one-paragraph note in `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-sound/docs/process/proof-sound/stage-notes.md` (append) and continuing without
waiting unless a build fails:
1. `foldr_induction` in `Proofs/LinearExpr.lean`, directly after
   `foldr_eq_add_evalLinear`.
2. `Proofs/PhaseTwo.lean`.
3. `Proofs/Sound.lean`, ending with
   `theorem solve_sound (fuel : Nat) : Sound (solve fuel)`, with the six
   fields as six named theorems about `twoPhaseSimplex`
   (`twoPhaseSimplex_keys` split off, Revision 2 item 3) and
   `twoPhaseSimplex_error`.
4. `Proofs/Termination.lean`: `terminates_of_simplexPivot` and
   `solve_correct_of_simplexPivot`, conditional on the one statement about
   `simplexPivot`.
And the import lines after the last import of `Linear.lean`.

Library quality, as in `Proofs/PhaseOne.lean`: module docs that a reader who
is not a Lean expert can follow (`Sound.lean`'s must say plainly what is
proved and what is not: soundness for every fuel, no claim that an answer is
given), sections, a doc comment on every theorem, `autoImplicit false`,
`Std`-style names, `simp only [...]` and named lemmas rather than bare
`simp`, implicit arguments where a hypothesis determines them. **No new
definition** (`def`, `structure`, `abbrev`, `instance`): the plan has none.

Rules: the plan's. No `sorry`; no git writes; nothing edited except the
three new files, the one lemma in `LinearExpr.lean` and `Linear.lean`; no
statement weakened silently.

Finish with: a clean-directory `nix develop -c lake build` and
`lake build Test`, no warnings; whole-word grep for `sorry`, `axiom`,
`native_decide`, `unsafe`, `partial` in `Linear/`; a file
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-sound/docs/process/proof-sound/impl-check/Axioms.lean` with `#print axioms` for `solve_sound`,
`twoPhaseSimplex_error`, `terminates_of_simplexPivot`,
`solve_correct_of_simplexPivot` and every other new theorem, output in
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-sound/docs/process/proof-sound/axioms.out`. Write `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-sound/docs/process/proof-sound/report.md` (every theorem with its final
statement, deviations, what was hard) and stop.
