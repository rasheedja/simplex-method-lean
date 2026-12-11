# Brief: implement the termination branch

Branch `proof/bland`, worktree `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-bland`, on `proof/sound` (d9a5086),
the tip of the stack. Lean 4.36.0, core and `Std` only;
`nix develop -c lake build` from the worktree root.

Read `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-bland/docs/process/proof-bland/plan.md`: its "Revision 2" section at the end overrides the text
above it; read that first. Then `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-bland/docs/process/proof-bland/plan-review-round1.md`, points 4 to 8
(the corrected doc comment, how each definition is marked, out of scope,
verification, the one-line sign lemma). The proof is
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-bland/docs/process/proof-bland/scratch/Bland.lean` (820 lines, scratch style, compiles on this base).
Read the library files you build on before writing (`Proofs/SimplexPivot.lean`,
`Feasible.lean`, `Pivot.lean`, `Dict.lean`, `Fuel.lean`, `LinearExpr.lean`,
`MapLemmas.lean`), and `Proofs/PhaseOneDefs.lean` and
`Proofs/SimplifySystem.lean` for how internal definitions are marked.

Produce the plan's four commits, in order, appending a one-paragraph note to
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-bland/docs/process/proof-bland/stage-notes.md` after each and continuing unless a build fails:
1. the four general lemmas in the shared files, in the named sections the
   plan gives;
2. `Linear/Simplex/Proofs/Bland.lean`;
3. and 4. `Linear/Simplex/Proofs/SimplexPivotTermination.lean`, ending with
   `simplexPivot_terminates_of_varsBelow` and

   ```lean
   theorem simplexPivot_terminates (z : Var) (d : Dict) (hf : d.Feasible z) (hz : z ∈ d) :
       ∃ fuel r, simplexPivot fuel z d = .ok r
   ```
And two import lines after the last import of `Linear.lean`.

Library quality, as in `Proofs/PhaseOne.lean` and `Proofs/Sound.lean`: module
docs that explain the argument to a reader who knows the simplex method but
is not a Lean expert (the plan's account of the no-repeat argument is the
source), sections, a doc comment on every definition and theorem,
`autoImplicit false`, `Std`-style names, `simp only [...]` and named lemmas
rather than bare `simp`, implicit arguments where a hypothesis determines
them. The six definitions exactly as in the scratch, marked as Revision 2
item 3 says.

Rules: the plan's. No `sorry`; no git writes; nothing edited except the two
new files, the four lemmas in the shared files, and `Linear.lean`. In
particular do not edit `Proofs/Termination.lean` or `Proofs/Sound.lean`
(Revision 2 item 4). No statement weakened silently.

Finish with: a clean-directory `nix develop -c lake build` and
`lake build Test`, no warnings; whole-word grep for `sorry`, `axiom`,
`native_decide`, `unsafe`, `partial` in `Linear/`; the check file
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-bland/docs/process/proof-bland/impl-check/Compose.lean` of Revision 2 item 5 (no output expected); a file
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-bland/docs/process/proof-bland/impl-check/Axioms.lean` with `#print axioms` for every new theorem, output
in `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-bland/docs/process/proof-bland/axioms.out`. Write `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-bland/docs/process/proof-bland/report.md` (every definition and theorem with
its final statement, deviations, the out-of-date sentences in other files,
what was hard) and stop.
