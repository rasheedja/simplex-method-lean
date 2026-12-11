# Brief: review the phase-one branch

You are the reviewer. Branch `proof/phase-one` in `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one`, head
969ac82, against `proof/simplify-system`
(`git diff proof/simplify-system...HEAD -- Linear/`): five new files
`Linear/Simplex/Proofs/PhaseOneDefs.lean`, `PhaseOneFinish.lean`,
`PhaseOneRows.lean`, `PhaseOneStart.lean`, `PhaseOne.lean` (about 2700
lines), and additions to `Proofs/Dict.lean`, `Feasible.lean`,
`ExceptLemmas.lean`, `MapLemmas.lean`.

Context: `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one/docs/process/proof-phase-one/plan.md` (its "Revision 2" section at the end overrides the text
above it), `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one/docs/process/proof-phase-one/plan-review-round1.md` and `-round2.md` (the plan debate, with
exact statements), the implementors' reports `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one/docs/process/proof-phase-one/stage1-report.md`,
`stage2-report.md`, `stageY1-report.md`, `stageY2-report.md`, `report.md`
(not proof). Every statement was proved earlier in scratch
(`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one/docs/process/proof-phase-one/scratch/All.lean`, `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one/docs/process/proof-phase-one/review-scratch/`) and the Lean kernel has checked
the library proofs. So review what the kernel cannot:

1. **Definitions**, on the reading path of later theorems: `NonnegSolution`,
   `FeasibleSystem.Represents` (seven fields; `coeff_objective_eq_zero`
   renamed as agreed), and the proof-side `phaseOneStart`, `phaseOneFinish`,
   `IsPhaseOneStart` with `runPhaseOne_eq`. Exactly as agreed; doc comments
   true; proof-side ones marked "for the proofs of the phase-one files only".
2. **Statements.** The four main theorems
   (`findFeasibleSolutionReserving_none`, `_some`, `_error`,
   `exists_dict_findFeasibleSolutionReserving_ok`) are stated about the
   solver's own function with no hypothesis beyond the run; every deliverable
   of the plan with Revision 2 present and at least as strong as agreed. The
   reports list deviations (added lemmas, changed routes, one lemma in a
   different file): check each. Restate the main theorems and the interface
   between the halves (`phaseOneStart_ok`, `phaseOneStart_spec`,
   `phaseOneFinish_some`, `_none`, `_error`) in a scratch file and close each
   with the library theorem.
3. **No cheating.** No `sorry`/`axiom`/`native_decide`/`unsafe`/`partial`;
   nothing edited in the solver, the spec files, `LinearExpr.lean` or
   `Test/`; `#print axioms` of the main theorems and a sample of your choice;
   a clean build of an exported copy of the commit.
4. **Usability for the next branch.** The soundness branch
   (`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-sound/docs/process/proof-sound/plan.md` and its
   `scratch/PhaseOneLib.lean.in`) takes exactly four theorems from phase one
   and its scratch `PhaseTwo.lean.in` uses `Represents`. Compile those scratch
   parts against this library (the planner's `make_on_phase_one.py` did so
   for phase two at an earlier commit): do they go through unchanged against
   the final statements?
5. **Shared files and quality**, briefly: additions to the four shared files
   are in named sections with "Contents" bullets, nothing duplicates a lemma
   that `proof/transforms` (`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-transforms`, head 6c62f9f) also adds
   (the two branches will be linearised next: name every clash); names, docs,
   proof robustness; build time of the five files.

Read-only apart from `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one/docs/process/proof-phase-one/impl-review-scratch/`; no git writes. Lean 4.36.0:
`nix develop -c lake build` first, then `nix develop -c lake env lean <file>`.
Write `/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one/docs/process/proof-phase-one/review-round1.md`: first line
`Reviewed commit: <git log -1 --format=%h>`, verdict (`approve` /
`changes needed`), numbered findings with severity (must-fix / should-fix /
nit), evidence, exact proposed change. Do not invent findings. Then stop.
