Reviewed commit: 969ac82

# Review round 1: `proof/phase-one`

**Verdict: approve.** No must-fix. One should-fix, a false sentence in a module
doc (finding 1). Two nits for the linearisation with `proof/transforms`
(findings 2 and 3).

The definitions are the agreed ones, the four main theorems are about the
solver's own function with no hypothesis beyond the run, every deliverable of
the plan with Revision 2 is present and none is weaker, the head builds from a
clean export with no warning, and the soundness branch's scratch goes through
unchanged against the final statements.

## Evidence

In `docs/process/proof-phase-one/impl-review-scratch/`. Run from the worktree
root with `nix develop -c lake env lean <file>` after `nix develop -c lake build`.

| File | Contents | Result |
|---|---|---|
| `Statements.lean`, `.out` | definitions against the plan's text; the four main theorems, the rest of Part C and the interface restated and closed with the library theorem; two uses; axioms; a walk over all declarations of the nine touched files; the reading path of the main theorems | no error |
| `Negative.lean`, `.out` | negative control: two over-strong statements and a wrong `phaseOneFinish` | three errors, as intended |
| `compare_statements.py`, `.out` | every declaration of `scratch/All.lean` (before Part 6) and every `theorem` of the plan and of plan review round 1, against the library text by name | see section 2 |
| `PhaseTwoOnPhaseOne.lean`, `.out` | the soundness planner's `PhaseTwo.lean.in` against this library | no output |
| `SoundOnLibrary.lean`, `.out` | `PhaseTwo`, `Sound`, `Termination`, `Axioms` parts of the soundness scratch with no prelude and no `PhaseOneLib`. Compiled in a trial merge with transforms, not in this worktree | eight axiom lines, no error |
| `LeMaxVar.lean` | finding 3: `le_maxVar` from the two transforms lemmas. Compiled in the trial merge, not in this worktree | exit 0, no output |

Outside the worktree, in the session's temporary directory: a `git archive`
export of 969ac82, and a clone with a trial merge of 969ac82 and 6c62f9f.
Nothing was written in the worktree outside `impl-review-scratch/` and this
file (`lake build` wrote to the git-ignored `.lake/`). The untracked
`docs/process/proof-sound-check/` is not mine; I did not read or change it. No git write was made
in this repository; reading `lean-sound` and `lean-transforms` was read-only.

## Findings

### 1. should-fix: the module doc of `PhaseOne.lean` promises a theorem that is not there

- **Location:** `Proofs/PhaseOne.lean:39-40`.
- **Evidence:** "The same four theorems hold for `findFeasibleSolution`"
  follows the block that lists `_none`, `_some`, `_error` and
  `exists_dict_findFeasibleSolutionReserving_ok`. Section `NoReserved`
  (`:245-271`) has `findFeasibleSolution_none`, `_some`,
  `_objective_mem_iff`, `_error`. There is no
  `exists_dict_findFeasibleSolution_ok`. The plan's "same four" meant the
  four with `_objective_mem_iff`, before Revision 2 added the fourth main
  theorem.
- **Proposed change:** replace the sentence by "The first three, and
  `_objective_mem_iff`, hold for `findFeasibleSolution`, which reserves no
  id." Or add the theorem, which is one term (it closes in
  `Statements.lean`, part 3):

  ```lean
  theorem exists_dict_findFeasibleSolution_ok (cs : List PolyConstraint) :
      ∃ (z : Var) (d : Dict), d.Feasible z ∧ z ∈ d ∧
        ∀ fuel, (∃ r, simplexPivot fuel z d = .ok r) →
          ∃ o, findFeasibleSolution fuel cs = .ok o :=
    exists_dict_findFeasibleSolutionReserving_ok ∅ cs
  ```

  I prefer the doc change: nothing uses the `findFeasibleSolution` form.

### 2. nit: `Linear.lean` is the one textual conflict with `proof/transforms`

- **Evidence:** trial merge of 969ac82 and 6c62f9f. Both branches append
  import lines at the same place. `MapLemmas.lean` merges by itself;
  `LinearExpr.lean` is not edited here.
- **Proposed change:** at linearisation keep both sets, the five phase-one
  lines then `Nonneg`, `Transforms`, `Preprocess`. With that the merged
  library builds (52 jobs, no warning) and `lake build Test` passes
  (18 jobs).

### 3. nit: the proof of `le_maxVar` repeats `le_max?_getD` of the transforms branch

- **Location:** `Proofs/PhaseOneStart.lean:476-492`.
- **Evidence:** lines `:486-492` are, step for step, the proof of
  `le_max?_getD` in the transforms branch's `MapLemmas.lean`, and `:484` is
  its `mem_collectAllVars` (`Nonneg.lean`). This was foreseen (plan review
  round 1, point 5); it is the only duplication between the two branches.
  There is no clash of names: the merged library builds.
- **Proposed change:** none on this branch. After linearisation the proof
  becomes (`LeMaxVar.lean`, compiled in the trial merge); the statement
  stays:

  ```lean
    refine le_max?_getD (TreeSet.mem_union_iff.mpr (h.imp_right fun hc => ?_))
    exact (mem_collectAllVars [] cs v).mpr (Or.inr hc)
  ```

## 1. Definitions

- `NonnegSolution` is the agreed proposition by `rfl`.
- `FeasibleSystem.Represents` has the seven agreed fields, in order, with
  `coeff_objective_eq_zero`; built from them and projected back to them.
- `phaseOneStart` and `phaseOneFinish` equal a copy of the plan's text by
  `rfl`. `runPhaseOne_eq` closes its statement.
- `IsPhaseOneStart` is equivalent to its eight agreed fields.
- The helpers (`stripRows`, `phase1System`, `RemoveInv`, `IsStd`,
  `WellShaped`, `artCoeff`, `IsRow`, `dictRow`, `SlackCompat`, `RowCompat`,
  `tableauOf`) are the plan's forms, by `rfl` or by fields.
- Doc comments: `phaseOneStart`, `phaseOneFinish`, `IsPhaseOneStart` and all
  eleven helpers end "For the proofs of the phase-one files only."; the
  module docs of the four files that define them say so too. I read every
  doc comment of the five files and of the shared additions against the
  statement under it. Finding 1 is the only false one.
- Reading path (`Statements.lean`, part 5): of the proof files, the
  statements of the four main theorems depend only on `NonnegSolution`,
  `FeasibleSystem.Represents`, `Dict.Sat`, `Dict.WellFormed`,
  `DictValue.value`, `Dict.Feasible`, `Dict.FeasiblePoint` and `coeff`. No
  helper definition is among them.

## 2. Statements

- The four main theorems, restated with implicit binders and again with
  every name in full, close with the library theorems. The function is
  `Linear.Simplex.findFeasibleSolutionReserving` of `Solver/TwoPhase.lean`;
  the only hypothesis is the run.
- `phaseOneStart_ok`, `phaseOneStart_spec`, `phaseOneFinish_some`, `_none`,
  `_error` (both conjuncts) and `_objective_mem_iff` close as agreed. So do
  the other Part C deliverables and the four `findFeasibleSolution`
  corollaries.
- By text: of 107 scratch declarations 85 are word for word in the library.
  The 13 that differ are the agreed changes (no `SimplifyFacts` or
  `StartFacts` hypothesis, the stronger `phaseOneFinish_error`, the binder
  of `mem_ofList_iff`, universes) and binders written out. The 9 missing are
  scaffolding (`SimplifyFacts`, `StartFacts`, `startFacts`, `main_*`),
  `PolyConstraint.holds_congr`, `foldlM_eq_ok_forall_mem` (out of scope) and
  `exists_nonnegSolution_of_nonneg_on`, which is in no plan section. Of the
  plan's 100 theorems only `holds_congr` is missing, as Revision 2 item 5
  says.
- The implementors' six check files rerun on the head: exit 0, output equal
  to the committed `.out` files.
- Deviations: every declaration of the five files that is in neither the
  scratch nor the plan is one the reports list (9 in `PhaseOneFinish`, 4 in
  `PhaseOneRows`, 2 in `PhaseOneStart`, 2 and the corollaries in `PhaseOne`,
  2 lookup lemmas in `Dict.lean`). `WellShaped.holds_iff` in
  `PhaseOneRows.lean` and `Dict.sat_insert_update` in the `InsertErase`
  section are sensible. None weakens a statement.

## 3. No cheating

- Whole-word search of `Linear/` for `sorry`, `axiom`, `native_decide`,
  `unsafe`, `partial`, `admit`, `implemented_by`, `extern`, `opaque`,
  `csimp`: no match. The only `set_option` is `autoImplicit false`.
- `git diff proof/simplify-system...HEAD` outside `docs/`: the five new
  files, the four shared proof files and `Linear.lean`. The solver, the spec
  files, `LinearExpr.lean` and `Test/` are untouched.
- Axioms: the four main theorems and a sample of 13 show at most `propext`,
  `Classical.choice`, `Quot.sound`. The walk covers all 415 declarations of
  the nine touched modules: standard axioms only, none an axiom, opaque,
  unsafe or partial.
- Clean export of 969ac82: `lake build` passes, 46 jobs; `lake build Test`
  passes, 18 jobs; no warning or error line.

## 4. Usability for the soundness branch

Yes, unchanged.

- The four statements of its `PhaseOneLib.lean.in` are the library's.
- `PhaseTwo.lean.in`, through the text of `make_on_phase_one.py` (my copy is
  byte-identical to the planner's `PhaseTwoOnPhaseOne.lean`), compiles
  against this head with no output.
- In the trial merge with transforms, `PhaseTwo`, `Sound`, `Termination` and
  `Axioms` compile with `import Linear` alone, without the prelude and
  without `PhaseOneLib`. The eight axiom lines equal its `All.out`. So
  `solve_sound` and `terminates_of_simplexPivot` go through on the real
  phase-one library.

## 5. Shared files and quality

- The additions to `Dict.lean`, `Feasible.lean` and `ExceptLemmas.lean` are
  in named sections with one "Contents" bullet each; `mem_ofList_iff` is
  directly before `mem_keysSet` with no bullet, as agreed.
- Clashes with `proof/transforms` (6c62f9f): findings 2 and 3, nothing else.
- Style, in the five new files and the shared additions: no bare `simp`, no
  `@[simp]`, no `classical`; `grind` 16 times, in `PhaseOneRows` and
  `PhaseOneFinish`; each solver function is unfolded in
  one or two named lemmas. Two lines pass 100 characters, both the solver's
  error string.
- Build time: each of the five files elaborates in under 0.4 s.

## Not checked

- Proof robustness was judged by reading, not by a toolchain change.
- The trial merge is a merge, not the rebase the linearisation will be; the
  conflict and the build result should be the same, but I did not rebase.
