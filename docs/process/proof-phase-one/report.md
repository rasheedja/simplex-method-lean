# Report: `proof/phase-one` implementation

Implementor X, final stage (commit 7), on bab42c3. No git writes.

**Done.** Phase one is proved to give true answers. For every constraint list
`cs`, reserved set `reserved` and fuel:

- `findFeasibleSolutionReserving` answering `none` means no assignment that is
  non-negative at every variable satisfies `cs`;
- answering `some fs` comes with `fs.Represents reserved cs`, the dictionary
  form phase two needs, and with it a solution of `cs`;
- the only error is `.outOfFuel`;
- phase one answers with every fuel with which its one run of `simplexPivot`
  answers (`exists_dict_findFeasibleSolutionReserving_ok`, the form
  termination needs).

No main theorem has a hypothesis other than the run itself. No statement of
the plan is weakened. No algorithm, spec or test file is edited.

This stage added `Proofs/PhaseOne.lean` (Part C), the import line, and the
branch-wide checks. Parts 0, Defs and B are my stages 1 and 2; Part A is
implementor Y's.

## Verification

All on the working tree at bab42c3 plus this stage's files.

| Check | Result |
|---|---|
| `nix develop -c lake clean`, then `nix develop -c lake build` | passes, 46 jobs, no Lean warning or error |
| `nix develop -c lake build Test` | passes, 18 jobs, no Lean warning or error |
| `grep -rnwE "sorry\|axiom\|native_decide\|unsafe\|partial" Linear/` | no match |
| `impl-check/Statements.lean` | exit 0, no output |
| `impl-check/Axioms.lean` > `axioms.out` | exit 0; see below |
| `impl-check/Stage1Check.lean`, `Stage2Check.lean`, `StageY1Check.lean`, `StageY2Check.lean`, rerun on the merged head | each exit 0, no error or warning |
| Lines over 100 characters in the five phase-one files | two, both the solver's error string (`PhaseOneDefs.lean:212`, `PhaseOneFinish.lean:681`; `TwoPhase.lean:358` has the same line) |

The only line with "warning" in the build output is nix's "Git tree is dirty".

**Axioms** (`docs/process/proof-phase-one/axioms.out`, 133 lines). It prints
the axioms of 122 named declarations: the 14 lemmas this branch added to the
library files and every `theorem`, `def`, `abbrev` and `structure` of the five
phase-one files. 117 show `[propext, Classical.choice, Quot.sound]`, three
`[propext, Quot.sound]`, two `[propext]`. The completeness walk at the end
covers every declaration Lean recorded for the modules, auxiliary ones
included:

```
The five phase-one files: checked 138 theorems and 45 other declarations
Dict, Feasible, ExceptLemmas and MapLemmas: checked 206 theorems and 26 other declarations
all depend on at most propext, Classical.choice, Quot.sound
```

**Statements** (`impl-check/Statements.lean`). It restates, as the plan and
the review print them, and closes with the library declaration:
`NonnegSolution`; `Represents` and `IsPhaseOneStart` as the conjunction of
their fields; `runPhaseOne_eq`; `exists_nonnegSolution`; `phaseOneStart_ok`,
`phaseOneStart_spec`; `phaseOneFinish_error` with both conjuncts; all of
Part C. It ends with the two uses: "feasible" gives a solution, and the
review's three-line derivation of `∃ fuel o, … = .ok o` from "`simplexPivot`
stops on every feasible dictionary with its objective row" as a hypothesis.
The statements of Parts 0, A and B are checked in the four stage files.

Not checked by me: the review's `ReviewAll.lean` sections R2 to R4 (phase two
and the assembly's `PhaseShape`) against the library. They were proved against
the scratch definitions; the library definitions are the same except for the
field name `coeff_objective_eq_zero`.

## Files of the branch

| File | Part | Lines | Stage |
|---|---|---|---|
| `Proofs/Dict.lean`, `Feasible.lean`, `ExceptLemmas.lean`, `MapLemmas.lean` | 0 | +209 | X1 |
| `Proofs/PhaseOneDefs.lean` | Defs | 276 | X1 |
| `Proofs/PhaseOneFinish.lean` | B | 803 | X2 |
| `Proofs/PhaseOneRows.lean` | A1 to A3 | 431 | Y1 |
| `Proofs/PhaseOneStart.lean` | A4, A5 | 772 | Y2 |
| `Proofs/PhaseOne.lean` | C | 273 | X3 (this stage) |
| `Linear.lean` | | +5 imports | |

2555 lines in the five new files, against the review's estimate of 2700 to
3050 for the whole branch.

This stage's changes: `Linear/Simplex/Proofs/PhaseOne.lean` (new),
`Linear.lean` (+1 line), `docs/process/proof-phase-one/axioms.out`,
`impl-check/Axioms.lean`, `impl-check/Statements.lean`, this report.

## Final statements: the definitions a reader has to trust

`Proofs/PhaseOneDefs.lean`.

```lean
def NonnegSolution (cs : List PolyConstraint) (y : Assignment) : Prop :=
  (∀ v, 0 ≤ y v) ∧ ∀ c ∈ cs, c.Holds y

structure FeasibleSystem.Represents (fs : FeasibleSystem) (reserved : TreeSet Var)
    (cs : List PolyConstraint) : Prop where
  feasible : Dict.Feasible fs.objectiveVar fs.dict
  coeff_objective_eq_zero : ∀ (v : Var) (row : DictValue), fs.dict[v]? = some row →
    coeff row.varMapSum fs.objectiveVar = 0
  fresh : ∀ v, (v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) →
    v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar
  artificial_not_mem : ∀ a ∈ fs.artificialVars, a ∉ fs.dict
  artificial_not_key : ∀ (v : Var) (row : DictValue), fs.dict[v]? = some row →
    ∀ a ∈ fs.artificialVars, a ∉ row.varMapSum
  extend : ∀ y, NonnegSolution cs y →
    ∃ x, Dict.FeasiblePoint fs.objectiveVar (fs.dict.erase fs.objectiveVar) x ∧
      ∀ v, v ∉ fs.slackVars → v ∉ fs.artificialVars → v ≠ fs.objectiveVar → x v = y v
  restrict : ∀ x, Dict.FeasiblePoint fs.objectiveVar (fs.dict.erase fs.objectiveVar) x →
    ∀ c ∈ cs, c.Holds x

theorem FeasibleSystem.Represents.exists_nonnegSolution {fs : FeasibleSystem}
    {reserved : TreeSet Var} {cs : List PolyConstraint} (h : fs.Represents reserved cs) :
    ∃ y, NonnegSolution cs y
```

The definitions for the proofs only (`phaseOneStart`, `phaseOneFinish`,
`IsPhaseOneStart`, and `runPhaseOne_eq` that ties the first two to the
solver) are in `stage1-report.md` in full.

## Final statements: Part C, `Proofs/PhaseOne.lean`

`namespace Linear.Simplex`. Implicit throughout: `{fuel : Nat}`,
`{reserved : TreeSet Var}`, `{cs : List PolyConstraint}`.

### `runPhaseOne`

```lean
-- added, not in the plan; the only statement of the file that mentions a
-- definition of the proofs
theorem exists_isPhaseOneStart_runPhaseOne_eq (reserved : TreeSet Var) {cs : List PolyConstraint}
    (hcs : contradictingConstantConstraints cs = []) :
    ∃ start, IsPhaseOneStart reserved cs start ∧
      ∀ fuel, runPhaseOne fuel reserved cs = phaseOneFinish fuel start

theorem runPhaseOne_some (hcs : contradictingConstantConstraints cs = []) {fs : FeasibleSystem}
    (h : runPhaseOne fuel reserved cs = .ok (some fs)) : fs.Represents reserved cs

theorem runPhaseOne_none (hcs : contradictingConstantConstraints cs = [])
    (h : runPhaseOne fuel reserved cs = .ok none) (y : Assignment) : ¬ NonnegSolution cs y

theorem runPhaseOne_error (hcs : contradictingConstantConstraints cs = []) {err : SolverError}
    (h : runPhaseOne fuel reserved cs = .error err) : err = .outOfFuel
```

### `findFeasibleSolutionReserving`

```lean
theorem findFeasibleSolutionReserving_eq_of_nil (hcs : contradictingConstantConstraints cs = []) :
    findFeasibleSolutionReserving fuel reserved cs = runPhaseOne fuel reserved cs

theorem findFeasibleSolutionReserving_eq_of_ne_nil
    (hcs : contradictingConstantConstraints cs ≠ []) :
    findFeasibleSolutionReserving fuel reserved cs = .ok none

theorem findFeasibleSolutionReserving_none
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok none) (y : Assignment) :
    ¬ NonnegSolution cs y

theorem findFeasibleSolutionReserving_some {fs : FeasibleSystem}
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok (some fs)) :
    fs.Represents reserved cs

theorem findFeasibleSolutionReserving_objective_mem_iff {fs : FeasibleSystem}
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok (some fs)) :
    fs.objectiveVar ∈ fs.dict ↔ fs.artificialVars ≠ []

theorem findFeasibleSolutionReserving_error {err : SolverError}
    (h : findFeasibleSolutionReserving fuel reserved cs = .error err) : err = .outOfFuel

-- added, not in the plan
theorem exists_feasible_mem : ∃ (z : Var) (d : Dict), d.Feasible z ∧ z ∈ d

-- Revision 2 item 3, as the review states it
theorem exists_dict_findFeasibleSolutionReserving_ok (reserved : TreeSet Var)
    (cs : List PolyConstraint) :
    ∃ (z : Var) (d : Dict), d.Feasible z ∧ z ∈ d ∧
      ∀ fuel, (∃ r, simplexPivot fuel z d = .ok r) →
        ∃ o, findFeasibleSolutionReserving fuel reserved cs = .ok o
```

### `findFeasibleSolution`

```lean
theorem findFeasibleSolution_none (h : findFeasibleSolution fuel cs = .ok none) (y : Assignment) :
    ¬ NonnegSolution cs y

theorem findFeasibleSolution_some {fs : FeasibleSystem}
    (h : findFeasibleSolution fuel cs = .ok (some fs)) : fs.Represents ∅ cs

theorem findFeasibleSolution_objective_mem_iff {fs : FeasibleSystem}
    (h : findFeasibleSolution fuel cs = .ok (some fs)) :
    fs.objectiveVar ∈ fs.dict ↔ fs.artificialVars ≠ []

theorem findFeasibleSolution_error {err : SolverError}
    (h : findFeasibleSolution fuel cs = .error err) : err = .outOfFuel
```

The module doc of `PhaseOne.lean` has the paragraph on the nine "impossible"
sites and names `exists_dict_findFeasibleSolutionReserving_ok` as the form
the termination branch uses (Revision 2 item 3).

## Final statements: Parts 0, A and B

Each stage report has the statements of its part verbatim, and a check file
that restates them from the plan. All four check files pass on the merged
head (see "Verification").

| Part | File | Statements in | Checked by |
|---|---|---|---|
| 0, Defs | library files, `PhaseOneDefs.lean` | `stage1-report.md` | `Stage1Check.lean` |
| B | `PhaseOneFinish.lean` | `stage2-report.md` | `Stage2Check.lean` |
| A1 to A3 | `PhaseOneRows.lean` | `stageY1-report.md` | `StageY1Check.lean` |
| A4, A5 | `PhaseOneStart.lean` | `stageY2-report.md` | `StageY2Check.lean` |

The interface between the halves, as used here:

```lean
theorem phaseOneStart_ok (reserved : TreeSet Var) (cs : List PolyConstraint) :
    ∃ start, phaseOneStart reserved cs = .ok start

theorem phaseOneStart_spec {reserved : TreeSet Var} {cs : List PolyConstraint}
    {start : FeasibleSystem} (hcs : contradictingConstantConstraints cs = [])
    (h : phaseOneStart reserved cs = .ok start) : IsPhaseOneStart reserved cs start

theorem phaseOneFinish_error (h : IsPhaseOneStart reserved cs start) {err : SolverError}
    (hrun : phaseOneFinish fuel start = .error err) :
    err = .outOfFuel ∧
      simplexPivot fuel start.objectiveVar (phase1System start) = .error .outOfFuel
```

## Deviations

No statement of the plan is weakened or changed in any part.

### This stage (Part C)

1. **One bridge lemma, `exists_isPhaseOneStart_runPhaseOne_eq`.** The scratch
   opens `runPhaseOne` with `runPhaseOne_eq` and `bind_eq_ok` in each of the
   three `runPhaseOne_*` theorems and again in `_objective_mem_iff`, and the
   review's proof of `exists_dict_…_ok` does it a fifth time. Here it is done
   once: there is a start state that satisfies `IsPhaseOneStart`, does not
   depend on the fuel, and on which `runPhaseOne` is `phaseOneFinish`. Each of
   the five proofs is then two or three lines. That the start state is fixed
   before the fuel is what `exists_dict_…_ok` needs.
2. **`exists_feasible_mem`** replaces the review's `feasible_dummy`. It is the
   same one-row dictionary, stated as an `∃` and proved with
   `Dict.Feasible.insert_objective` on the empty dictionary, without the two
   case splits and bare `simp`s of the review's proof.
3. **The four `findFeasibleSolution` corollaries are terms**, each the
   `Reserving` theorem at `(reserved := ∅)`. The plan had not proved them in
   scratch.

### Earlier stages, in one place

Details and reasons are in the stage reports.

- **Stage 1.** Two lookup lemmas added to `Dict.lean`
  (`Dict.getElem?_erase_eq_some_iff`, `Dict.getElem?_insert_eq_some_iff`).
  `Dict.sat_insert_update` is in the new `insert`/`erase` section, not the
  `extend` section. `PhaseOneDefs.lean` holds no helper definition.
- **Stage 2.** B7 goes through `phaseOneFinish_cases` (the four outcomes,
  proved once). The field `restrict` of `represents_of_removeInv` is split
  off into `exists_sat_of_sat_erase_stripRows`. Nine lemmas added in
  `PhaseOneFinish.lean`.
- **Stage Y1.** `WellShaped.holds_iff` is in `PhaseOneRows.lean`. Four lemmas
  added there.
- **Stage Y2.** Two lookup lemmas added in `PhaseOneStart.lean`;
  `pairwise_forall_mem` is stated for any universe.

## Lemmas added to the library

To existing files, all in stage 1 (statements in `stage1-report.md`):

| File | Lemmas |
|---|---|
| `Proofs/Dict.lean` | `DictValue.value_update_of_coeff_eq_zero`; `Dict.getElem?_erase_eq_some_iff`, `Dict.getElem?_insert_eq_some_iff`; `Dict.sat_erase_iff`, `Dict.sat_insert_iff`, `Dict.Sat.erase`, `Dict.sat_erase_of_not_mem`; `Dict.WellFormed.erase`, `Dict.WellFormed.insert`; `Dict.sat_insert_update` |
| `Proofs/Feasible.lean` | `Dict.Feasible.erase`, `Dict.Feasible.insert_objective` |
| `Proofs/ExceptLemmas.lean` | `foldlM_eq_ok_of_forall_mem` |
| `Proofs/MapLemmas.lean` | `mem_ofList_iff` |

General lemmas that sit in a phase-one file and could move if a second user
turns up:

- `DictValue.value_withoutKeys_of_assignment_eq_zero`,
  `DictValue.value_withoutKeys` (`PhaseOneFinish.lean`) belong with
  `DictValue.value` in `Dict.lean`.
- `exists_feasible_mem` (`PhaseOne.lean`) is about `Dict.Feasible` alone and
  could sit in `Feasible.lean`. The termination branch may want it.
- `pairwise_forall_mem`, `max?_getD_bounds` (`PhaseOneStart.lean`) belong in
  `MapLemmas.lean`; Revision 2 item 5 kept them out of it for this branch.
- After the transforms branch lands, the proof of `le_maxVar` becomes its
  `le_max?_getD` and `mem_collectAllVars`; the statement stays.

`LinearExpr.lean` is not edited. `holds_congr` is `SpecSanity.holds_congr`
at all four sites (one in `PhaseOneFinish.lean`, three in
`PhaseOneStart.lean`).

## What was hard

Nothing blocked in any of my stages; the scratch proofs carry over. The work
was the style, and three things took thought.

- **Lookups in a changed dictionary.** The scratch cases on
  `TreeMap.getElem?_insert` and `TreeMap.getElem?_erase` and closes with a
  bare `simp` in many proofs. Stating the rows of `d.insert v row`,
  `d.erase v` and `stripRows ks d` once, as `…_eq_some_iff` lemmas, removed
  every one of them.
- **The outcomes of `phaseOneFinish`.** Three theorems need the same case
  analysis. Listing the four outcomes once (`phaseOneFinish_cases`) made the
  stronger error theorem of Revision 2 a two-line reading of one outcome,
  where the review's version had to redo the cases.
- **`rcases … with rfl` after a second hypothesis of the same name.** In
  `Dict.WellFormed.insert` a substitution reintroduced the original lookup
  hypothesis and shadowed the one just obtained. The fix is a different name.

Three notes of the plan's "Things the scratch work ran into" did not apply in
library style: the `show … = phase1System start from rfl` step is not needed
(`phase1System` is an `abbrev`), `(-1 : Rat)⁻¹` did not come up in my parts,
and no lookup was simplified with a membership hypothesis in context.

## For the next branches

- **Phase two** starts from `findFeasibleSolutionReserving_some` and the
  fields of `Represents`; the review's R2 and R3 are the proofs to port. The
  field is `coeff_objective_eq_zero`. `Dict.Feasible.insert_objective` and
  `Dict.sat_insert_iff` are the two Part 0 lemmas it needs for its own
  objective row.
- **Termination** uses `exists_dict_findFeasibleSolutionReserving_ok` and
  needs no definition of the proofs. The last `example` of
  `impl-check/Statements.lean` is the use.
- **The assembly** gets `PhaseShape.none`, `.some`, `.fresh`, `.feasible`
  from the three main theorems and `exists_nonnegSolution` (the review's R4).
- `phaseOneStart`, `phaseOneFinish`, `IsPhaseOneStart`, `stripRows`,
  `phase1System`, `RemoveInv` and the Part A helpers are for the phase-one
  files only. No main theorem mentions them.
- The planner's `scratch/All.lean` and the reviewer's `ReviewAll.lean` no
  longer compile against the library: they define names the library now has.
