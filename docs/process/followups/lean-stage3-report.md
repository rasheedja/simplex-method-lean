# Lean stage 3 report: mirror of Haskell commit `dc67b06`

For `impl-brief-lean.md`, stage 3, with the amended rule (`plan.md`
"Revision 3", `amendment.md`). Branch `mirror/reject-clashing-objective`,
parent `6d0c04a`.

## Outcome

Done, and every check of the stage passes. `optimizeFeasibleSystem` throws
`.impossible` when the objective has a nonzero coefficient on a slack,
artificial or objective variable id of the feasible system. A key with
coefficient 0 is accepted on any id.

- `optimizeFeasibleSystem_optimal` and `optimizeFeasibleSystem_unbounded` have
  no hypothesis on the objective.
- The six main theorems keep their statements. So do
  `optimizeFeasibleSystem_error`, `exists_dict_optimizeFeasibleSystem_ok` and
  `solve_terminates`.
- `Test/TwoPhase.lean` has 343 guards, from 317 recorded runs at `dc67b06`.
- The generator's mutation check fails every guard it can change, the new ones
  included.

Nothing is committed: no git write was made. Eleven tracked files are mine.

**Two departures from the amendment's text, both in wording, are below.** One
of them changes one line of `errors.out` and so one comment line of
`Test/TwoPhase.lean` against what the amendment recorded.

## What changed

| File | Change |
|---|---|
| `Linear/Simplex/Solver/TwoPhase.lean` | new `optimizeFeasibleSystem.clashingTerms` (the objective restricted to the allocated ids, then filtered to nonzero coefficients); `optimizeFeasibleSystem` checks it first and throws; doc comments of both and of `findFeasibleSolution` |
| `Linear/Simplex/Proofs/PhaseTwo.lean` | the proofs of `lean_c3.py` and `lean_amend.py`; the module doc; one section comment |
| `Linear/Simplex/Proofs/Fuel.lean` | `optimizeFeasibleSystem_refines` gets a `split` for the check |
| `Linear/Simplex/Proofs/Sound.lean` | the two restatements lose `hkeys`, with their two call sites; one paragraph of the module doc |
| `README.md` | mirrored commit `dc67b06` on `fix/reject-clashing-objective`; 420 guards (343 + 77) from 394 recorded runs; the sentence on a direct call of `optimizeFeasibleSystem` |
| `haskell-expected/solver.ghci`, `errors.ghci` | `scripts_c3.py` and `scripts_amend.py`; the header of `errors.ghci`; one section heading |
| `haskell-expected/solver.out`, `errors.out` | recorded at `dc67b06` |
| `haskell-expected/README.md` | whose blocks `errors.ghci` holds; "eight blocks" |
| `Test/TwoPhase.lean` | written by `gen_tests.py` |

`haskell-expected` is `docs/process/port-two-phase/haskell-expected`.

The code, statements, proofs and the doc comments of declarations are the
scripts': `scratch/lean_c3.py`, then `amendment-scratch/lean_amend.py`. I
checked this by applying the two scripts to a clean export of `6d0c04a` and
comparing with the worktree: the only differences are in the module docs of
`Proofs/PhaseTwo.lean` and `Proofs/Sound.lean` and in one section comment, 90
changed lines in all, which are the prose I wrote.

Size: `Linear/` +311 −130 in four files; all eleven files +654 −160.

## The module doc of `Proofs/PhaseTwo.lean`

The passages the plan and the amendment list, as I wrote them:

- **Opening paragraph.** The answers are true "for every objective"; the only
  error is running out of fuel "when every key of the objective is a reserved
  id or a variable of a constraint".
- **The code block.** `optimizeFeasibleSystem_optimal` and `_unbounded` without
  `hkeys`. After it, one sentence: with `findFeasibleSolution_some` they say
  that every answer of `findFeasibleSolution` followed by
  `optimizeFeasibleSystem` is true, whatever the objective.
- **"The two hypotheses".** `hkeys` is taken by the error theorem and the
  termination form only. Then why the two theorems about answers need nothing:
  phase two rejects an objective that has a nonzero coefficient on an
  allocated id, so a run that answered passed the check
  (`fresh_of_optimizeFeasibleSystem_eq_ok`), and `hkeys` implies that the check
  passes (`Represents.fresh_of_keys`). Then: the check is on coefficients, not
  on keys, and a key with coefficient 0 passes on any id.
- **"The errors".** Phase two has one "impossible" error of its own, the
  check; under `hkeys` it is not reached. The three others are inside
  `simplexPivot` and `pivot`.
- **"How the proofs are organised".** Item 2 keeps "reads no basic variable
  and not the objective variable" and says what that needs. Item 3 names
  `hfresh`. A new item 5 is the check, with the amendment's sentence that the
  check and the lemmas speak of coefficients. The item on
  `optimizeFeasibleSystem` taken apart counts its statements. The items after
  it are renumbered; there are eight.

Two sentences say more than a theorem of the file states, so I proved both in
a scratch file against the built library (`lean-stage3/DocClaims.lean`, which
compiles with no output):

- "On a system that phase one returned … the check is the only 'impossible'
  error a caller of phase two can meet there": with `Represents` and no
  hypothesis on the objective, an error of phase two is `.outOfFuel` or the
  check's.
- The sentence on `findFeasibleSolution` followed by `optimizeFeasibleSystem`.

The plan's wording for the first was "the one 'impossible' error a direct
caller can reach". I did not write that: a caller who builds a
`FeasibleSystem` by hand can reach the errors of `simplexPivot` and `pivot`
too. The sentence I wrote is limited to a system that phase one returned.

`Proofs/Sound.lean`, the paragraph the plan lists: "The proofs of this file do
not use that: the answers of phase two are true for every objective.
`Proofs/Termination.lean` uses it, and it needs the set to be fixed by the
problem, before the fuel is chosen."

## Departures

1. **A section heading in `errors.ghci`.** `scripts_c3.py` writes the first
   line below, and the amendment keeps it. Under the amended rule that is no
   longer exact: an objective that mentions such an id with coefficient 0 is
   accepted, and `reserved-9` and `reserved-10` record it. I wrote the second.

   ```
   ## optimizeFeasibleSystem rejects an objective that mentions an id phase one allocated
   ## optimizeFeasibleSystem rejects an objective with a nonzero coefficient on an id phase one allocated
   ```

   The heading is printed into `errors.out` and becomes a section comment of
   `Test/TwoPhase.lean`, so each differs from the amendment's scratch output
   in that one line and in nothing else. To undo it: restore the line in
   `errors.ghci`, record `errors.out` again, run `gen_tests.py`.
2. **A section comment in `Proofs/PhaseTwo.lean`.** The comment of the section
   "`optimizeFeasibleSystem`, taken apart", from `lean_c3.py`, says "The first
   two statements … The four after them say which answer of the run gives
   which answer of phase two". There are seven statements: the third is
   `fresh_of_optimizeFeasibleSystem_eq_ok`. It now reads "The third says that a
   run that answered passed the check, and the last four say …". The plan's
   "six statements" for the module doc has the same miscount; the module doc
   says seven.

Not changed, and worth knowing: the exception text still says "The objective
mentions a variable id …". It is the Haskell's text, the guards compare it
word for word, and the amendment keeps it because it is true whenever it is
thrown.

## Verification

Run on the edited tree in a clean copy (the tracked files of the worktree, no
`.lake` at its root) and on a clean export of `6d0c04a` as the parent.

| Check | Result |
|---|---|
| `lake build`, clean directory | success, 64 jobs, no Lean warning (`lean-stage3/build.log`) |
| `lake build Test`, clean directory | success, 76 jobs, no Lean warning (`lean-stage3/build-test.log`) |
| Banned words (`sorry`, `axiom`, `native_decide`, `unsafe`, `partial`) in `Linear`, `Linear.lean`, `Test`, `Test.lean` | no hit |
| Kernel-level inventory, parent against head | 2 removed, 10 added (3 generated auxiliaries), 14 changed (`lean-stage3/invdiff-base-head.out`); listed below |
| The inventory of the head | byte for byte the amendment's `amendment-scratch/inventory-a.out` |
| The six main theorems in the inventory | same line, same statement hash, in parent and head; also `solve_terminates`, `optimizeFeasibleSystem_error`, `exists_dict_optimizeFeasibleSystem_ok` |
| `#print axioms` of the six, and of the four phase-two theorems | each `[propext, Classical.choice, Quot.sound]` (`lean-stage3/SixAxioms.lean`, `six-axioms.out`) |
| `proof-total/Axioms.lean` | prints exactly `proof-total/axioms.out` |
| Files not to be edited | `git diff --stat HEAD` is empty over `Spec.lean`, `SpecSanity.lean`, `SpecTermination.lean`, `SpecTerminationSanity.lean`, `Types.lean`, `Util.lean`, `Proofs/Termination.lean`, `Solver/Total.lean`, `Test/Total.lean`, `Test/Util.lean`, `Test/Support.lean`, `Test/Readme.lean`, the build configuration, `gen_tests.py`, the other four `.ghci` scripts, `functions.out`, `fuel.out`, `gaps.out` and `docs/process/port-algorithm` |
| Recording scripts at `dc67b06` | 317 blocks. `solver.out`, `functions.out`, `fuel.out`, `gaps.out` are byte for byte the amendment's `haskell-out/a/`; `errors.out` differs from it in the one heading of departure 1. `functions.out`, `fuel.out`, `gaps.out` are unchanged from stage 2 |
| `util.ghci`, `step0.ghci` at `dc67b06` | each prints exactly its recorded output |
| `gen_tests.py --check` | "TwoPhase.lean matches: 317 blocks, 343 guards" |
| `gen_total_tests.py --check` | "Test/Total.lean: 20 guards, identical to the generator's output" |
| Guard counts | 343, 77, 20 |
| Mutation check, `gen_tests.py --mutate` | 288 guards written, 29 blocks with no number to change; 288 errors, one at each guard |
| 600 random systems | the Haskell at `dc67b06` prints exactly what it printed at `e335e38`; the Lean check on the 600 guards prints nothing |
| README claims | `dc67b06` is the head of `fix/reject-clashing-objective` and seven commits after `2da3c6f`; 420 = 343 + 77; 394 = 317 + 77; 8 blocks in `fuel.out`; 26 = 343 − 317 |
| Lines over 100 characters in `Linear/`, string literals excepted | none added |

The only "warning" in either build log is nix's "Git tree … is dirty".

**The mutation check on the new guards.** The stage adds 17 blocks
(`reserved-7a` to `-7d`, `-8a` to `-8c`, `-9a` to `-9c`, `-10a` to `-10c`,
`error-optimize-1` to `-4`) and drops `reserved-2b`. Fifteen of the 17 have a
mutant and all fifteen fail, the six of the amendment among them. Two have no
number to change: `reserved-7b` expects `.unbounded` and `reserved-7c` expects
`.optimal (varLitMap [])`. An error guard is mutated by changing its message.

**Inventory against the parent.**

```
removed: 2 (0 generated auxiliaries not shown)
  theorem  Linear.Simplex.FeasibleSystem.Represents.objectiveVar_not_mem   [Linear.Simplex.Proofs.PhaseTwo]
  theorem  Linear.Simplex.mem_signedObjective   [Linear.Simplex.Proofs.PhaseTwo]
added: 10 (3 generated auxiliaries not shown)
  theorem  Linear.Simplex.FeasibleSystem.Represents.fresh_of_keys   [Linear.Simplex.Proofs.PhaseTwo]
  theorem  Linear.Simplex.coeff_signedObjective_eq_zero   [Linear.Simplex.Proofs.PhaseTwo]
  theorem  Linear.Simplex.fresh_of_optimizeFeasibleSystem_eq_ok   [Linear.Simplex.Proofs.PhaseTwo]
  theorem  Linear.Simplex.isEmpty_clashingTerms_iff   [Linear.Simplex.Proofs.PhaseTwo]
  def      Linear.Simplex.optimizeFeasibleSystem.clashingTerms   [Linear.Simplex.Solver.TwoPhase]
  theorem  Linear.Simplex.optimizeFeasibleSystem_of_fresh   [Linear.Simplex.Proofs.PhaseTwo]
  theorem  Linear.Simplex.optimizeFeasibleSystem_of_not_fresh   [Linear.Simplex.Proofs.PhaseTwo]
changed: 14 (0 generated auxiliaries not shown)
  theorem  Linear.Simplex.FeasibleSystem.Represents.exists_feasiblePoint_phase2   [Linear.Simplex.Proofs.PhaseTwo]  statement
  theorem  Linear.Simplex.FeasibleSystem.Represents.feasible_insert_phase2ObjectiveRow   [Linear.Simplex.Proofs.PhaseTwo]  statement
  theorem  Linear.Simplex.FeasibleSystem.Represents.holds_of_feasiblePoint_phase2   [Linear.Simplex.Proofs.PhaseTwo]  statement
  theorem  Linear.Simplex.coeff_phase2ObjectiveRow_eq_zero   [Linear.Simplex.Proofs.PhaseTwo]  statement
  theorem  Linear.Simplex.isOptimalNonneg_of_optimizeFeasibleSystem_eq_ok   [Linear.Simplex.Proofs.Sound]  statement
  theorem  Linear.Simplex.isUnboundedNonneg_of_optimizeFeasibleSystem_eq_ok   [Linear.Simplex.Proofs.Sound]  statement
  def      Linear.Simplex.optimizeFeasibleSystem   [Linear.Simplex.Solver.TwoPhase]  value
  theorem  Linear.Simplex.optimizeFeasibleSystem_eq_error   [Linear.Simplex.Proofs.PhaseTwo]  statement
  theorem  Linear.Simplex.optimizeFeasibleSystem_eq_ok_of_simplexPivot_eq_ok   [Linear.Simplex.Proofs.PhaseTwo]  statement
  theorem  Linear.Simplex.optimizeFeasibleSystem_eq_ok_optimal   [Linear.Simplex.Proofs.PhaseTwo]  statement
  theorem  Linear.Simplex.optimizeFeasibleSystem_eq_ok_unbounded   [Linear.Simplex.Proofs.PhaseTwo]  statement
  theorem  Linear.Simplex.optimizeFeasibleSystem_optimal   [Linear.Simplex.Proofs.PhaseTwo]  statement
  theorem  Linear.Simplex.optimizeFeasibleSystem_unbounded   [Linear.Simplex.Proofs.PhaseTwo]  statement
  theorem  Linear.Simplex.value_phase2ObjectiveRow_of_sat   [Linear.Simplex.Proofs.PhaseTwo]  statement
```

This is the plan's listing for change 3 composed with the amendment's: the
amendment's two extra changed statements (`coeff_phase2ObjectiveRow_eq_zero`,
`value_phase2ObjectiveRow_of_sat`) and its swap of `mem_signedObjective` for
`coeff_signedObjective_eq_zero` are in it, and the theorems that stage 3 adds
appear as added with their amended statements.

**How the Haskell was run.** From an export of the commit (`git archive
dc67b06`) in my session scratch directory, with `nix develop <hs-followups> -c
cabal repl …`. The scripts were in their final state, header and heading
included, before the run.

Not run: `leanchecker`. Not done: a check that the six new guards of the
amendment fail on the unamended stage 3 in Lean. The amendment shows it for the
Haskell (the two "accepts" tests fail there); in Lean it would need a build of
the plan's stage 3 with the amended guards.

## Not mine, and still open

- `docs/process/followups/plan.md` is modified, and
  `docs/process/followups/amendment.md`, `amendment.done` and
  `amendment-scratch/` are untracked. I touched none of them. My eleven files
  are the ones `git diff --stat -- Linear README.md Test
  docs/process/port-two-phase` lists. Untracked and mine: this report and
  `docs/process/followups/lean-stage3/`.
- The `.lake` at the root of the worktree is not from my builds.
- Commit `dc67b06` is on no remote branch (`git branch -r --contains dc67b06`
  prints nothing), so the README's reference to it at the GitHub URL can be
  followed only once the branch is pushed.

## Files kept

`docs/process/followups/lean-stage3/`: `build.log`, `build-test.log`,
`invdiff-base-head.out`, `SixAxioms.lean`, `six-axioms.out`, `DocClaims.lean`.
The build copies, the mutated test file and the Haskell export are in my
session scratch directory.

## Proposed commit message

The plan's, with the two bullets the amendment rewords:

```
feat: mirror the check of the objective in optimizeFeasibleSystem

- optimizeFeasibleSystem throws .impossible when the objective has a nonzero
  coefficient on a slack, artificial or objective variable id of the feasible
  system
- The phase-two error and termination theorems keep their statements: with
  the objective's keys reserved the new branch is not reached
- optimizeFeasibleSystem_optimal and optimizeFeasibleSystem_unbounded lose the
  hypothesis on the keys of the objective: a run that answered passed the
  check
- Record the Haskell's error for four such objectives and its answers for
  objectives with a coefficient 0 on such an id, and regenerate the guards
```
