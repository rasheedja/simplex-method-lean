# Lean stage 2 report: the theorems about a further objective

For `impl-brief-lean.md` (change 4), stage 2, on branch
`mirror/transforms-in-result` at `2db4457` (the commit of stage 1).

## Outcome

Done, and every check of the stage passes. `Proofs/FurtherObjective.lean`
proves that the three steps for a further objective give a true answer, and
says what the two stored values are. It adds 13 theorems and no definition.
No existing statement changes, and no existing proof is edited. The plan and
the code agree: I found no point where they differ, and I departed from the
plan nowhere.

Nothing is committed: no git write was made. Three tracked files are modified
and three files are new. **The three new files are untracked, so the commit
has to add them**: `Linear/Simplex/Proofs/FurtherObjective.lean`, and
`AxiomsFurther.lean` and `axioms-further.out` under
`docs/process/transforms-in-result/`. The README cites the last two.

Three things for the orchestrator are under "What to know".

## What changed

| File | Change | Lines |
|---|---|---|
| `Linear/Simplex/Proofs/FurtherObjective.lean` | new: the planner's `scratch/new/FurtherObjective.lean`, copied whole | +289, of which the module doc is 71 |
| `Linear.lean` | imports it after `Proofs/Sound.lean` | +1 |
| `Linear/Simplex/Proofs/Sound.lean` | module doc, "What is not proved": `Sound` does not mention the two new fields, and where they are dealt with. Comments only | +4 −1 |
| `README.md` | the bullet on the two fields points to the new subsection; the subsection "A further objective"; two bullets of "What is not proved" | +44 −2 |
| `docs/process/transforms-in-result/AxiomsFurther.lean` | new: asks Lean for the statements and the axioms of the four theorems the README names | +19 |
| `docs/process/transforms-in-result/axioms-further.out` | new: its output, recorded with the plan's command | 51 lines |

How it was made: `lean_c4.py <worktree> recipe`, then `lean_c4.py <worktree>
docs2`, then a clean build, then

```
nix develop -c lake env lean docs/process/transforms-in-result/AxiomsFurther.lean \
  > docs/process/transforms-in-result/axioms-further.out
```

Nothing was typed by hand.

## Comparison with the planner's second-commit tree

The 890 tracked files outside `docs/process/transforms-in-result/` and the
three new files were compared with `scratch/lean/l4` of the planner. 892 of
the 893 are byte for byte the same. The one that differs is `README.md`, in
the one line that holds `59b3d1a` where the planner's copy holds `<H4>`.
Neither tree has a file the other lacks, the records of this change apart.
`axioms-further.out` is byte for byte the planner's `axioms-further-l4.out`.

## Verification

On the edited worktree. The parent is `HEAD` (`2db4457`); its inventory was
taken in the worktree before the edit, from a build that was up to date.
Files named without a path are in
`docs/process/transforms-in-result/scratch/stage2/`.

| Check | Result |
|---|---|
| `.lake/build` deleted, then `nix develop -c lake build` | success, 66 jobs, all built, no Lean warning (`build.log`) |
| `nix develop -c lake build Test` | success, 78 jobs, no Lean warning (`build-test.log`) |
| Banned words (`sorry`, `axiom`, `native_decide`, `unsafe`, `partial`; step 1 of `proof-total/checks.sh`) | no hit |
| The six main theorems in the kernel-level inventory | same line, same statement hash, in parent and head (`six-statements.out`) |
| `#print axioms` of the six | each `[propext, Classical.choice, Quot.sound]` (`six-axioms.out`) |
| `proof-total/Axioms.lean` | prints exactly `proof-total/axioms.out` |
| The four new theorems the README names | `axioms-further.out`: its last four lines name `propext`, `Classical.choice` and `Quot.sound` only, for `twoPhaseSimplex_transforms_originalVars`, `twoPhaseSimplex_further_optimal`, `twoPhaseSimplex_further_keys`, `twoPhaseSimplex_further_unbounded` |
| Inventory, parent against head | 0 removed, 13 added, 0 changed: the listing of the plan, line for line (`invdiff-parent-head.out`). All 1903 constants of the parent have the same line in the head; the 13 added are theorems of `Proofs/FurtherObjective.lean` |
| `Spec.lean`, `SpecTermination.lean` | byte for byte the files of `HEAD` and of `24cdc5d` |
| Other files the stage must not touch | `git diff --stat HEAD` is empty over the two sanity files, `Types.lean`, `Util.lean`, `Solver/`, every file of `Proofs/` except `Sound.lean`, `Test/`, `Test.lean`, `port-two-phase/` (the `.ghci` scripts, the `.out` files and `gen_tests.py`), `port-algorithm/`, `proof-total/` and the build configuration (`file-checks.out`) |
| `Proofs/Sound.lean` | `check_comments_only.py`: "comments only (206 lines of code, identical)" |
| Lines over 100 columns in the new file and the new lines of `Linear/` | none |
| The new file | 13 theorems, each with a doc comment; no definition, no `@[simp]` |
| `gen_tests.py --check` | "TwoPhase.lean matches: 317 blocks, 343 guards" |
| `gen_total_tests.py --check` | "Test/Total.lean: 20 guards, identical to the generator's output" |
| Guard counts | `Test/TwoPhase.lean` 343, `Test/Util.lean` 77, `Test/Total.lean` 20 |
| "Rerun and compare", on a new `git archive` export of `59b3d1a` | the five scripts print exactly the recorded `.out` files; so do `util.ghci` and `step0.ghci` of `port-algorithm` (`haskell-rerun.out`) |
| 600 random systems | the Haskell prints 600 blocks; Lean on the 600 guards made from them reports no error, exit 0 (`random-lean.out`) |
| Mutation check of the generator | 302 guards that must fail, 302 errors from Lean (`mutate.out`) |
| README claims with a number or a name | the statement shown is the statement of `twoPhaseSimplex_further_optimal` in `Proofs/FurtherObjective.lean`, verbatim; the two files of `docs/process/transforms-in-result/` it names exist; the other three theorems it names exist; `IsOptimal` and `IsUnbounded` are definitions of `Spec.lean`; the first guard is still the guard `simple-1` of `Test/Total.lean`; 420 = 343 + 77; no `<H4>` (`readme-claims.out`) |

The only "warning" in either build log is nix's "Git tree … is dirty".

One check beyond the plan's list. The README says "The result of
`twoPhaseSimplexTotal` is such a `result`, for some fuel
(`exists_fuel_twoPhaseSimplex_eq_ok`)". `DocClaims.lean` states the four
theorems for `twoPhaseSimplexTotal dm objs cs` in place of `result` and
proves each in one line from the theorem of `Proofs/FurtherObjective.lean`
and `exists_fuel_twoPhaseSimplex_eq_ok`. It compiles, and the four depend on
the three standard axioms (`doc-claims.out`).

Not run: `leanchecker` (neither the brief nor the plan asks for it here).

## Reading the diff as an implementor

I read the new file, the README's new text and the sentence added to
`Proofs/Sound.lean` against the code. Every sentence is true at this commit.
What I checked on purpose:

- The module doc of the new file: "apply the transforms to the objective, in
  the order `preprocess` does". `transformObjectives` of
  `Proofs/Transforms.lean` is `objs.map (fun obj => transforms.foldr
  applyTransformToObjective obj)`, and `preprocess_append_singleton` closes
  with it.
- "As in `Proofs/Sound.lean`: no lemma here is `@[simp]` … This file adds no
  definition." `Sound.lean` states the same conventions, and the inventory
  shows 13 theorems and nothing else.
- "`twoPhaseSimplex_transforms_originalVars` says what the two stored values
  are … whether or not the problem is feasible." Its statement has no
  hypothesis on `result.feasibleSystem`.
- The README's "The Haskell tests check both": the Haskell suite at
  `59b3d1a` has the twelve pinned problems and the property over 300 cases,
  which compare the three steps with a call with both objectives.
- The three "not proved" points of the module doc match the statements:
  each of the three theorems takes the outcome of the further run as a
  hypothesis (`hrun`), none compares it with another run, and each has
  `hobj`.

## What to know

1. **One sentence of the new module doc is looser than the code, and I left
   it.** "How it is proved" says that "the theorems of `Proofs/PhaseTwo.lean`
   and `Proofs/Preprocess.lean` apply to the longer list as they are". The
   proofs call `isOptimalNonneg_of_optimizeFeasibleSystem_eq_ok` and
   `isUnboundedNonneg_of_optimizeFeasibleSystem_eq_ok`, which are in
   `Proofs/Sound.lean` and restate `optimizeFeasibleSystem_optimal` and
   `_unbounded` of `Proofs/PhaseTwo.lean` in two lines each. The sentence is
   true of what is used, through those two lemmas. The plan says to copy the
   file whole, so I did not edit it.
2. **Commit `59b3d1a` is still on no remote branch**, as in stage 1.
3. **Scratch.** `docs/process/transforms-in-result/scratch/stage2/` is
   untracked and holds the logs and outputs named above (about 17 kB). The
   Haskell export, its `dist-newstyle`, the 600 random blocks, the generated
   `Random.lean` and mutation files and the two inventories were deleted; the
   inventories are byte for byte the planner's `inventory-l4a.out` and
   `inventory-l4.out`. There is no `build` directory and no `.lake` under
   `docs/`. The worktree's own `.lake/build`, which git ignores, holds the
   build of the edited tree.

## Proposed commit message

The plan's, unchanged:

```
feat: prove the recipe for a further objective sound

- An objective over the original variables, transformed by the stored list,
  optimised over the returned feasible system and mapped back by postprocess,
  gets a true answer (Proofs/FurtherObjective.lean)
- twoPhaseSimplex_transforms_originalVars says what the two stored values are
- Record the axioms of the four theorems the README names
```
