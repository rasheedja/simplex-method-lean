# Lean stage 1 report: the mirror of Haskell commit `59b3d1a`

For `impl-brief-lean.md` (change 4), stage 1, on branch
`mirror/transforms-in-result` at `b047bcc`.

## Outcome

Done, and every check of the stage passes. `SimplexResult` has the fields
`transforms` and `originalVars`, and `twoPhaseSimplex` fills them in at its
two results. No statement of a main theorem changes. The plan and the code
agree: I found no point where they differ, and I departed from the plan
nowhere.

Nothing is committed: no git write was made. Twelve tracked files are
modified in the worktree. Stage 2 is not started.

Four things for the orchestrator are under "What to know".

## What changed

| File | Change | Lines |
|---|---|---|
| `Linear/Simplex/Types.lean` | imports `Std.Data.TreeSet`; `SimplexResult` moves below `VarTransform` and gains the two fields, each with a doc comment | +19 −8 |
| `Linear/Simplex/Solver/TwoPhase.lean` | `twoPhaseSimplex` fills the two fields in at both results; its doc comment gives the three steps and their condition | +20 −5 |
| `Linear/Simplex/Proofs/Sound.lean` | `exists_reserved_twoPhaseSimplex_iff` and `twoPhaseSimplex_eq_ok_cases` name the two fields in the results they spell out; one sentence added to each doc comment. No proof changes | +24 −6 |
| `Linear/Simplex/SpecSanity.lean` | seven constructions of a `SimplexResult` gain `, [], ∅` | +11 −7 |
| `Linear/Simplex/SpecTerminationSanity.lean` | five constructions gain `, [], ∅` | +7 −4 |
| `Test/Support.lean` | `VarTransform` before `SimplexResult` in the list of derived `BEq` instances | +2 −2 |
| `docs/process/port-two-phase/haskell-expected/gen_tests.py` | renders the two fields of a recorded `SimplexResult` | +2 |
| `haskell-expected/solver.out`, `fuel.out` | recorded again at `59b3d1a`: 122 and 5 result lines gain the two fields | regenerated |
| `Test/TwoPhase.lean`, `Test/Total.lean` | written by the two generators: 137 and 20 guards gain the two fields | regenerated |
| `README.md` | the mirrored commit and branch, the guard shown, the bullet on the two fields, `varSet`, "What is not proved", `Std.TreeSet` | +23 −15 |

`Linear/` is +81 −30 in five files, the size the plan gives.

How it was made, in this order:

1. `lean_c4.py <worktree> core`.
2. `git archive 59b3d1a` of `hs-followups` into
   `docs/process/transforms-in-result/scratch/h4`, and from there
   `nix develop <hs-followups> -c cabal repl -v0 lib:simplex-method` on each of
   the five `.ghci` scripts. The five outputs were copied over the recorded
   `.out` files. `59b3d1a` is the head of `feat/transforms-in-result`, and
   that worktree was clean.
3. `gen_tests.py`, then `gen_total_tests.py`.
4. `lean_c4.py <worktree> docs1 59b3d1a`.

No expected value was typed or edited by hand.

## Comparison with the planner's first-commit tree

All 890 tracked files outside `docs/process/transforms-in-result/` were
compared with `scratch/lean/l4a` of the planner. 889 are byte for byte the
same. The one that differs is `README.md`, in one line: it holds `59b3d1a`
where the planner's copy holds the placeholder `<H4>`. Neither tree has a
file the other lacks.

The Haskell output is the planner's too: the five `.out` files and the 600
random systems printed by the export of `59b3d1a` are byte for byte
`haskell-out/h4/*.out` and `random-h4.out` of the planner's scratch.

## Verification

On the edited worktree. The parent is `HEAD` (`b047bcc`), whose code is that
of `24cdc5d`; its inventory was taken in the worktree before the edit.

| Check | Result |
|---|---|
| `.lake/build` deleted, then `nix develop -c lake build` | success, 64 jobs, all built, no Lean warning (`build.log`) |
| `nix develop -c lake build Test` | success, 76 jobs, no Lean warning (`build-test.log`) |
| Banned words (`sorry`, `axiom`, `native_decide`, `unsafe`, `partial`; step 1 of `proof-total/checks.sh`) | no hit |
| `proof-total/Axioms.lean` | prints exactly `proof-total/axioms.out` |
| `#print axioms` of the six main theorems | each `[propext, Classical.choice, Quot.sound]` (`SixAxioms.lean`, `six-axioms.out`) |
| The six main theorems in the kernel-level inventory | same line, same statement hash, in parent and head (`six-statements.out`) |
| Inventory, parent against head | 0 removed, 2 added, 24 changed of which 11 generated auxiliaries: the listing of the plan, line for line (`invdiff-parent-head.out`) |
| `Spec.lean`, `SpecTermination.lean` | byte for byte the files of `HEAD` and of `24cdc5d` |
| Other files not to be edited | `git diff --stat HEAD` is empty over `Util.lean`, `Proofs/Termination.lean`, `Solver/Total.lean`, every file of `Proofs/` except `Sound.lean`, `Test/Util.lean`, `Test/Readme.lean`, `Test.lean`, `Linear.lean`, the six `.ghci` scripts, `port-algorithm/`, and the build configuration |
| The two sanity files | the constructions of a `SimplexResult` in the files of `HEAD` are at the lines the plan lists (7 and 5); the edited files have `, [], ∅⟩` 7 and 5 times; with `, [], ∅` taken out again they equal the files of `HEAD` up to white space; every changed line is a line of the plan's diff (`sanity-files.out`) |
| New lines over 100 columns in `Linear/` and `Test/Support.lean` | none |
| Recorded output against `24cdc5d` | `solver.out` 122 lines changed, `fuel.out` 5, `functions.out`, `gaps.out`, `errors.out` unchanged. Each changed line is the old line with `, transforms = […], originalVars = fromList […]` before its closing brace, and these are all the `result: SimplexResult` lines of the two files |
| "Rerun and compare" | the five `.out` files in the tree are the bytes the export of `59b3d1a` printed; nothing on stderr but nix's own line |
| `gen_tests.py --check` | "TwoPhase.lean matches: 317 blocks, 343 guards" |
| `gen_total_tests.py --check` | "Test/Total.lean: 20 guards, identical to the generator's output" |
| Guard counts | `Test/TwoPhase.lean` 343, `Test/Util.lean` 77, `Test/Total.lean` 20; the two fields are in 137 and 20 expected values |
| 600 random systems | the Haskell at `59b3d1a` prints 600 blocks; Lean on the 600 guards made from them reports no error, exit 0 (`random-lean.out`) |
| Mutation check of the generator | 302 guards that must fail, 302 errors from Lean (`mutate.out`) |
| `grep '<H4>' README.md` | nothing; nor in `Linear/`, `Test/` or `haskell-expected/` |
| README claims with a number or a name | `59b3d1a` is the head of `feat/transforms-in-result`; the guard shown is the guard `simple-1` of `Test/Total.lean`, verbatim; the second code block is `Test/Readme.lean`; 420 = 343 + 77; 394 = 317 + 77; 8 blocks in `fuel.out`; 26 = 343 − 317; `varSet` is a helper of `Test/Support.lean`; `docs/process/transforms-in-result/` exists and is tracked (`readme-claims.out`) |

The only "warning" in either build log is nix's "Git tree … is dirty". The
test log has the `info:` output of the `#eval` in `Test/Readme.lean`, which
now prints the two fields.

Three checks beyond the plan's list:

- **Each new field is compared by the guards.** The generator's mutation
  changes the first number of an expected value, which for a feasible result
  is in `feasibleSystem`. So I changed only `originalVars`, then only
  `transforms`, in every regenerated guard: 137 errors in `Test/TwoPhase.lean`
  and 20 in `Test/Total.lean`, each time (`mutate-fields.out`). This repeats
  what the plan reviewer did.
- **The doc sentences this stage writes were run** (`DocClaims.lean`, nine
  guards, all pass). For `x1 ≥ 2`, `x1 ≤ 5`: the stored transforms are what
  `preprocess` returns and the stored variables what `collectAllVars` returns;
  the three steps give `Min x1` the outcome it has in a call with both
  objectives; for `Max x1 + x2`, where `x2` is not a variable of the problem,
  the three steps answer "optimal" at `x1 = 5` while a call with both
  objectives says "unbounded". An infeasible problem returns both fields
  filled in.
- **The two scripts of `port-algorithm/haskell-expected/`** (`util.ghci`,
  `step0.ghci`) were rerun at `59b3d1a` and print exactly the recorded output.
  The plan reruns the five scripts of `port-two-phase` only; the README says
  of all 394 runs that they "were recorded again at the mirrored commit".

Not run: `leanchecker` (neither the brief nor the plan asks for it here).

## Reading the diff as an implementor

I read every changed line outside the regenerated files, and searched
`Linear/`, `Test/` and the two READMEs for prose about what a result holds.
Every sentence is true at this commit. Three that I checked on purpose:

- `Types.lean`: "the Haskell declares it after `ObjectiveResult`". In
  `Types.hs` of `59b3d1a`, `ObjectiveResult` is at line 40, `SimplexResult` at
  51 and `VarTransform` at 169.
- `Solver/TwoPhase.lean`: "with any other variable the answer can be wrong".
  Run in Lean, above.
- The module docs of `Proofs/Sound.lean` and `Solver/Total.lean` still say
  that nothing is claimed about the contents of `feasibleSystem` beyond
  `none`/`some`. That stays true. They do not mention the two new fields; the
  plan adds that sentence to `Sound.lean` in the second commit.

## What to know

1. **Commit `59b3d1a` is on no remote branch.** `git branch -r --contains
   59b3d1a` in `hs-followups` prints nothing. The README names the commit and
   the branch `feat/transforms-in-result` on GitHub, which a reader can follow
   only once the branch is pushed.
2. **The run was interrupted once**, when the machine slept, after the build
   and the inventory checks. On resuming I confirmed that the worktree showed
   the same twelve modified files, that `HEAD` was still `b047bcc`, and that
   both `lake build` targets were up to date, before running the remaining
   checks.
3. **The worktree's own `.lake/build` holds the build of the edited tree.**
   It is ignored by git. The parent's inventory was taken from a build of the
   unedited tree in the same place, before the edit; it is byte for byte the
   planner's `inventory-l3.out`, and the head's is `inventory-l4a.out`.
4. **Scratch.** `docs/process/transforms-in-result/scratch/stage1/` is
   untracked and holds the logs and outputs named above (about 20 kB). The
   Haskell export, its `dist-newstyle`, the copies of the Haskell output, the
   generated `Random.lean` and mutation files and the two inventories were
   deleted. There is no `build` directory and no `.lake` under `docs/`.

## Proposed commit message

The plan's, with the hash in place of `<H4>`:

```
feat: mirror the transforms and the original variables in SimplexResult

- SimplexResult gains transforms and originalVars; twoPhaseSimplex fills them
  in. The results the two sanity files build gain the two fields
- No main theorem changes its statement; two lemmas of Proofs/Sound.lean that
  spell out the result of a run name the two fields
- Regenerate the 137 guards of twoPhaseSimplex and the 20 of the total solver
  from the Haskell at 59b3d1a
```
