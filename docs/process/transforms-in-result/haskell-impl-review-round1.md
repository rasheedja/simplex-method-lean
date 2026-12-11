Reviewed commit: 59b3d1a

# Implementation review, round 1: Haskell change 4, `feat/transforms-in-result`

For `review-brief.md`. Commit `59b3d1a` on `bb587b1`, in
`simplex-worktrees/hs-followups`.

## Verdict: approve

No finding asks for a change to the commit. The tree is the agreed plan's and
nothing else, every check of the brief passes, the documentation is true at
this commit, and the message is in order. Three notes follow the checks; none
is a defect of the commit.

Everything ran on `git archive` exports of `59b3d1a` and `bb587b1` under
`impl-review/`. No git write, nothing built in a worktree. The worktree is at
`59b3d1a` with a clean status, and no file in it is newer than the brief.

## 1. The committed tree is the plan's and nothing else

| Check | Result |
|---|---|
| Export of `bb587b1` plus the final `hs_c4.py all`, against the export of `59b3d1a` | identical, every file byte for byte (`diff -r`) |
| Against the tree I reviewed in round 2 | one difference: the README sentence of N2, which now reads "For `x1 >= 2` and `x1 <= 5` again, a first call …", as proposed |
| Files in the commit | the seven the plan names: `Types.hs`, `TwoPhase.hs`, the three test modules, `README.md`, `ChangeLog.md`. No mode change, `git diff --check` clean |
| Sizes | source +28 −9, tests +295 −32, docs +81 −3, as the plan gives them |

N1 of round 2 is about the Lean branch and does not touch this commit.

## 2. The suite and the wrong implementations

`cabal test` at the commit: **378 examples, 0 failures**, no GHC warning
(`test.log`).

Each wrong implementation fails the suite (`mutants.out`, `mut-*.log`):

| Wrong implementation | Failures | Among the tests that fail |
|---|---|---|
| 1. infeasible result with `[]` for the transforms | 2 | the two "are filled in" tests |
| 2. infeasible result with an empty set | 3 | the same, and "when the problem is infeasible" |
| 3. feasible result with the list reversed | 2 | the literal pin; the declare-a-variable test |
| 4. feasible result, variables of the constraints only | 2 | the property; the declare-a-variable test |
| 5. feasible result, variables of the transformed problem | 14 | |
| 6. feasible result with `[]` | 14 | |
| 7. feasible result without the `AddUpperBound` entries | 2 | the literal pin; the declare-a-variable test |
| 8. infeasible result, variables of the constraints only | 1 | "are filled in when phase one finds the problem infeasible" |

The counts are the planner's.

**The declare-a-variable test fails for a wrong implementation.** Besides
rows 3, 4 and 7, two more aimed at it:

| Wrong implementation | Failures | Caught by |
|---|---|---|
| feasible result keeps only variables with a nonzero coefficient | 1 | the declare-a-variable test alone |
| `collectAllVars` skips keys of coefficient 0 | 4 | that test, two tests of id allocation, one property |

## 3. Format, haddock, `cabal check`, strict build, stack

| Check | Result |
|---|---|
| `fourmolu -m check` on the nine tracked `.hs` files | exit 0. Run with the file list of `git ls-tree`, since `make format-check` finds no files outside a git checkout |
| `cabal haddock all --disable-documentation` | exit 0. `Types` 23/23, `Solver.TwoPhase` 23/24 (`pivot`, as before). The same two "could not find link destinations" blocks as before the change; the links to `preprocess` and `collectAllVars` written with the module name add none |
| `cabal check` | "No errors or warnings could be found in the package." |
| `cabal build all --enable-tests --ghc-options=-Werror`, in a build directory that did not exist | exit 0; all 11 modules compiled (5 library, 6 test); no GHC warning |
| `make stack-test` (stack 3.7.1, `lts-22.44`, GHC 9.6.7) | exit 0; 378 examples, 0 failures; no GHC warning |

## 4. README, changelog, doc comments

**The README's function compiles and behaves as the text says.**
`readme_check.py` on the committed README writes the module the planner's run
wrote, byte for byte. Run on the commit (`readme.out`):

| Sentence | Run |
|---|---|
| The example prints the optimum and 29 | `fromList [(1,3 % 1),(2,4 % 1)]`, `29 % 1` |
| For `x1 >= 2`, `x1 <= 5`: `Min x1` is answered | `Optimal [(1,2)]` |
| The first guard calls `error` for a key outside `originalVars` | `Max x1 + x2`: "optimizeFurther: the objective mentions a variable the problem never had" |
| "The result is `Nothing` when the problem is infeasible" | `x1 >= 2`, `x1 <= 1`: `Nothing` for `Min x1`; the guard still fires first for `Max x1 + x2` |
| Declared with `Max x1 + 0·x2` and `0 <= x2 <= 4`, `x2` is an original variable and `Max x1 + x2` gets `x1 = 5`, `x2 = 4`, as in one call | `originalVars = {1, 2}`, `transforms = [Shift 1 3 2, AddUpperBound 2 4]`; the function and the call with both objectives both give `Optimal [(1,5),(2,4)]` |
| Changelog: for a free `x1` and `x1 <= 5`, `Max x1` came back unbounded | straight over the feasible system: `Unbounded`; through the function: `x1 = 5` |
| Changelog: the `Show` and `Read` forms hold the two fields | `read (show result) == result` |

**The rest, sentence by sentence.** The committed README, changelog and doc
comments are the texts I checked in the two plan reviews, with N2 applied. I
read them again in the commit's own diff.

- The three steps and their orders match `preprocess`,
  `unapplyTransformsToVarMap` and `postprocess` in the committed source.
- The three outcomes without the check, and "can be wrong", rest on the
  enumeration and on my random runs. Those ran on this source: it differs
  from the enumerated one in two comment lines and the order of the export
  list.
- The changelog's statements about a caller's code were measured in round 1.
  I reran the shadowing one here: the README's function gives warnings with
  neither record extension on, and none with `NamedFieldPuns` or with
  `RecordWildCards`.
- The haddock of `twoPhaseSimplex` carries the condition on the further
  objective, and the export list no longer files `collectAllVars`,
  `computeObjective`, `applyTransformToObjective` and `postprocess` under
  "Internal functions exported for testing". The set of exports is unchanged.

## 5. The commit message

| | |
|---|---|
| Form | `feat(simplex)!: …`, three bullets, a `BREAKING CHANGE:` footer. The subject is 81 characters; the branch already has one of 82 |
| Accuracy | each bullet describes what the diff does; the footer names the two new fields, the two new exported selectors and what positional code must do |
| Breaking change | marked twice, by `!` and by the footer, as in `dc67b06` |
| Trailers and tools | no co-author trailer; no tool, model or assistant is named. Author and committer are the owner |

The message does not mention the changelog bullet or the regrouped export
list. Neither needs a line.

## Notes

None of these asks for a change to `59b3d1a`.

**A. Only GHC 9.6.7 was run.** The workflow `haskell.yml` builds on GHC 9.2
to 9.12 and three operating systems, and runs on push. No other compiler of
that matrix is installed here. I see nothing in the diff that depends on the
compiler version, but the first run of the matrix is still to come.

**B. The README's function warns when pasted under an open import.** In a
module with `-Wall`, neither record extension, and
`import Linear.Simplex.Types` unqualified, `optimizeFurther` as printed gives
four `-Wname-shadowing` warnings: `transforms`, `originalVars`,
`feasibleSystem`, `outcome` (`readme.err`). It compiles, and with an import
list like the one of the README's own example there is no warning. The
existing example binds `feasibleSystem` and `objectiveResults` the same way,
and the changelog names this warning. Renaming the four bindings would lose
the match between the function and the field names in the text. I would
leave it.

**C. The plan prints one removed line cut short.** `plan.md` (line 357) and
`change4-src.diff` show the line removed from `Types.hs` as `--- Contains`.
The commit removes the full line,
`-- Contains feasibility information and results for all requested objectives.`
The `sed` of `verify.sh` that strips timestamps from diff headers also matches
a removed Haskell comment. The implementor found this; I missed it in both
plan reviews. The commit is right. Since the plan is to be committed as a
record, the orchestrator may want the pattern anchored to the header lines
(`^(---|\+\+\+) h[34]/`) and the plan regenerated first.
