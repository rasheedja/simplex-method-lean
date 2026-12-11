# Lean stage 2 report: mirror of Haskell commit `e335e38`

For `impl-brief-lean.md`, stage 2, on branch
`mirror/optimal-map-without-objective-row`, parent `e3d21f8`.

## Outcome

Done, and every check of the stage passes. `displayResults` drops the row of
the objective variable, so the map of an `.optimal` outcome holds variable
values only. Four theorems change their statement and one is deleted, as the
plan lists. No statement of a main theorem changes. Eleven guards are
regenerated from the Haskell output at `e335e38`; the count stays 327.

Nothing is committed: no git write was made. Sixteen tracked files are mine;
they are listed below. Stage 3 is not started.

**Two things in the worktree are not mine, and one of them needs a decision
before the next commit.** See "Not mine" below.

## What changed

| File | Change |
|---|---|
| `Linear/Simplex/Solver/TwoPhase.lean` | `displayResults` excludes `objectiveVar :: slackVars ++ artificialVars` and maps each row to its constant; it loses its first parameter. `displayResults.restoreSign` and `displayResults.valueOf` are deleted. The doc comments of `displayResults` and `optimizeFeasibleSystem` carry the Haskell's sentences |
| `Linear/Simplex/Proofs/PhaseTwo.lean` | `exists_displayResults_eq_optimal`, `optimizeFeasibleSystem_eq_ok_optimal`, `optimizeFeasibleSystem_optimal`: statements and proofs. Module doc: the statement in the code block, the section on what "optimal" says, item 4 of "How the proofs are organised" |
| `Linear/Simplex/Proofs/Sound.lean` | `isOptimalNonneg_of_optimizeFeasibleSystem_eq_ok` asks for the keys of its own objective only; its proof and its one call site |
| `Linear/Simplex/Proofs/Nonneg.lean` | `feasibleNonneg_of_nonneg_of_ne` deleted. Module doc: the first of the two reasons under "Non-negative on the mentioned variables", the entry in "Contents", the intro and one bullet of the bridge section |
| `Linear/Simplex/Proofs/Preprocess.lean` | two comments no longer give the objective variable as the example of a key that is no variable of the transformed problem. Comments only |
| `README.md` | the mirrored commit is `e335e38`, on branch `fix/optimal-map-without-objective-row` |
| `haskell-expected/solver.out`, `fuel.out`, `gaps.out` | recorded again at `e335e38` |
| `Test/TwoPhase.lean` | written by `gen_tests.py` from those files: 11 guards change |
| `haskell-expected/*.ghci` (six files) | the header line "Run from the Haskell checkout (hs-fix):" becomes "Run from a checkout of the Haskell library at the commit the root README.md names:" |

`haskell-expected` is `docs/process/port-two-phase/haskell-expected`.

The code, statement and proof edits were made with the planner's
`scratch/lean_c2.py`. Their added and removed lines are exactly those of
`scratch/c2.diff`. The module-doc prose is mine.

Size: `Linear/` +62 −106 in five files; all sixteen files +96 −140. Of the
`Linear/` lines, the planner's code diff is +46 −80. The plan says "46 lines
added, 77 removed" for it; 80 is what `c2.diff` holds.

## The statements that changed

As the plan shows them; each is in `scratch/c2.diff`.

- `exists_displayResults_eq_optimal`: speaks of every variable. The reported
  map, read as an assignment, is 0 at the objective variable and at a slack or
  artificial variable, and the basic solution elsewhere.
- `optimizeFeasibleSystem_eq_ok_optimal`: only the arguments of
  `displayResults`.
- `optimizeFeasibleSystem_optimal`: concludes `NonnegSolution cs (assignmentOf
  m)` where it had "the constraints hold, and the point is non-negative off the
  objective variable". Stronger.
- `isOptimalNonneg_of_optimizeFeasibleSystem_eq_ok`: its hypothesis is on the
  keys of its own objective, where it was on every objective of the list.
  Stronger.
- `feasibleNonneg_of_nonneg_of_ne`: deleted; nothing uses it.

`Proofs/Fuel.lean` and `Proofs/Termination.lean` compile unchanged.

## Verification

Run on the edited tree in a clean copy (the tracked files of the worktree, no
`.lake` at its root) and on a clean export of `e3d21f8` as the parent.

| Check | Result |
|---|---|
| `lake build`, clean directory | success, 64 jobs, no Lean warning (`lean-stage2/build.log`) |
| `lake build Test`, clean directory | success, 76 jobs, no Lean warning (`lean-stage2/build-test.log`) |
| Banned words (`sorry`, `axiom`, `native_decide`, `unsafe`, `partial`) in `Linear`, `Linear.lean`, `Test`, `Test.lean` | no hit |
| Kernel-level inventory, parent against head | 4 removed (the two definitions, the deleted theorem, one generated auxiliary), 0 added, 6 changed: the listing of the plan (`lean-stage2/invdiff-base-head.out`) |
| The six main theorems in the inventory | same line, same statement hash, in parent and head |
| `#print axioms` of the six | each `[propext, Classical.choice, Quot.sound]` (`lean-stage2/SixAxioms.lean`, `six-axioms.out`) |
| `proof-total/Axioms.lean` | prints exactly `proof-total/axioms.out` |
| Files not to be edited | `git diff --stat HEAD` is empty over `Spec.lean`, `SpecSanity.lean`, `SpecTermination.lean`, `SpecTerminationSanity.lean`, `Types.lean`, `Util.lean`, `Proofs/Termination.lean`, `Proofs/Fuel.lean`, `Solver/Total.lean`, `Test/Total.lean`, `Test/Util.lean`, `Test/Support.lean`, `Test/Readme.lean`, the build configuration, `gen_tests.py`, `functions.out`, `errors.out` and `docs/process/port-algorithm` |
| Recording scripts at `e335e38` | `solver.out` differs from the stage-1 file in 7 lines, `fuel.out` in 6, `gaps.out` in 2; `functions.out` and `errors.out` are unchanged. All five are byte for byte the planner's `scratch/haskell-out/c2/` |
| `util.ghci`, `step0.ghci` at `e335e38` | each prints exactly its recorded output |
| `gen_tests.py --check` | "TwoPhase.lean matches: 301 blocks, 327 guards" |
| `Test/TwoPhase.lean` against the parent | 11 lines removed, 11 added; the same lines as `scratch/c2-tests.diff` |
| `gen_total_tests.py --check` | "Test/Total.lean: 20 guards, identical to the generator's output" |
| Guard counts | 327, 77, 20 |
| 600 random systems | the Haskell at `e335e38` prints exactly what it printed at `67ac229`; the Lean check on the 600 guards prints nothing |
| README claims | `e335e38` is the head of `fix/optimal-map-without-objective-row` and six commits after `2da3c6f`; the counts of the README did not move |
| New lines over 100 columns in `Linear/` | none |

The inventory of the head is byte for byte the planner's
`scratch/inventory-c2.out`, and the parent's is `scratch/inventory-c1.out`.

The only "warning" in either build log is nix's "Git tree … is dirty".

**The script headers.** I edited the six headers after the first recording
run, then ran the six scripts again as edited. The five `.out` files in the
worktree are what the edited scripts print, and `random.ghci` prints the same
600 blocks as before the edit. In each `.ghci` file the diff is that one line.

**How the Haskell was run.** From an export of the commit (`git archive
e335e38`) in my session scratch directory, with `nix develop <hs-followups> -c
cabal repl …`, as in stage 1.

Not run: `leanchecker`, and the generator's mutation check (the plan asks for
it at change 3 only).

## The prose

I rewrote the passages the plan lists and no others. I searched `Linear/`,
`Test/` and the two READMEs for other sentences about the objective variable in
a reported map, about the removed definitions, or about "non-negative off the
objective variable", and found none that the change makes false. Three that
stay true and stay as they are:

- `Proofs/PhaseTwo.lean`, "The two hypotheses": "phase two would also run on
  an objective that mentions the objective variable, and what it then answers
  says nothing about the problem". True until stage 3.
- `Proofs/PhaseOneDefs.lean`: "A feasible point of a dictionary may be negative
  at the objective variable". It is about points of a dictionary, not about
  the reported map.
- The guard `reserved-2b` now expects `.optimal (varLitMap [])`. It is what the
  Haskell prints at `e335e38`, and it is the wrong answer change 3 removes, as
  the plan notes.

Where the plan gives the sense and not the words, this is what I wrote:

- `Proofs/PhaseTwo.lean`, the section is now headed "What "optimal" says" and
  reads: "The reported map `m` holds values of variables only: read as an
  assignment it is 0 at `fs.objectiveVar` and at every slack and artificial
  variable. So `assignmentOf m` is a `NonnegSolution` of `cs`, the notion the
  competitors `y` are stated with, and that is what
  `optimizeFeasibleSystem_optimal` says."
- `Proofs/Nonneg.lean`: "The two forms are not the same statement: a point
  that is feasible in the sense of the specification says nothing about the
  variables the problem does not mention." I dropped "and neither can replace
  the other" with the bullet that was its first half: a point that is
  non-negative everywhere is non-negative on the mentioned variables
  (`feasibleNonneg_of_nonneg`).

## Not mine

1. **Files under `docs/process/followups/amendment-scratch/` are changing in
   this worktree while I work.** When I last looked, `git status` showed nine
   modified and twenty untracked paths there, and the count was still growing.
   I touched none of them. A commit of this stage made
   with `git add -A` would take them. My sixteen files are exactly the ones in
   the table above; `git diff --stat -- Linear README.md Test
   docs/process/port-two-phase` lists them and nothing else. Untracked and
   mine: this report and `docs/process/followups/lean-stage2/`.
2. **The stage-1 commit `e3d21f8` tracks build output.** It holds 825 files
   under `docs/process/followups/amendment-scratch/`, 586 of them inside
   `build/a/.lake/` (`.olean`, `.ilean`, `.c`, trace and hash files).
   `.gitignore` ignores only `/.lake` at the root. I did not change this: it
   needs a git write, and whether to rewrite `e3d21f8` or remove the files in a
   later commit is yours to decide.
3. A `.lake` directory appeared at the root of the worktree at 13:49:11,
   before my first build of this stage (13:49:58, in my scratch directory). I
   did not make it and left it; git ignores it.

## Still open from stage 1

Commit `e335e38` is on no remote branch (`git branch -r --contains e335e38`
prints nothing), so the README's "commit `e335e38` of
https://github.com/rasheedja/simplex-method" can be followed only once the
branch is pushed.

## Files kept

`docs/process/followups/lean-stage2/`: `build.log`, `build-test.log`,
`invdiff-base-head.out`, `SixAxioms.lean`, `six-axioms.out`. The build copies
and the Haskell export are in my session scratch directory.

## Proposed commit message

The plan's, with one bullet added for the headers you asked for:

```
feat: mirror the result map without the objective row

- displayResults drops the objective variable's row; restoreSign and valueOf
  are gone
- optimizeFeasibleSystem_optimal says the reported point is a solution that is
  non-negative at every variable; feasibleNonneg_of_nonneg_of_ne is deleted
- Regenerate the 11 guards whose expected map held the objective variable
- The headers of the recording scripts name the commit of the root README
```
