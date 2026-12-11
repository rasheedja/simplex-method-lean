# Lean stage 1 report: mirror of Haskell commit `67ac229`

For `impl-brief-lean.md`, stage 1, on branch
`mirror/phase-one-unbounded-is-impossible`.

## Outcome

Done, and every check of the stage passes. `runPhaseOne` throws `.impossible`
where it answered "infeasible" for a run of `simplexPivot` that reports
"unbounded". One helper lemma changes its statement. No statement of a main
theorem changes. No recorded Haskell output and no test changes.

Nothing is committed: no git write was made. Six tracked files are modified in
the worktree.

Five things need the orchestrator's eye; they are under "Where I departed from
the plan, and what to know".

## What changed

| File | Change |
|---|---|
| `Linear/Simplex/Solver/TwoPhase.lean` | `runPhaseOne`, the `none` branch on the result of `simplexPivot`: `pure none` becomes `throw (.impossible "findFeasibleSolution: Objective is unbounded in phase one. …")`, with the Haskell's two-line comment |
| `Linear/Simplex/Proofs/PhaseOneDefs.lean` | the same edit in `phaseOneFinish`, the copy of that text; `runPhaseOne_eq` still closes by `rfl` |
| `Linear/Simplex/Proofs/PhaseOneFinish.lean` | `phaseOneFinish_of_none` states the error and not `.ok none` (statement, proof and doc comment); the doc comment of `phaseOneFinish_cases` gains "and the run is not unbounded" |
| `Linear/Simplex/Proofs/PhaseOne.lean` | module doc, "The errors": the list gains "objective is unbounded in phase one" |
| `README.md` | the mirrored commit is `67ac229`, the ported commit `2da3c6f`; the four passages of "Agreement with the Haskell library" the plan lists |
| `docs/process/port-two-phase/haskell-expected/README.md` | "Rerun and compare" names "the commit the root `README.md` names"; one comment line (departure 3 below) |

The code, statement and proof edits were made with the planner's
`scratch/lean_c1.py`. Their added and removed lines are exactly those of
`scratch/c1.diff`. The prose is mine.

The "Objective RHS is positive" part of the Haskell commit has no Lean edit,
as the brief says: the Lean already has `else if row.constant < 0 then pure
none else throw …` there.

Size: `Linear/` +26 −12 in four files; with the two READMEs +51 −32 in six.

## Where I departed from the plan, and what to know

1. **The Haskell output was recorded from an export of commit `67ac229`, not
   from the working tree of `hs-followups`.** That worktree has `67ac229` as
   its head but holds uncommitted edits to `ChangeLog.md`, `README.md`,
   `src/Linear/Simplex/Solver/TwoPhase.hs` and the test file (the next Haskell
   stage, on branch `fix/optimal-map-without-objective-row`). Running there
   would have recorded the wrong source. I exported the commit with `git
   archive 67ac229` into my session scratch directory and ran `nix develop
   <hs-followups> -c cabal repl …` from the export. The export's `src` has
   `type Var = Natural`, no `unless` import and the new message.
2. **README, the paragraph of known differences.** The plan's sentence is in,
   word for word: "Variable ids are `Nat`; the Haskell has `Natural` (at the
   ported commit it had `Int`)." It replaced "Among them: variable ids are …",
   so I moved the introduction one sentence down, as "Among the differences
   that remain: division by zero …". Left under "Among them:", the paragraph
   would have listed as a difference what the plan says is no longer one.
3. **One line the plan does not list.** In
   `haskell-expected/README.md`, "Random systems", the comment `# from hs-fix`
   is now `# from the Haskell checkout`. The planned edit removes the sentence
   that introduced the name `hs-fix`, which left this line pointing at nothing.
4. **Not edited, and slightly stale:** the header comments of the six `.ghci`
   scripts still say "Run from the Haskell checkout (hs-fix)". The plan does
   not list them and I did not touch the recording scripts at this stage.
5. **Commit `67ac229` is on no remote branch.** `git branch -r --contains
   67ac229` in the Haskell repository prints nothing; the commit is the head of
   the local branch `fix/phase-one-unbounded-is-impossible`. The README now
   says "commit `67ac229` of https://github.com/rasheedja/simplex-method
   (branch `fix/phase-one-unbounded-is-impossible`, not yet merged when this
   was written)", which a reader can only follow once the branch is pushed.
   Also, the README now points at `docs/process/followups/`, which is
   untracked.

One addition, so that a README sentence is true as written: the plan adds "The
runs were recorded again at the mirrored commit" to a bullet that counts 378
runs, of which 77 come from `docs/process/port-algorithm/haskell-expected/`.
The plan reruns only the five scripts of `port-two-phase`. I also reran
`util.ghci` and `step0.ghci`; both print exactly the recorded output.

## Verification

Run on the edited tree, in a clean copy (the tracked files of the worktree,
no `.lake`), and on a clean export of `HEAD` (`b487869`) as the parent. Both
copies were built from nothing; no Lake cache directory exists on this
machine.

| Check | Result |
|---|---|
| `lake build`, clean directory | success, 64 jobs, no Lean warning (`lean-stage1/build.log`) |
| `lake build Test`, clean directory | success, 76 jobs, no Lean warning (`lean-stage1/build-test.log`) |
| Banned words (`sorry`, `axiom`, `native_decide`, `unsafe`, `partial`; step 1 of `proof-total/checks.sh`) | no hit |
| Kernel-level inventory, parent against head | 0 removed, 0 added, 4 changed: `phaseOneFinish` (value), `phaseOneFinish_of_none` (statement), `runPhaseOne` (value), and one generated auxiliary (`lean-stage1/invdiff-base-head.out`) |
| The six main theorems in the inventory | same line, same statement hash, in parent and head: `solve_sound`, `solve_correct`, `twoPhaseSimplexTotal_sound`, `twoPhaseSimplexTotal_agrees`, `exists_fuel_twoPhaseSimplex_eq_ok`, `twoPhaseSimplex_error` |
| `#print axioms` of the six | each `[propext, Classical.choice, Quot.sound]` (`lean-stage1/SixAxioms.lean`, `six-axioms.out`) |
| `proof-total/Axioms.lean` | prints exactly `proof-total/axioms.out` |
| Files not to be edited | `git diff --stat HEAD` is empty over `Spec.lean`, `SpecSanity.lean`, `SpecTermination.lean`, `SpecTerminationSanity.lean`, `Types.lean`, `Util.lean`, `Proofs/Termination.lean`, `Solver/Total.lean`, the five files of `Test/`, `Test.lean`, `Linear.lean`, the build configuration, and the `.out`, `.ghci` and `gen_tests.py` files of `haskell-expected` |
| Recording scripts at `67ac229` | `solver`, `functions`, `fuel`, `gaps`, `errors`: each output is byte for byte the recorded `.out`; nothing on stderr but nix's own lines. So no `.out` file changes |
| `gen_tests.py --check` | "TwoPhase.lean matches: 301 blocks, 327 guards" |
| `gen_total_tests.py --check` | "Test/Total.lean: 20 guards, identical to the generator's output" |
| Guard counts | `Test/TwoPhase.lean` 327, `Test/Util.lean` 77, `Test/Total.lean` 20 |
| 600 random systems | the Haskell at `67ac229` prints 600 blocks, identical to the planner's `random-base.out`; the Lean check on the 600 guards made from them prints nothing |
| README claims | `67ac229` is the head of `fix/phase-one-unbounded-is-impossible` and five commits after `2da3c6f`; 404 guards = 327 + 77; 378 runs = 301 + 77; 8 blocks in `fuel.out`; 26 = 327 − 301 |
| New lines over 100 columns | three, all the string literal of the message |

The inventory of the head is byte for byte the planner's
`scratch/inventory-c1.out`, the parent's is `scratch/inventory-base.out`, and
the difference listing is `scratch/invdiff-base-c1.out`. The listing is the one
the plan shows for this change.

The only "warning" in either build log is nix's "Git tree … is dirty". The
test log also has the `info:` output of the `#eval` in `Test/Readme.lean`,
as it does on the parent.

Not run: `leanchecker` (the brief does not ask for it at a stage end) and the
generator's mutation check (the plan asks for it at change 3 only).

## What the proofs needed

Only `phaseOneFinish_of_none`, as the plan says. `phaseOneFinish_cases` closes
the case "`simplexPivot` answered `none`" with
`IsPhaseOneStart.not_unbounded` and never reads what the branch returns, so
`phaseOneFinish_none`, `phaseOneFinish_error`, `runPhaseOne_error`,
`findFeasibleSolutionReserving_error` and `twoPhaseSimplex_error` compile
unchanged. So does `runPhaseOne_refines` of `Proofs/Fuel.lean`.

I read the other prose of the phase-one files, `Proofs/Fuel.lean`,
`Proofs/Sound.lean`, `Proofs/Termination.lean` and the solver's module doc for
sentences the change makes false, and found none beyond the two the plan
lists. The doc comment of `findFeasibleSolutionReserving`, "`none` means the
system is infeasible", stays true.

## Files kept

`docs/process/followups/lean-stage1/`: `build.log`, `build-test.log`,
`invdiff-base-head.out`, `SixAxioms.lean`, `six-axioms.out`. The two
inventories are not kept, since they equal the planner's in `scratch/`. The
build copies and the Haskell export are in my session scratch directory, not in
the worktree; the worktree has no `.lake`.

## Proposed commit message

The plan's, unchanged:

```
feat: mirror the Haskell's error for an unbounded phase-one objective

- runPhaseOne throws .impossible where it answered "infeasible" for a run of
  simplexPivot that reports "unbounded"; phase one never takes the branch
- The README names the mirrored Haskell commit
```
