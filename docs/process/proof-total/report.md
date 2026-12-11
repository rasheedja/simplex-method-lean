# Implementation report: the final theorems and the solver without fuel (branch `proof/total`)

**Status: done.** The six deliverables of the plan are in the tree, with
Revision 2. The library now states, with no hypothesis:

```lean
theorem solve_terminates : Terminates solve                               -- Proofs/Termination.lean
theorem solve_correct : Correct solve                                     -- Proofs/Termination.lean
def twoPhaseSimplexTotal : TotalSolver :=                                 -- Solver/Total.lean
  SpecTerminationSanity.totalByDoubling solve solve_terminates solve_fuelMonotone
theorem twoPhaseSimplexTotal_sound : Sound twoPhaseSimplexTotal.toSolver  -- Solver/Total.lean
```

and `twoPhaseSimplexTotal_agrees` and `exists_fuel_twoPhaseSimplex_eq_ok`
with the plan's statements. No `sorry`. No statement or proof of an existing
theorem changed. No git write was made, so the commits are still to be cut.

There are four judgement calls, under "Where I chose". None changes a
statement.

## What was checked

The builds were run in a copy of the working tree made with `rsync` into an
empty directory, without `.lake` and `.git`. I could not use `git archive`
for it because nothing is committed. The copy was compared with the working
tree afterwards (`diff -rq` on `Linear`, `Test`, the two root modules and the
README): no difference.

| Check | Result | Output |
| --- | --- | --- |
| `nix develop -c lake build`, clean directory | success, 64 jobs, no warning | `build.log` |
| `nix develop -c lake build Test`, clean directory | success, 72 jobs, no warning | `build-test.log` |
| Whole-word search for `sorry`, `axiom`, `native_decide`, `unsafe`, `partial` in `Linear/`, `Linear.lean`, `Test/`, `Test.lean` | no hit | `checks.out`, 1 |
| `#check` of the six new declarations with their statements written out and nothing opened | accepted | `Axioms.lean`, `axioms.out` |
| `#print axioms` of `solve_terminates`, `solve_correct`, the definition `twoPhaseSimplexTotal`, and its three theorems | `propext`, `Classical.choice`, `Quot.sound` for each | `axioms.out` |
| `#print axioms` of the four earlier theorems the README names | the same three for each | `axioms.out` |
| Kernel inventory, `Inventory.lean` of the termination review, on an export of fd728b2 and on the new tree | 1,891 to 1,897 constants; 0 removed, 0 changed, 6 added | `inventory-base.out`, `inventory-head.out`, `inventory-diff.out` |
| `git diff --stat` of `Spec.lean`, `SpecSanity.lean`, `SpecTermination.lean`, `Types.lean`, `Util.lean`, `Solver/TwoPhase.lean`, `Test/TwoPhase.lean`, `Test/Util.lean`, `Test/Support.lean` and the build files, against `HEAD` and against fd728b2 | empty both times | `checks.out`, 2 |
| Diff of `SpecTerminationSanity.lean`, by word | the one sentence | `checks.out`, 4 |
| The seven edited files with every comment removed, against `HEAD` | six identical; `Proofs/Termination.lean` gains one import and the two theorems | `check_comments_only.py`, `checks.out`, 5 |
| `Test/Total.lean` against what the generator writes from `Test/TwoPhase.lean` | identical, 20 guards | `checks.out`, 6 |
| The README's example against `Test/Total.lean` | occurs once, verbatim | `checks.out`, 8 |
| The 20 guards with one number of each expected value changed | all 20 fail with "did not evaluate to `true`"; unchanged they pass | `mutation.out` |

Notes on these:

- **The inventory added exactly six constants**: the two theorems of
  `Proofs/Termination.lean`, the definition and its three theorems. The plan
  expected generated auxiliaries as well. There are none.
- **The inventory does not hash proofs.** That no existing proof changed
  rests on the comment-stripped comparison, which shows the code of the six
  other files is byte-identical after removing comments and blank lines.
- **The base of the inventory** is an export of fd728b2 (`git archive`),
  built in the session's scratch directory: 62 jobs, success. Its listing has
  1,891 lines, the number the termination review reports.
- `HEAD` is 8bce0e0, a commit that touches `docs/` only, so outside `docs/`
  it equals fd728b2.
- Besides Lake's own lines, each build log has nix's "fetching path input"
  line, which names the scratch directory, and a last line with the exit
  status, which I appended.
- In this shell `grep` is a function. Every search and count used
  `command grep` or Python.

To repeat the checks that need no build, from the repository root:

    sh docs/process/proof-total/checks.sh

and, in a built tree:

    nix develop -c lake env lean docs/process/proof-total/Axioms.lean
    nix develop -c lake env lean docs/process/proof-bland/impl-review-scratch/Inventory.lean

## What is in the tree

| File | Change |
| --- | --- |
| `Linear/Simplex/Proofs/Termination.lean` | imports `Proofs/SimplexPivotTermination.lean`; new section with `solve_terminates` and `solve_correct`; module doc and one doc comment rewritten |
| `Linear/Simplex/Solver/Total.lean` | new, 115 lines: the definition and three theorems |
| `Linear/Simplex/SpecTerminationSanity.lean` | the one header sentence |
| `Test/Total.lean` | new: 20 guards |
| `Test.lean` | imports `Test.Total` |
| `Linear.lean` | imports `Linear.Simplex.Solver.Total`, last |
| `README.md` | new |
| `Proofs/Sound.lean` | one sentence of the module doc |
| `Proofs/SimplexPivot.lean` | P2, two comment replacements |
| `Proofs/SimplexPivotTermination.lean` | findings 1 and 7 |
| `Proofs/MapLemmas.lean` | finding 2 |
| `Proofs/Bland.lean` | findings 3, 4, 5 and 6 |

Nothing else under `Linear/` or `Test/` was edited.

Written under `docs/process/proof-total/`: this report, `Axioms.lean`,
`axioms.out`, `build.log`, `build-test.log`, `checks.sh`, `checks.out`,
`check_comments_only.py`, `gen_total_tests.py`, the three inventory files and
`mutation.out`.

### The review's findings and P1 to P6

| Item | Done as |
| --- | --- |
| Finding 1 | the sentence about the evaluation is deleted |
| Finding 2 | the four lines inserted after "core has only the strict forms" |
| Finding 3 | the review's text, with the paragraph rewrapped |
| Finding 4 | "never uses that the least variable was chosen, in either selection" |
| Finding 5 | the sentence appended |
| Finding 6 | "no proof of this file mentions" |
| Finding 7 | the paragraph added after "is not in the statement" |
| P1 | the README says "404 recorded cases (327 in `Test/TwoPhase.lean`, 77 in `Test/Util.lean`)" |
| P2 | both replacements, the review's text, rewrapped |
| P3 | the code block under "What is proved" has the two new statements; the paragraph about the three definitions is kept word for word |
| P4 | the README has both points and its own "What is not proved"; the example is a guard of `Test/Total.lean` |
| P5 | the three additions to the verification, in the table above |
| P6 | the definition is the one of Revision 2 |

### The tests

`Test/Total.lean` is written by `gen_total_tests.py`. The script copies 20
`twoPhaseSimplex` guards from `Test/TwoPhase.lean` by label and makes three
textual changes to each: the function name, the fuel argument `1000` removed,
and `.ok` removed from the expected value. It does not run Lean, so no
expected value can have been recomputed.

| Group | Labels |
| --- | --- |
| The Bland cycling LP | `bland-1` |
| Optimal | `simple-1`, `made-easy-p50-1`, `polypaver-1` |
| Infeasible | `infeasible-1`, `infeasible-4` |
| Unbounded | `made-easy-p50-3` |
| Artificial variables | `made-easy-p49-1`, `two-phase-3`, `zero-objective-1` |
| Several objectives, and none | `artificial-1`, `objectives-1`, `objectives-5`, `objectives-2`, `empty-7` |
| Each transform | `shift-1`, `split-1`, `fix-1`, `upper-3`, `mixed-6` |

`simple-1` is the README's example.

## Where I chose

1. **`Proofs/Termination.lean`, the section "What is not proved".** The plan
   says to rewrite it and to keep its last paragraph. Its subject, the
   hypothesis of the conditional theorems, is now proved, so I moved that
   text under a new heading, "The hypothesis of the two conditional
   theorems", with the kept paragraph unchanged. "What is not proved" is now
   a short section about the one thing the file does not prove: how much fuel
   is enough. If the paragraph has to stay under the old heading, the two
   sections merge back by deleting one heading.
2. **`SpecTerminationSanity.lean`.** The new sentence is longer than the old
   one, so I rewrapped the paragraph it is in: four lines became six. The
   word diff in `checks.out` shows that the words that changed are the
   sentence and nothing else.
3. **The README's sentence about the 404 cases.** It has the figures of
   Revision 2, and adds that the guards about fuel are an exception. 327
   guards come from 301 recorded Haskell runs
   (`docs/process/port-two-phase/report.md`). The other 26 belong to the 8
   fuel runs and check that one unit less fuel gives no answer and that more
   changes nothing. The Haskell has no fuel and printed none of that, so
   "each compares with what the Haskell printed" would not have been true of
   them.
4. **The README's sentence about axioms** says that no theorem named there
   depends on an axiom other than the three. `Axioms.lean` checks the four
   earlier theorems the README names as well as the six new declarations, so
   that the sentence is backed for all of them.

Two smaller points. The plan's deliverable 2 lists `Solver/Total.lean` with
`solve_correct.terminates` in two proofs; with the definition of Revision 2
those proofs use `solve_terminates` and `solve_fuelMonotone`, as in the
reviewer's `TotalAlt.lean`. And `Solver/Total.lean` does not have the
reviewer's fourth theorem `twoPhaseSimplexTotal_eq_of_twoPhaseSimplex_eq_ok`,
because the plan lists three.

## The README, claim by claim

| Claim | Where it is established |
| --- | --- |
| Exact rationals; variables are `Nat` | `Types.lean`: `SimplexNum := Rat`, `Var := Nat` |
| Ports three Haskell modules, without the logging | headers of `Types.lean`, `Util.lean`, `Solver/TwoPhase.lean`; `docs/process/port-algorithm/plan.md`, rule 11 |
| The example and its result | a guard of `Test/Total.lean`, checked by the build |
| An absent variable has no bounds; a variable absent from a point is 0 | `VarDomainMap.domainOf` and `assignmentOf` in `Spec.lean` |
| `feasibleSystem` describes the solver's internal problem | doc comment of `Sound` in `Spec.lean` |
| The helpers and `BEq` instances are test-only | `Test/Support.lean` |
| The four bullets on `Sound`; an unmentioned variable's domain is ignored | `Sound` and `Feasible` in `Spec.lean` |
| The seven theorems of the table | the files named in the table; `axioms.out` |
| Bland's rule, and that the proof is specific to it | module doc of `Proofs/Bland.lean` |
| The three axioms | `axioms.out` |
| The `2 ^ N` bound and what it is not | `simplexPivot_terminates_of_varsBelow` and the module doc of `Proofs/SimplexPivotTermination.lean` |
| 404 guards, 327 and 77; 20 in `Test/Total.lean`; 8 fuel runs | `checks.out`, 7; the labels `fuel-1` to `fuel-8` |
| Where the Haskell output is recorded | `docs/process/port-algorithm/haskell-expected/`, `docs/process/port-two-phase/haskell-expected/` |
| Side-by-side runs: 105,253 and 1,411,956, byte-identical | the opening paragraphs of the two `review-round1.md` files (100,253 + 5,000 for `Util`) |
| The known differences | "Every difference found" in the same two reviews; `SolverError` in `Types.lean` |
| Lean 4.36.0, core and `Std` only, `elan` from the flake | `lean-toolchain`, `lake-manifest.json` (no packages), `flake.nix` |
| A false guard fails the build | `mutation.out` |

### Left out because the repository does not establish it

- Who wrote the Haskell library, its URL, its version and where it is
  published. The brief says it is by the same author. Nothing in the
  repository says so, so the README calls it "the Haskell library
  `simplex-method`" and no more.
- The Haskell commit the port was made from. The reviews name `7e29aee`, but
  I could not check it against anything here.
- Whether the library builds with `elan` alone, without nix. Every check in
  this repository went through `nix develop`.
- A licence. The repository has no licence file.

## Not done

- No git write. Suggested commits: the comment fixes of the review
  (`Bland.lean`, `MapLemmas.lean`, `SimplexPivot.lean`,
  `SimplexPivotTermination.lean`); then the theorems, `Solver/Total.lean`,
  the sanity sentence, the `Sound.lean` sentence, the tests and the two
  import lines; then the README; then `docs/process/proof-total/`.
- The mutation files are in the session's scratch directory and are not
  kept. `mutation.out` records what they were and the result.
- I looked for other sentences in `Linear/` that the new theorems make out of
  date (a search for "not proved", "yet", "terminat", "Bland") and found none
  outside the files the plan names.

---

# Fix round 1

**Status: done.** Everything `fix-brief-round1.md` lists is applied. No
statement, definition or proof changed, and no git write was made. One thing
about item 5 needs the orchestrator's eye: how the build without nix was
confirmed, under "The build without nix".

## What changed

| Item | File | Done as |
| --- | --- | --- |
| Finding 1 | `README.md` | the opening is the brief's text, as a paragraph of its own; "variable ids are `Nat` where the Haskell, at that commit, has `Int`" |
| Finding 2 | `README.md` | the bullet replaced; the `import Linear`-only snippet added after the list, with the sentence that `Test/Readme.lean` holds exactly these lines |
| Finding 2 | `Test/Readme.lean` (new), `Test.lean` | the snippet's seven lines and nothing else; it imports `Linear` only; `Test.lean` imports it last |
| Finding 3 | `README.md` | the review's sentence |
| Finding 4 | `README.md` | the review's two sentences |
| Finding 5 | `README.md` | the review's two sentences, and "26 further guards check" |
| Finding 6 | `README.md` | the review's description of `solve_correct` |
| Finding 7 | `gen_total_tests.py`, `Test/Total.lean`, this report | `artificial-1` moved to "Several objectives, and none"; the generator rerun; the table of groups above corrected |
| Outsider 2 | `README.md` | the `leanchecker` loop under "Building and testing" |
| Outsider 3 | `README.md` | the review's sentence, after "is ignored." |
| Outsider 4 | `README.md` | the review's sentence, after the paragraph about the tests |

No URL and no licence text was added.

Two things I added that the brief does not spell out, both in the README:

- **After the `leanchecker` loop**, two sentences: the loop gives it one
  module per call, and with two modules in one call or with the root module
  `Linear` the `leanchecker` of this toolchain crashes. I checked both here
  (exit 139 each time, exit 0 for one module). Without them a reader would
  try `leanchecker Linear` first.
- **The sentence about `Axioms.lean`** said it asks Lean for the axioms "of
  each" theorem named above. Finding 6 names one more theorem,
  `solve_fuelMonotone`, which `Axioms.lean` does not list and which I may not
  edit. The sentence now says "of the end result and of the seven theorems of
  the table". The sentence before it, that no theorem named above depends on
  another axiom, still holds: `#print axioms` of `solve_fuelMonotone` gives
  the same three (run once, not kept).

`Test/Readme.lean` has no module comment and its two definitions have no doc
comments, because the brief asks for exactly the snippet's lines. Its `#eval`
prints the result as an `info` message during `lake build Test`. That is not
a warning, and the printed value is the expected value of the guard
`simple-1`.

## What was checked

The builds ran in a fresh copy of the working tree (`rsync`, without `.lake`
and `.git`), made after the last edit of a Lean file. The copy was compared
with the working tree afterwards: no difference in `Linear`, `Test`, the two
root modules or the README.

| Check | Result | Output |
| --- | --- | --- |
| `nix develop -c lake build`, clean directory | success, 64 jobs, no warning | `fix-round1-build.log` |
| `nix develop -c lake build Test`, clean directory | success, 76 jobs, no warning | `fix-round1-build-test.log` |
| `leanchecker`, one call per module of `Linear/`, in that build | 30 of 30 exit 0 | `leanchecker.out` |
| The README's loop, as printed | prints no `FAILED` line | |
| `lake build` and `lake build Test` with no nix shell | success, 64 and 76 jobs, no warning | `fix-round1-nonix-build.log`, `fix-round1-nonix-build-test.log` |
| `Test/Total.lean` against the generator | identical, 20 guards | |
| The README's first Lean block against `Test/Total.lean` | occurs once, verbatim | |
| The README's second Lean block against `Test/Readme.lean` | equal, byte for byte | |
| Whole-word search for the banned words in `Linear/`, `Linear.lean`, `Test/`, `Test.lean` | no hit | |
| Files that differ from 71bb5e0 | `README.md`, `Test.lean`, `Test/Total.lean`, `gen_total_tests.py`, this report; new: `Test/Readme.lean` and the output files named here | |

Notes:

- **76 jobs, not 72**: `Test.Readme` is one more module.
- **30 modules, where the review says 29.** `find Linear -name '*.lean'`
  lists 30 files, and each passes.
- **The figures of finding 5** hold by my count of the `== ` lines of the
  recorded outputs: 2, 75, 151, 126, 8, 12 and 4, which is 378.
- **Finding 1** matches the Haskell clone `simplex-worktrees/hs-fix`, read
  only: `7e29aee` is on the local branch `fix/objective-var-id-collision`, on
  no remote-tracking branch, its `src` has four modules, and `Types.hs` has
  `type Var = Int`.
- `checks.out` and `checks.sh` are not edited. `checks.out` is the record of
  the first round; I reran `checks.sh` to the terminal for the three rows
  above that it covers.

## The build without nix

`elan` is not installed on this machine outside nix. `which elan lake` finds
nothing in the ordinary shell, and `~/.elan` holds only the toolchain that
the flake's `elan` downloaded. So I could not test a separately installed
`elan`.

What I ran instead: in a clean copy, with an empty environment and a `PATH`
of the `elan` package's `bin` directory in the nix store, `/usr/bin` and
`/bin`, and no `nix develop`:

    env -i HOME=$HOME PATH=<elan 4.1.2>/bin:/usr/bin:/bin lake build
    env -i HOME=$HOME PATH=<elan 4.1.2>/bin:/usr/bin:/bin lake build Test

Both succeed, with no warning. That is `elan`'s own `lake`, reading
`lean-toolchain`, with nothing else of the flake's shell. I took it as
confirming the sentence and added it. It does not show that a fresh `elan`
installation would download the toolchain correctly, since the toolchain was
already there. If that is not enough, the sentence is one paragraph of the
README and comes out cleanly.

## Not done

- No git write.
- The copies and their builds are in the session's scratch directory and are
  not kept. The two logs of the build without nix were copied here.
