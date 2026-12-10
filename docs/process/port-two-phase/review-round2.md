Reviewed commit: ee001be

# Review round 2: port of `TwoPhase` (branch `port/two-phase`)

**Verdict: approve.** All four findings of round 1 are resolved and nothing
else changed. No new findings.

## What was checked

| Check | Result |
|---|---|
| Port untouched | `git diff cb16cfc..ee001be -- Linear Linear.lean Test/Support.lean Test/Util.lean Test.lean` and the lake and flake files: empty |
| `Test/TwoPhase.lean` | 157 lines added, 3 removed. The 3 are header comment lines; the rest is 16 appended guards. No earlier guard changed. 327 guards; the file compiles with no output; `lake build --no-build Linear Test` is up to date |
| The 16 blocks | 12 in `gaps.out`, 4 in `errors.out`, with the labels of round 1. `gaps.out` is byte-identical to mine; `errors.out` is my first four blocks |
| Provenance | I reran all five ghci scripts from `hs-fix` (`4acd749`, clean before and after): each reproduces its `.out` byte for byte. `gen_tests.py --check`: 301 blocks, 327 guards. I read all 16 guards against their blocks: inputs, results and messages match |
| Generator | sound, see below |
| Wrong ports | all 14 of findings 1 to 3 now fail, see below |
| Finding 4 | the report now lists the one hit and says why it is not a construct |

## The generator change

It reads two more output files and accepts an `error:` line in place of
`result:`. Nothing about existing blocks changed.

- A block must have exactly one of the two lines.
- An `error:` block is refused for a function that does not return `Except` in
  Lean, and for a block that carries fuel logs.
- The message must be a string that `show` printed with no quote and no
  backslash; it is copied between the same quotes. Anything else stops the
  script.
- `--mutate` changes the message of an error block: 274 guards written, 274
  fail (rerun here).

## The wrong ports

I reran all 151 wrong ports of round 1 against the new test file
(`review-scratch/tests/mutants-round2.out`). The only status changes are these
14, all from passing every guard to failing:

| Finding | Wrong port | Guards that now fail |
|---|---|---|
| 1 | `maxKey?` in `removeBasic` | `gap-remove-1`, `-2`, `-3` |
| 1 | only `coeff > 0` may enter | `gap-remove-2`, `-3` |
| 1 | artificials removed in reverse order | `gap-remove-4` |
| 2 | missing leaving row returns the dictionary | `error-pivot-1`, `-3` |
| 2 | missing entering variable returns the dictionary | `error-pivot-2` |
| 2 | missing objective row returns the dictionary | `error-simplex-1` |
| 2 | `pivot`'s two messages swapped | `error-pivot-1`, `-2`, `-3` |
| 3 | `row.constant ≥ 0` dropped from the ratio test | `gap-ratio-1` |
| 3 | `displayResults` keeps artificial rows | `gap-display-1` |
| 3 | `applyTransforms` folds the objective from the left | `gap-apply-1` |
| 3 | `shiftVarInMap` inserts before erasing | `gap-shift-map-1` |
| 3 | `splitVarInMap` erases after inserting | `gap-split-map-1`, `-2` |
| 3 | unapply `Shift v v _`, `Split v v _` | `gap-unapply-1`, `gap-unapply-2` |

Totals: 137 fail a guard, 14 pass. The 14 are the 12 equivalent ones of
round 1 and the two `error` sites that cannot be reached from ghci.

## Two corrections to my round 1 text

- **"3, 3 and 1" should read 3, 2 and 1.** The `coeff > 0` port fails two
  `gap-remove` guards, as the implementor says. My count included a line of
  nix output.
- **The controls of the differential run have finished**
  (`review-scratch/diff/controls.txt`, 32,700-line sample). The unchanged port
  differs from the Haskell on 0 lines, 27 wrong ports differ on 2 to 9,020
  lines, and the 2 expected to be equivalent differ on 0. Round 1 counted
  dropping `row.constant ≥ 0` among the equivalent ones; it is not, and
  differs on 1,355 lines once the sample includes arbitrary dictionaries.

## Reviewer's files

One new file, `review-scratch/tests/mutants-round2.out`. No tracked file was
edited, no git writes were made, and `hs-fix` is unchanged.
