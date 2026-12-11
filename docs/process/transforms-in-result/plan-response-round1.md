# Planner's response to plan review round 1

For `plan-review-round1.md`, with the decisions of
`orchestrator-decisions.md` ("On plan review round 1").

Every point is applied. I disagree with none. Two were applied in a form that
differs from the review's text, because point 9 changes what they are about
(points 1 and 3 below), and one question that the accepted check raises is
left for the owner (at the end).

Everything the plan cites was made again from the revised scripts:

| | Result |
|---|---|
| Haskell, `verify.sh` on `bb587b1` + `hs_c4.py all` | **377 examples, 0 failures**, no warning; formatter, haddock, `cabal check` clean |
| Haskell, source edit and test refactoring alone | 358 examples, 0 failures |
| Haskell, the reviewer's eight wrong implementations | each fails the suite: 2, 3, 1, 1, 13, 13, 1, 1 failures |
| Haskell, the enumeration, rerun on the revised source | see "Figures" below |
| Lean, first commit, on `24cdc5d` | builds clean, 64 + 76 jobs; `Axioms.lean` prints the recorded output; 600 random systems, 0 errors |
| Lean, second commit | builds clean, 66 + 78 jobs; the same checks; the four new theorems on the three standard axioms |
| Lean, the generator's mutation check | 302 guards that must fail, 302 errors |

No git write was made and nothing was built in a worktree.

## Point by point

### 1. The test that decision 4 drops: done, as a test of the function's check

The test that pinned the wrong answer is gone. In its place is a test of the
check, as the review asks, and the count stays 377.

It differs from the review's text in one way. With point 9 the check is inside
the README's function, so the test calls the function instead of restating the
check as a predicate: the function answers `Min x1` and `Max 0·x1`, and calls
`error` for the review's four objectives with another key (the shifted `x1`'s
id with a nonzero and with a zero coefficient, the slack id, an unused id).

The plan's bullet now reads: one test of the check, two of what the three
steps do without it.

### 2. One wrong implementation passed the suite: done

The first infeasible test is the review's: `x1 >= 2`, `x1 <= 1`, objective
`Max x1 + x2`, with `x2` in the objective only. The expected value is from a
run (`cases-h4.out`): `SimplexResult Nothing [] [Shift 1 3 2] (Set.fromList
[1, 2])`.

I reran all eight of the reviewer's wrong implementations on the revised suite
(`scripts/mutants.sh`, `mutants.out`). All fail, the eighth by this test. The
plan shows the listing.

### 3. README, "the answer is wrong": done

It reads "the answer can be wrong, and nothing reports it". The sentence is
now about the three steps without the check, since the function itself rejects
such an objective.

### 4. Changelog, commit footer, "The field names": done

- "could be answered wrongly when a variable was shifted, split or fixed".
- The sentence on what breaks is the review's, word for word: positional uses,
  record syntax that still compiles with `-Wmissing-fields`, the two new
  exported names, `-Wname-shadowing` for a caller without the two extensions.
- The commit footer is the review's.
- The third bullet of "The field names" has the added sentence.

I took the three facts from the review's runs (`Downstream1.hs`,
`Downstream2.hs`, `Misc.hs`) and did not rerun them.

### 5. The haddock without its condition: done

- `twoPhaseSimplex`'s doc comment gains the two lines of the review.
- The export list is regrouped as the review gives it. Nothing is added to or
  removed from the exports.
- The Lean doc comment of `twoPhaseSimplex` gains the same sentence
  (`lean_c4.py core`).

Built: 377 examples, no warning, formatter clean, haddock's output as before
the change but for one line number.

### 6. The Lean docs on what is not proved: done

- `new/FurtherObjective.lean`, "What is not proved": the review's bullet, in
  the place it names. The file is now 289 lines, 71 of them module doc; the
  plan gives those figures.
- The Lean README's bullet ends as the review words it.
- The plan's sentence now says which of the three things each document states.

### 7. Two Lean commits: done

`lean_c4.py` has four stages, and its head says which belong to which commit:
`core`, `docs1 <hash>` for the mirror; `recipe`, `docs2` for the theorems. The
split of the old `docs` stage is the review's, with one sentence moved: the
README's pointer to `docs/process/transforms-in-result/` (point 8c) is in
`docs1`.

`rebuild.sh` builds both states from `24cdc5d` (`lean/l4a`, `lean/l4`), and the
plan has a section for each with its own diff, inventory, README diff and
commit message. The inventories are as the review predicts: 2 added
definitions and 24 changed constants in the first, 13 added theorems and
nothing else in the second. Verification says which steps run on each commit.

### 8. Staging: done

a. `docs1` takes the hash as an argument and fails without one. An argument
   that is not a hash is refused, except the literal `<H4>` followed by the
   word `placeholder`, which is how the scratch is built. Verification step 10
   has the `grep`, the check output of each commit prints the count, and the
   plan says the commit message needs the substitution by hand.

b. The parent is `24cdc5d` everywhere, and the scratch base `lean/l3` is now
   an archive of it. The recording scripts run on `bb587b1` still print its
   `.out` files exactly.

c. The README sentence stays and names its record:
   `docs/process/transforms-in-result/AxiomsFurther.lean` and
   `axioms-further.out`. The `recipe` stage writes the first; the plan gives
   the command that records the second and its expected last four lines.
   `AxiomsFurther.lean` was rewritten in the form of
   `docs/process/proof-total/Axioms.lean`: a doc comment, full names, nothing
   opened.

The note after 8c: the plan's "Branches and order" says that the records of
this change go under `docs/process/transforms-in-result/` in the Lean
repository, and the README's first paragraph names that directory next to
`docs/process/followups/`.

Also changed, from the review's part B: "(one of the four runs over a list of
constraints)" is gone; the sentence says the whole result differs from one of
those four tests to the next.

### 9. The README's function carries the check: done

The function in the README has the review's guard and calls `error` for an
objective with a key outside `originalVars`. The text after it says what the
check is for, that a key with coefficient 0 counts, and what the three steps
do without it.

What followed from it:

- The test helper `optimizeFurther` is the README's function, check included.
  A second helper, `withoutCheck`, is the three steps; the two tests of the
  behaviour without the check use it, and their names start "without the
  check".
- `readme_check.py` copies the function and the example out of the README; the
  run shows `x1 = 2` for `Min x1` and the `error` for `Max x1 + x2`
  (`readme-h4.out`).
- The property in `PropertySpec.hs` runs the three steps directly. Its
  generator puts every variable in a constraint, so the check would always
  pass there.

### 10. On the orchestrator's decisions: nothing to do

The plan follows them. The heading of the sanity-file section says they are
approved by the orchestrator and reported to the owner, and the note on
`Spec.lean`'s doc comment cites decision 2.

## Figures

The enumeration was run again on the revised source (`recipe-h4.out`). The
revision changes comments and the order of the export list only, and the
numbers are those of the first runs:

| Part | Figures |
|---|---|
| A, every variable of the further objective in `originalVars` | 658,944 cases: 255,200 infeasible on both sides, 403,744 exactly equal, 0 other, 0 `error`, 0 different feasible systems |
| C, a new variable on a shift or split id, nonzero coefficient | 217,792 feasible: 181,190 exactly the reference, 1,260 the same value at another point, 35,342 another answer, 0 `error` |
| D, the same with coefficient 0 | 108,896 feasible, all exactly the reference |
| E, a new variable on no such id | 1,017,984 feasible: 661,960 exactly the reference, 356,024 `error`, 0 another answer |
| F, permutations of the transform list | 2,846,742 applied and 1,795,716 undone, 0 differences |

The plan cites `recipe-h4.out`.

## Other changes to the plan

- Branch names: `feat/transforms-in-result` and `mirror/transforms-in-result`.
- Sizes are recounted from the new diffs.
- `planner-report.md` has a section at the end, "After plan review round 1",
  that says where the plan now differs from it. The rest of the report is as
  it was.

## One question the check raises, for the owner

The check is on keys, so the README's function also rejects an objective with
a key of coefficient 0 on a variable the problem never had, such as a dense
objective `1·x1 + 0·x2`. In change 3 the owner preferred that such keys be
accepted. They are harmless here in every case measured: 108,896 of 108,896
with coefficient 0 on a shift or split id in my enumeration, and 34,655 of
34,655 across all three kinds of id in the reviewer's random run. So a check
on nonzero coefficients would be safe by the evidence.

I applied the check as decided, on keys. The reason to keep it is that it is
exactly the hypothesis of the Lean theorems; a version of those theorems for
coefficients is not proved. If the owner wants zero coefficients accepted, the
README's guard gains `Map.filter (/= 0)`, one test changes, and the Lean
theorems then cover the README's function only for objectives without such
keys.

## Addition: declaring a variable

Made after the response above, on the orchestrator's instruction, which
followed the owner's question of how a caller avoids the `error` for a
variable outside `originalVars`.

**The answer, and that it is true.** A variable is in `originalVars` when any
objective or constraint of the first call mentions it, even with coefficient
0. So a caller declares a variable for a later objective by mentioning it in
the first call, with coefficient 0 in an objective if nothing else mentions
it, and gives it its domain there.

I checked it by a run before writing anything (`scripts/Declare.hs`,
`declare-h4.out` in the Haskell scratch). The first objectives mention `x2`
with coefficient 0 only, no constraint mentions `x2`, and each of `x1` and
`x2` has each of the eight kinds of domain, so a free `x2` and a split `x1`
are among the 64 pairs. The README's function is run on further objectives
with a nonzero coefficient on `x2` and compared with `twoPhaseSimplex` given
both objectives:

| | cases |
|---|---|
| every variable of the further objective declared in the first call | 326,656 |
| infeasible on both sides | 184,320 |
| feasible, exactly the outcome of the call with both, over the same feasible system | 142,336 |
| another outcome | 0 |
| `error` | 0 |

It is true in every case, for every pair of domains. A further 8,192 cases
were left out of the count: there the further objective also mentions `x1`
and the first call never had `x1` (no constraint and no objective mentions
it), so the check calls `error`, as it should.

**What changed.**

- README, "Optimizing A Further Objective": a last paragraph of four
  sentences. It says when a variable is part of the problem, how to declare
  one in the first call with its domain, and gives the section's own example
  made to work: for `x1 >= 2`, `x1 <= 5`, a first call with the objective
  `Max x1 + 0·x2` and `0 <= x2 <= 4` lets the function give `Max x1 + x2` its
  optimum, `x1 = 5` and `x2 = 4`. The sentence "To optimize over a new
  variable, call `twoPhaseSimplex` again with every objective" now ends that
  paragraph, for a variable the first call did not declare.
- One Haskell test, in the group for a variable the problem never had: "is a
  variable of the problem once the first call mentions it, even with
  coefficient 0". `x1 >= 2` is shifted; `x2` is in `[0, 4]`, in no constraint,
  and in the first objective with coefficient 0. It pins `originalVars`
  (`{1, 2}`) and the transforms (`[Shift 1 3 2, AddUpperBound 2 4]`: the
  shifted `x1` takes id 3, where without the declaration it takes 2, the id
  the caller means by `x2`), runs the README's function on `Max x1 + x2`,
  pins the outcome, and compares with `twoPhaseSimplex` given both objectives.
  The values are from a run (`cases-h4.out`, the last block).
- The plan: a paragraph with the table above under "Does the recipe reproduce
  `twoPhaseSimplex`?", the test in the list of new tests (four tests in that
  group, 20 new examples), the README paragraph in the description of the
  section, and the counts and sizes.

**Results, from the revised scripts.**

| | |
|---|---|
| Haskell suite | **378 examples, 0 failures**, no warning; formatter, haddock, `cabal check` clean. This replaces the 377 of the sections above |
| Source edit and test refactoring alone | 358 examples, 0 failures, as before |
| The reviewer's eight wrong implementations | each fails the 378-example suite: 2, 3, 2, 2, 14, 14, 2, 1 failures. The fourth, which only the property caught, now also fails the new test |
| Sizes | Haskell tests +295 −32, docs +81 −3; source unchanged at +28 −9 |

**The Lean side is not touched.** The Haskell source is unchanged by this
addition (`change4-src.diff` is byte for byte the same), so the recorded runs,
the regenerated guards and both Lean builds stand as they were. The Lean
theorems already cover a declared variable: their hypothesis is that every key
of the further objective is in `result.originalVars`. I did not add the
sentence to the Lean README, since the instruction was for the Haskell README;
say if it should be there too.

Nothing was built in a worktree and no git write was made.
