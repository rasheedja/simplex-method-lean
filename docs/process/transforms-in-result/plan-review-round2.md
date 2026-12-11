# Plan review, round 2: change 4, the transforms in `SimplexResult`

For the revised `plan.md`, `plan-response-round1.md` (with "Addition:
declaring a variable" and the question at its end) and the two new sections
of `orchestrator-decisions.md`.

## Verdict: agree

Every point of round 1 is carried, the two deviations are sound, the revised
figures all reproduce, and the addition is true and tested. The implementors
can start from this plan.

The revision introduced two small things (N1, N2 below). Each is a one-line
change to a README, neither changes code or a figure, and neither needs
another round.

## What was rerun

On fresh `git archive` exports (`review/r2/` and `review-scratch/r2/`;
`review-scratch/NOTES.md` lists them). No git write, nothing built or edited
in a worktree, no planner file modified.

| Check | Result |
|---|---|
| Revised `verify.sh` on `bb587b1` | **378 examples, 0 failures**, no warning; formatter, haddock, `cabal check` clean. Source edit and refactoring alone: 358, 0 failures. The three diffs and `readme-h4.out`, `cases-h4.out`, `outside-h4.out`, `declare-h4.out` are byte for byte the planner's |
| `mutants.sh`, the eight wrong implementations | 2, 3, 2, 2, 14, 14, 2, 1 failures: `mutants.out` identical to the planner's. None passes |
| The enumeration | not rerun. The source revision is exactly my `review-src.diff` of round 1 (two comment lines and the order of the export list), and every count of `recipe-h4.out` equals my round-1 rerun |
| Revised `rebuild.sh` on `24cdc5d` | first commit 64 + 76 jobs, second 66 + 78, 0 warning lines in each; 600 random systems, 0 errors on each; generator mutation 302 of 302. All 20 output files are byte for byte the planner's |
| The six main theorems | statement hashes equal on `24cdc5d`, the first commit and the second. Under each statement the same two constants move as in round 1, `SimplexResult.mk` and `twoPhaseSimplex`, both in the first commit; the second commit moves nothing |
| `Spec.lean`, `SpecTermination.lean` | byte for byte `24cdc5d` on both commits |
| `Types.lean`, the two sanity files, `Test/`, `gen_tests.py`, `solver.out`, `fuel.out` | identical to the round-1 state, so the round-1 findings on them stand (twelve constructions; guards fail when only the two fields are changed) |
| `FurtherObjective.lean` | declarations and proofs byte for byte as in round 1; only the module doc changed. 289 lines, none over 100 columns |

## The round-1 points

| Point | Carried | Note |
|---|---|---|
| 1. The pinned wrong answer | yes, in another form | see "The two deviations" |
| 2. The surviving wrong implementation | as proposed | the eighth mutant now fails the amended infeasible test |
| 3. README, "the answer is wrong" | yes, in another form | see "The two deviations" |
| 4. Changelog, footer, "The field names" | word for word | checked in the diff against round 1 |
| 5. Haddock and export list | as proposed | the source diff against round 1 is my `review-src.diff` exactly; the Lean doc comment has the sentence |
| 6. Lean docs on what is not proved | as proposed | the bullet is in the module doc and the README; the plan now says which document states what |
| 7. Two Lean commits | as proposed | both build clean from `24cdc5d`; inventories are 2 added + 24 changed, then 13 added and nothing else; except for N1 the first commit's README names nothing from the second |
| 8a. `<H4>` | done | `docs1` with no argument, `<H4>`, `nothash` or `HEAD` exits 1 and writes nothing; with a hash it writes the hash and no `<H4>` remains |
| 8b. The parent | done | `24cdc5d` throughout |
| 8c. The axioms record | done | `AxiomsFurther.lean` and its output sit under `docs/process/transforms-in-result/` in the second commit; the output has no path and no error |
| 9. The check inside the README's function | accepted and done | see below |
| B. "(one of the four runs over a list …)" | reworded | |

### The two deviations

**Point 1.** The test calls the README's function instead of restating the
check as a predicate: two objectives over `x1` are answered, and the four
with another key call `error`. This is sound and better than my text. It
tests the guard where a caller meets it, and the accepted objectives run
through all three steps. `readme_check.py` still ties the README's own text
to the same behaviour.

**Point 3.** "The answer can be wrong, and nothing reports it" is now said of
the three steps without the check, since the function itself rejects such an
objective. That is the true form once point 9 is in. The two tests of that
behaviour use `withoutCheck` and say so in their names. No test asserts an
answer the README calls wrong.

## The addition: declaring a variable

**The README paragraph is true**, sentence by sentence.

- "A variable is part of the problem when any objective or constraint of the
  first call mentions it, even with coefficient 0." This is `collectAllVars`,
  which takes keys.
- "… can be declared in the first call … and give it its domain in the
  `VarDomainMap`." The planner's run reproduces: 326,656 cases, 184,320
  infeasible on both sides, 142,336 exactly the call with both, 0 other, 0
  `error`.
- The example (`Max x1 + 0·x2`, `0 <= x2 <= 4`, then `Max x1 + x2` gives
  `x1 = 5`, `x2 = 4`) is the last block of `cases-h4.out` and is what the new
  test pins.

I tried to break it beyond the planner's two variables
(`review/r2/scripts/Break2.hs`, `break2.out`). 300,000 random problems of the
round-1 generator, with one or two further ids (6, 12, 13) declared by a key
of coefficient 0 only: in the first objective, in a constraint, or in an
objective of their own, about 100,000 each. Each declared id gets one of the
fifteen kinds of domain, and a nonzero coefficient in the further objective.

| | cases |
|---|---|
| infeasible on both sides | 185,290 |
| feasible, the README's function equals the call with both: optimal | 49,625 |
| the same: unbounded | 65,085 |
| any difference, any `error`, a different feasible system | 0 |

**The new test fails for a wrong implementation**, and for one that nothing
else catches:

| Wrong implementation | Failures | Caught by |
|---|---|---|
| feasible result, variables of the constraints only (round 1's fourth) | 2 | the property, and now the new test |
| feasible result, only variables with a nonzero coefficient | 1 | **the new test alone** |
| `collectAllVars` skips keys of coefficient 0 | 3 | the new test and two existing tests of id allocation |

The second row is the wrong implementation this paragraph of the README is
about, and before the addition it passed the whole suite.

**Leaving the Lean side alone is right.** The Haskell source is unchanged by
the addition, and the Lean hypothesis is already "every key is in
`result.originalVars`", which a declared variable meets.

## New in the revision

### N1. The first Lean commit's README names a directory that does not exist yet

Evidence. `docs1` writes "`docs/process/followups/` and
`docs/process/transforms-in-result/` record them". In the first commit's tree
that directory is absent (`lean/l4a/docs/process/`). It first gets files in
the second commit, and only the two axioms files; the records themselves come
"by the orchestrator", at a time the plan does not give.

Change, either one:

- "Branches and order" says the orchestrator commits the records it already
  has (plan, report, decisions, plan reviews and responses) on the branch
  before the mirror commit; or
- the phrase "and `docs/process/transforms-in-result/`" moves out of `docs1`
  into the commit that adds the records.

### N2. "In the example" sits just above the heading "Example"

Evidence. The new paragraph of the Haskell README says "In the example, a
first call with the objective `Max x1 + 0·x2` …". It means `x1 >= 2`,
`x1 <= 5` of the paragraph before. The next line of the README is the heading
`## Example`, whose problem is a different one, also over `x1` and `x2`.

Change, in `hs_c4.py docs`: "In the example, a first call" becomes "For
`x1 >= 2` and `x1 <= 5` again, a first call".

## The planner's question: a check on keys, or on nonzero coefficients

I agree with the orchestrator: keep it on keys.

- It is exactly the hypothesis of the Lean theorems, so the README's function
  is covered by what is proved. A check on nonzero coefficients is safe by
  measurement only: 34,655 of 34,655 in my round-1 run, 108,896 of 108,896 in
  the planner's.
- It errs towards `error`, not towards a silent answer.
- A caller with a dense objective loses nothing, because there are two ways
  through that stay inside the proved case: declare the variable in the first
  call (the addition), or drop the zero terms before the call.

The cost is one inconsistency the README already states: 
`optimizeFeasibleSystem` accepts a key of coefficient 0 on any id, and this
function does not. If the owner prefers the other check, it is the one-line
change the planner describes, and the Lean README should then say that the
theorems cover the function only for objectives without such keys.

## Left as found

Both worktrees are at `bb587b1` and `24cdc5d` with a clean status. Their
ignored build directories still predate round 1; I did not touch them.
