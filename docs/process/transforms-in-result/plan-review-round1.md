# Plan review, round 1: change 4, the transforms in `SimplexResult`

For `plan-review-brief.md`. Reviewed: `plan.md`, `planner-report.md`,
`planner-brief.md`, `orchestrator-decisions.md`, and the two scratch trees.

## Verdict: changes needed

The design stands and nothing below reopens it. I could not break the recipe
for an objective over `originalVars`, both rebuilds reproduce the planner's
outputs byte for byte, the six main theorems keep their statements, and the
new theorems say what the plan says they say.

The changes are small and all on paper or in tests:

- the plan does not yet carry two of the orchestrator's decisions (points 1
  and 7);
- four sentences of the README, changelog and docs are not true as written or
  leave out something a caller needs (points 3, 4, 5, 6);
- one wrong implementation passes the planned suite (point 2);
- three staging details would stop or mislead an implementor (point 8).

Points 9 and 10 are for the owner and need no change to go ahead.

## What was rerun

Everything ran on `git archive` exports in the two review directories
(`review-scratch/NOTES.md` lists them). No git write, nothing built or edited
in a worktree, no planner file modified.

| Check | Result |
|---|---|
| `verify.sh` on a fresh export of `bb587b1` | 377 examples, 0 failures, no warning; formatter, haddock, `cabal check` clean. The three diffs, `readme-h4.out`, `cases-h4.out`, `outside-h4.out` and the `h4` tree are identical to the planner's |
| The enumeration (`Recipe.hs`, parts A to F) | every number as recorded: 658,944 / 255,200 / 403,744 / 0 / 0 / 0; C 181,190 / 1,260 / 35,342; D 108,896; E 661,960 / 356,024; F 2,846,742 and 1,795,716 with 0 differences |
| `rebuild.sh` on fresh exports of `dae37f9` and `bb587b1` | `l3` and `l4` build with 0 warning lines (64 + 76 and 66 + 78 jobs); 600 random systems, 0 errors. `l4.diff`, the three other diffs, both inventories, `invdiff-l3-l4.out`, both axioms files, `checks-l4.out` are identical to the planner's |
| The same edit on `24cdc5d`, the real base | applies as it is; the result is identical to `l4` outside `docs/process/followups` |
| `lean_c4.py core` alone on `24cdc5d`, with the regenerated tests | builds clean: 64 + 76 jobs, 0 warning lines (`b4core-build.log`) |

## Changes needed

### 1. The plan still has the test that decision 4 drops; replace it, do not only drop it

Evidence. `plan.md` (the test diff, "377 examples" in Rules, Result and
Verification, "19 examples added") and `hs_c4.py tests` still hold
`it "reads it as the solver's own variable when its id is the fresh variable of a transform"`.

I agree with decision 4. But once that test is gone, nothing in the suite
touches the README's one-line check, and the check is the only thing that
keeps a caller safe. A test of the check asserts nothing the README calls
wrong. Applied in `review/h4m`: 377 examples, 0 failures, no warning,
formatter clean (`mut-check-test.log`).

Change. In `hs_c4.py tests` and the plan's diff, replace that `it` with:

```haskell
      it "is caught by the check on the objective's variables, whatever its id" $ do
        -- The README's check. Id 2 is the shifted x1, 3 the slack variable, 9 is used for nothing.
        first <- solveShifted
        let mentionsOnlyOriginalVars furtherObjective =
              M.keysSet furtherObjective.objective `Set.isSubsetOf` first.originalVars
        map mentionsOnlyOriginalVars [Min x1, Max (M.singleton 1 0)] `shouldBe` [True, True]
        map
          mentionsOnlyOriginalVars
          [Max sumBoth, Max (M.fromList [(1, 1), (2, 0)]), Max (M.fromList [(1, 1), (3, -1)]), Max (M.singleton 9 1)]
          `shouldBe` [False, False, False, False]
```

The count stays 377. Rewrite the bullet "three tests for a further objective
…" to say: two tests of what happens, one of the check. If the orchestrator
prefers the bare drop, the count is 376 in Rules, Result, Verification, Sizes
and the report's table, and "19 examples" becomes 18.

### 2. One wrong implementation passes the planned suite

Evidence. Eight mutants of the two changed lines of `twoPhaseSimplex`, each
against the full suite (`review/mut-*.log`):

| Mutant | Failures | Caught by |
|---|---|---|
| infeasible result with `[]` for the transforms | 2 | the two "are filled in" tests |
| infeasible result with an empty set | 2 | the same |
| feasible result with the list reversed | 1 | "are what preprocess and collectAllVars give" |
| feasible result, variables of the constraints only | 1 | the property, and nothing else |
| feasible result, variables of the transformed problem | 12 | |
| feasible result with `[]` | 13 | |
| feasible result without the `AddUpperBound` entries | 1 | "are what preprocess and collectAllVars give" |
| **infeasible result, variables of the constraints only** | **0** | nothing |

In every pinned problem each objective variable is also in a constraint, so
no example says that `originalVars` holds a variable that only an objective
mentions.

Change. In `hs_c4.py tests`, the first infeasible test becomes:

```haskell
    it "are filled in when phase one finds the problem infeasible" $ do
      -- x1 >= 2 and x1 <= 1. x2 is in the objective only.
      result <- solveWith (domains [(1, lowerBoundOnly 2), (2, nonNegative)]) [Max sumBoth] [LEQ x1 1]
      result `shouldBe` SimplexResult Nothing [] [Shift 1 3 2] (Set.fromList [1, 2])
```

The value is from a run. With it the surviving mutant fails one test and the
unmutated source passes (`mut-newtest-M8.log`, `mut-newtest-base.log`).

### 3. README: "the answer is wrong" is not true of every such case

Evidence. The sentence is "When it is the id of the fresh variable of a
shifted or split variable, the answer is wrong and nothing reports it". The
planner's own table has 181,190 of 217,792 feasible cases exactly right with
a nonzero coefficient, and all 108,896 right with coefficient 0. My random
run agrees: 14,722 right, 3,711 another answer, 64 the right value at another
point; with coefficient 0, 6,277 of 6,277 right.

Change. In `hs_c4.py docs` and the plan's diff: "the answer is wrong and
nothing reports it" becomes "the answer can be wrong, and nothing reports
it".

### 4. Changelog: one false "whenever", and the break is wider than it says

Evidence, from `review/scripts/Downstream1.hs`, `Downstream2.hs`, `Misc.hs`,
run on `h4`:

- "gave wrong answers whenever a variable was shifted, split or fixed". For a
  free `x1` (split), `x2 >= 0`, `x1 + x2 <= 5`, `x2 <= 3`, `x1 >= -1`,
  `Max x2` straight over the returned feasible system gives `x2 = 3`, which is
  right.
- `SimplexResult {feasibleSystem = Nothing, objectiveResults = []}` still
  compiles, with a `-Wmissing-fields` warning. So "code that builds a
  `SimplexResult` … has to name the two new fields" is not what the compiler
  enforces for record syntax, and the two fields are then undefined.
- `Linear.Simplex.Types` exports everything, so it now exports `transforms`
  and `originalVars`. A caller's module that imports it unqualified and has a
  top-level `transforms` fails with "Ambiguous occurrence". A local binding of
  either name gets `-Wname-shadowing` when the caller's package does not turn
  on `NamedFieldPuns` or `RecordWildCards`. The plan checked this for the
  package itself only.

Change. In the changelog bullet:

- "gave wrong answers whenever a variable was shifted, split or fixed"
  becomes "could be answered wrongly when a variable was shifted, split or
  fixed";
- "Code that builds a `SimplexResult` or matches it positionally has to name
  the two new fields; code that reads the fields by name is unaffected."
  becomes: "Code that builds or matches a `SimplexResult` positionally has to
  give two more arguments or patterns. One built with record syntax without
  the two fields still compiles, with a `-Wmissing-fields` warning, and those
  fields are then undefined. `Linear.Simplex.Types` exports two new names,
  `transforms` and `originalVars`: a module that imports it unqualified and
  defines either name at top level no longer compiles where it uses the name,
  and a local binding of either name is reported by `-Wname-shadowing` unless
  `NamedFieldPuns` or `RecordWildCards` is on. Code that reads the existing
  fields by name is unaffected."

In the commit message, the footer becomes: "BREAKING CHANGE: SimplexResult
has two more fields, and Linear.Simplex.Types exports their selectors,
transforms and originalVars. Code that builds or matches a SimplexResult
positionally has to give them."

In "The field names", third bullet, add: "A caller's package without those
extensions gets the warning for a local binding of either name, and an error
for a top-level one; the changelog says so."

### 5. The haddock gives the recipe without its condition

Evidence. The new comment on `twoPhaseSimplex` reads "With these two, a
further objective can be optimised over the feasible system: apply … call …
map the outcome back with 'postprocess'." That is the text on Hackage, and it
has no word of the one condition under which the answer is true. The Lean doc
comment mirrors it. In the same file the export list keeps `postprocess` and
`applyTransformToObjective` under "Internal functions exported for testing",
while the README now tells callers to use them.

Change, in `hs_c4.py src`. Built in `review/h4m`: 377 examples, no warning,
formatter clean, haddock output as before but for one line number
(`rev-*.log`, `review-src.diff`).

After "'optimizeFeasibleSystem', and map the outcome back with 'postprocess'."
add:

```haskell
--     The further objective must mention only variables of 'originalVars':
--     with any other variable the answer can be wrong. The README has the recipe.
```

and regroup the head of the export list:

```haskell
  , twoPhaseSimplex
  , collectAllVars
  , computeObjective
  -- For optimising a further objective over the feasible system of a result
  , applyTransformToObjective
  , postprocess
  -- Internal functions exported for testing
  , preprocess
  , generateTransform
```

(the rest as it is, without the four names moved up). In `lean_c4.py core`,
the doc comment of `twoPhaseSimplex` gains the same sentence: "The further
objective may mention only variables of `originalVars`: with any other
variable the answer can be wrong."

### 6. The Lean docs do not say one thing the plan says they say

Evidence. The plan lists three things as "Not proved, and said so in the
module doc and the README". The second, that the outcome equals the one a
call with both objectives reports, is in neither: "What is not proved" of
`new/FurtherObjective.lean` has two bullets (the run answers; a variable
outside), and the Lean README adds one bullet (the run answers). The Haskell
README states that equality as a fact, so a reader of both would take it as
proved.

Change. In `new/FurtherObjective.lean`, "What is not proved", between the two
bullets:

```
* **That the outcome is the one a call with both objectives reports.** When
  several points are optimal, nothing here says that the further run reports
  the point `twoPhaseSimplex` reports for the same objective passed with the
  others. The Haskell tests check that it does.
```

In the Lean README, the bullet "That a further objective gets an answer."
ends: "… and does not return an error. Nor do they say that the outcome is
the one a call with every objective reports. The Haskell tests check both."
Update the line counts (285, 67) wherever the plan gives them.

### 7. The plan is one Lean commit; decision 5 makes it two, and its condition holds

Evidence. `lean_c4.py core` on an export of `24cdc5d`, with the `.out` files
of `haskell-out/h4` and the two generators: `lake build` 64 jobs, `lake build
Test` 76 jobs, 0 warning lines. So the first state builds clean on the real
base. But the `docs` stage is one block, and part of it is false before the
second commit: it points at `Proofs/FurtherObjective.lean` and at a README
section that do not exist yet.

Change. "Branches and order": two commits. Split `lean_c4.py docs` in two:

- with the mirror commit: the two doc comments of `Proofs/Sound.lean` (the
  sentences "Either way the result holds …" and "In both cases the result
  holds …"); in the README the commit and branch of the first section, the
  guard, the bullet on `transforms` and `originalVars` without its last
  sentence, the helpers bullet, "`Sound` claims nothing about it beyond
  whether it is `none` or `some`, and nothing about `transforms` and
  `originalVars`.", and the `Std.TreeSet` sentence;
- with the theorems commit: the `recipe` stage; the module-doc sentences of
  `Proofs/Sound.lean` that name `Proofs/FurtherObjective.lean`; in the README
  the subsection "A further objective", the sentence "See "A further
  objective" below for their use.", the sentence "What is proved of the three
  is in "A further objective".", and the bullet "That a further objective
  gets an answer."

Two messages: the plan's without its third bullet, and
`feat: prove the recipe for a further objective sound` with that bullet.
Verification steps 1, 2, 5, 6, 7 and 8 apply to each commit; the inventory of
the first lists the 2 added definitions and the 24 changed constants, and the
second adds the 13 theorems.

### 8. Staging: three things an implementor would trip on

One implementor per repository can otherwise carry this out. `hs_c4.py` and
`lean_c4.py` take the directory as an argument and applied cleanly to my
exports of `bb587b1` and `24cdc5d`.

a. **`<H4>` is written into the README literally.** `lean_c4.py docs` puts the
   text `<H4>` in `README.md`, and no step replaces it. Change: the stage
   takes the hash as an argument and fails without one, and Verification
   step 10 adds "`grep '<H4>' README.md` finds nothing". The commit message
   needs the same substitution; say so next to it.

b. **Verification names the wrong parent.** "on its parent `dae37f9`" and
   step 5's `git diff --stat dae37f9`: the parent is `24cdc5d`. Change both.
   (The listed paths do not differ between the two, so the result is the
   same.)

c. **A README sentence with no record in the repository.** "These four
   theorems depend on the same three axioms" rests on
   `scratch/new/AxiomsFurther.lean`, which stays in the orchestration
   scratch, while the seven theorems of the README's table have
   `docs/process/proof-total/Axioms.lean` and `axioms.out`. Change: say where
   `AxiomsFurther.lean` and its output are committed (with the process record
   of this change), or drop the sentence.

Not for the planner, but missing: the Lean README says
`docs/process/followups/` records the changes made since the port. Nothing
says where this change's plan and reviews will be committed.

## For the owner

### 9. The README's function does not contain the README's check

The condition and the one-line check are sufficient: see point A. But the
function a caller will copy, `optimizeFurther`, runs the three steps without
the check, and the check is a separate snippet with "Check this before the
call". A caller who copies the function and skips the paragraph gets the
silent wrong answer, and by the planner's count that is likely, not rare.

Putting the check into the README's function costs nothing and needs no
library function:

```haskell
optimizeFurther (SimplexResult mFeasibleSystem _ transforms originalVars) furtherObjective
  | not (Map.keysSet (objective furtherObjective) `Set.isSubsetOf` originalVars) =
      error "optimizeFurther: the objective mentions a variable the problem never had"
  | otherwise =
      for mFeasibleSystem $ \feasibleSystem -> do
```

Compiled and run (`review/scripts/Guarded.hs`): `Min x1` gives `x1 = 2`, and
`Max x1 + x2` calls `error`.

It does go beyond the owner's fourth caveat, which lets such a variable
through as a non-negative one, and the two tests of that behaviour would then
call the three steps directly. So it is the owner's call. I recommend it.

### 10. On the orchestrator's decisions

1. Sanity-file edits: agree. Default values do not avoid them
   (`exp/Anon.lean`, rerun: "Insufficient number of fields").
2. `Spec.lean`'s doc comment untouched: agree. Its "Not claimed" list is
   incomplete but not false, and a byte-identical `Spec.lean` is worth more.
3. No library function on this branch: I would not block on it, given
   point 9. I do think it is the right end state, and soon. Change 3 turned a
   silent wrong answer of `optimizeFeasibleSystem` into an `error`; this
   branch documents another one on the path it opens. A function would also
   give the Lean theorems a mirrored definition to be about, and recorded
   runs on the Lean side.
4. Dropping the pinned wrong answer: agree, with the replacement of point 1.
5. Theorems in the mirror branch, two commits: agree; point 7.

## Confirmed, no change

### A. The recipe's claims

**Exact for an objective over the problem's own variables.** Not broken. The
argument in the plan holds line by line against the source: phase one takes
its largest id from the reserved set and the constraints as given
(`runPhaseOne`, `maxVar`), and every key of the transformed further objective
is already in one of them.

Beyond the planner's two-variable enumeration I ran 300,000 random cases
(`review/scripts/Break.hs`, `break.out`): up to four variables, ids from
pools with 0 and gaps, fifteen kinds of domain (two empty ones, fixed at 0, an
explicit unbounded), coefficients 0, empty and all-zero constraints,
variables in an objective only, a domain for an id the problem lacks.

| | cases |
|---|---|
| infeasible on both sides | 160,662 |
| feasible, the recipe's outcome equals the call with both: optimal | 105,070 |
| the same: unbounded | 34,268 |
| any difference, any `error`, a different feasible system or transform list | 0 |

Of these, 147,482 have a variable with id 0, 119,583 a fixed variable,
179,519 three or more transforms.

**A variable the problem never had.** The example is right in Haskell
(`outside-h4.out`) and in the Lean mirror, where the same run returns
`x1 = 5` (`RecipeEval.lean`). The three outcomes are a complete list: in
300,000 more random cases, classified by what the new id is,

| The new id | nonzero coefficient | coefficient 0 |
|---|---|---|
| used for nothing else | 63,939 as the reference, 0 otherwise; never in the reported map | 21,360 as the reference |
| a slack, artificial or objective id | 21,563 `error`, 0 otherwise | 7,018 as the reference |
| the fresh id of a shift or split | 14,722 as the reference, 64 the same value elsewhere, **3,711 another answer** | 6,277 as the reference |

No wrong answer outside the third row. The one-line check is `False` for
every objective of the table and `True` for every case of the 300,000 above,
so it is sufficient.

**The order of the transforms.** The README's wording is careful enough: it
says which order `twoPhaseSimplex` and `postprocess` use and claims nothing
about another. Step 3 is done by `postprocess`, so only the `foldr` of step 1
is in the caller's hands. 937,972 more permuted lists, with up to five
transforms: no other objective, no other outcome.

### B. The Haskell change otherwise

- Names, order, types and doc comments of the two fields: fine. The names
  are in the style of the existing selectors (`dict`, `var`, `value`, `lhs`).
  Point 4 is about saying they are new exports.
- Every use of `SimplexResult` in `src`, `test` and the README is handled:
  2 constructions, 25 patterns, 4 comparisons, the README example.
- The four refactored comparisons are not weakened: each compared a value
  that was exactly those two fields. One sentence of the plan is off, though.
  The four constraints of the list all give
  `SimplexResult Nothing [] [] Set.empty`; it is the four tests that differ
  from one another, not the cases within the list. Reword "(one of the four
  runs over a list of constraints)".
- "No answer of `twoPhaseSimplex` changes": each of the 127 changed lines of
  `solver.out` and `fuel.out` is the old line with the two fields appended;
  the other three files are unchanged.
- The property is not vacuous: `padConstraints` puts every variable in a
  constraint, the generator keeps feasible problems only, and it is the one
  test that catches the fourth mutant of point 2.

### C. The Lean mirror

- **The six main theorems.** Statement hashes unchanged in the inventory. As
  a second check (`Closure.lean`), I listed every constant of `Linear.*` under
  each of the six statements, with hashes of type and value, on `l3` and
  `l4`. The listings differ in exactly two constants under each statement:
  `SimplexResult.mk` and the value of `twoPhaseSimplex`.
- **`Spec.lean` and `SpecTermination.lean`**: byte for byte the blobs of
  `24cdc5d` (`5251e48…`, `18a80cd…`).
- **The two sanity files.** Removing `, [], ∅` before `⟩` from the changed
  files gives the base files up to line breaks, and there are 12 occurrences.
  Line numbers of `24cdc5d`; each line changes only by that insertion, and
  six are re-broken:

  | File | Line | Declaration | Re-broken |
  |---|---|---|---|
  | `SpecSanity.lean` | 122 | `not_sound_alwaysInfeasible`, statement | |
  | | 124 | the same, proof term | |
  | | 131 | `not_sound_alwaysUnbounded`, statement | yes |
  | | 141 | `not_sound_noResults`, statement | |
  | | 171 | `junkSolver`, value | yes |
  | | 176 | the `example` | yes |
  | | 182 | `junkSolver_eq_some`, statement | |
  | `SpecTerminationSanity.lean` | 89 | `terminates_and_monotone_alwaysInfeasible`, twice | yes |
  | | 93 | `not_correct_alwaysInfeasible`, statement | yes |
  | | 361 | `toy`, value | yes |
  | | 363 | `toy_terminates`, proof term | |

  No statement changes its meaning. `Sound`, `Terminates`, `FuelMonotone` and
  `Correct` do not read the two fields, so each wrong solver gives the same
  wrong answer, now with no transforms and no variables.
- **The guards compare the two fields.** The generator's own mutation changes
  the first number of a result, which for a feasible result is in
  `feasibleSystem`. So I changed only `originalVars`, then only `transforms`,
  in every regenerated guard: 137 + 20 errors each time, one per guard.
  `Std.TreeSet`'s `==` is by members, not by shape (`RecipeEval.lean`).

### D. The new theorems

- **The statements are the right ones.** `twoPhaseSimplex_further_optimal`,
  `_keys` and `_unbounded` have the shape of the fields `optimal`, `keys` and
  `unbounded` of `Sound`, for the problem `dm objs cs` that was solved, with
  `fuel'` free.
- **The hypothesis is the README's check**: `var ∈ obj.objective → var ∈
  result.originalVars` is `keysSet ⊆ originalVars`, zero coefficients
  included.
- **Nothing is vacuous.** Evaluated in the mirror on six problems of the
  Haskell tests, the hypotheses hold together and the outcomes are the values
  the Haskell tests pin, with every kind of transform at once, an unbounded
  outcome and an infeasible problem among them. The hypothesis is needed: for
  the README's example the check is `false` and the mirror returns `x1 = 5`.
- **The README's sentence about `twoPhaseSimplexTotal`** is true as cited:
  the theorem stated of the total solver follows from
  `exists_fuel_twoPhaseSimplex_eq_ok` in two lines (`TotalCorollary.lean`).
- **Not proved**: that the further run answers; that the outcome is the one
  a call with both reports; anything outside `originalVars`; anything about
  another order of the list. The module doc says the first and third.
  Point 6 adds the second. The fourth is claimed nowhere.

### E. Left as found

Both worktrees hold ignored build directories that predate this review
(`hs-followups/dist-newstyle`, 13:40; `lean-followups/.lake`, 14:08). I did
not create or touch them.
