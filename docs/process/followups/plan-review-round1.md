# Plan review, round 1

For `plan-review-brief.md`. Reviewed: `plan.md`, `planner-report.md`,
`orchestrator-decisions.md` and the scratch work behind them.

## Verdict

`changes needed`.

The three changes are right, in the Haskell and in the Lean. Every figure of
the plan that I reran came out as the plan gives it. The Lean side needs no
change to its code, statements or proofs. What the plan lacks is text: the
orchestrator's two additions are not in it (points 1 and 11), two wordings
claim more than is true (points 2 and 9), two documentation passages are missed
(point 5), and the Haskell edit scripts cannot be run branch by branch
(point 13). None of these touches the design.

The changes asked for are listed together at the end.

## What was checked, and how

| Brief item | State |
|---|---|
| 1, change 1 and the orchestrator's addition | Edit written and run; old and new shape evaluated on a mutant (point 1) |
| 1, every `error` in `src/` | Listed by reading (point 2) |
| 1, suites, and new tests failing without the change | Rerun for all three changes (point 7) |
| 1, attack on the check of change 3 | By evaluation and enumeration (points 8, 9) |
| 1, README and changelog texts | Read against the code and the runs (point 11) |
| 2, rerun of `rebuild.sh` | Done (point 3) |
| 2, mirror faithfulness, statements of change 3 | Read from `c2.diff` and `c3.diff` (point 4) |
| 3, regeneration from a rerun of my own | Done for changes 2 and 3 (point 10) |
| 4, staging | Point 13 |
| 5, the orchestrator's decisions | Point 6 |

Not rerun: the Lean side of the 600 random systems (the plan's verification
step 8) and the mutation check of the generator (step 9). I reran the Haskell
side of step 8 only.

Scratch: `docs/process/followups/review-scratch/` (Lean) and
`/Users/junaid/Documents/personal/git/simplex-method/.local-reviews/followups/review/`
(Haskell; called `review/` below). No tracked file was edited and no git write
was made. The build directories were deleted after the runs.

## Points

### 1. The orchestrator's addition to change 1 is not in the plan; here is the edit (changes needed)

The plan's change 1 has only the `Nothing` branch. The exact edit for the
"RHS is positive" branch, on top of the planner's change 1 (`review/addition.py`
applies it; `review/addition.diff` is the diff):

```diff
-import Control.Monad (unless)
```

```diff
-            else do
-              unless (row.constant < 0) $ do
-                let errMsg =
-                      "findFeasibleSolution: Objective RHS is positive after pivoting. This should be impossible. System without artificial vars (in Dict form) "
-                        <> show eliminateArtificialVarsFromPhase1Tableau
-                logMsg LevelError $ Text.pack errMsg
-                error errMsg
-              logMsg LevelInfo $
-                "findFeasibleSolution: Objective RHS not zero after phase 1, thus original tableau is infeasible"
-              logMsg LevelDebug $
-                "findFeasibleSolution: System without artificial vars (in Dict form):\n"
-                  <> Text.pack (prettyShowDict eliminateArtificialVarsFromPhase1Tableau)
-              pure Nothing
+            else
+              if row.constant < 0
+                then do
+                  logMsg LevelInfo $
+                    "findFeasibleSolution: Objective RHS not zero after phase 1, thus original tableau is infeasible"
+                  logMsg LevelDebug $
+                    "findFeasibleSolution: System without artificial vars (in Dict form):\n"
+                      <> Text.pack (prettyShowDict eliminateArtificialVarsFromPhase1Tableau)
+                  pure Nothing
+                else do
+                  let errMsg =
+                        "findFeasibleSolution: Objective RHS is positive after pivoting. This should be impossible. System without artificial vars (in Dict form) "
+                          <> show eliminateArtificialVarsFromPhase1Tableau
+                  logMsg LevelError $ Text.pack errMsg
+                  error errMsg
```

- The condition and both message texts are unchanged. The order of the two
  branches is now the Lean's (`else if row.constant < 0 then pure none else
  throw`, `Solver/TwoPhase.lean` lines 353 to 358), so the Lean does not change.
- The import must go: line 187 is the only use of `unless` in the module, and
  the package builds with `-Wall`.
- With the planner's change 1 and this edit: **347 examples, 0 failures**,
  `fourmolu -m check` clean, no GHC warning (`review/s1-test.log`).
  Every later stage below was run with this edit in place.

**The evaluation.** The branch is unreachable, so I made it reachable: in a
copy, `row.constant < 0` became `row.constant > 0`, in the old shape and in the
new one, and phase one ran on the infeasible system `x1 >= 2`, `x1 <= 1`
(`review/rhs-mutant.sh`, `review/rhs-*.out`).

| | `NoLoggingT Identity` | `WriterLoggingT Identity` | `NoLoggingT IO` |
|---|---|---|---|
| old shape, unmutated | `Nothing` | `Nothing` | `Nothing` |
| old shape, mutated | **`Nothing`** | error | error |
| new shape, mutated | error | error | error |
| new shape, unmutated | `Nothing` | `Nothing` | `Nothing` |

So an `error` in the old position is skipped in `NoLoggingT Identity`, and the
answer is "infeasible". In the new shape it is thrown in all three monads.

Change to the plan: add the edit to "Change 1, Haskell", with a changelog
sentence and a commit bullet for it. The size of the branch becomes +22 −21
(was +7 −7). Say in the Lean section of change 1 that this edit has no mirror.

### 2. Every `error` call in `src/`: only one is a statement (wording change needed)

`grep -w error` over `src/` gives eight calls, all in `Solver/TwoPhase.hs`.
`Types.hs`, `Util.hs` and `Prettify.hs` have none.

| Line | Site | Shape |
|---|---|---|
| 170 | `objective row missing after phase one` | value of a `let`, forced by the `if row.constant == 0` that selects the result |
| 192 | `Objective RHS is positive` | **statement inside `unless`, followed by more statements**: fixed by point 1 |
| 222 | `removeArtificialBasics: artificial basic variable is nonzero` | value inside the `dict` field of the returned `FeasibleSystem` |
| 313, 321 | `systemWithArtificialVars` | values inside the built rows |
| 805 | `simplexPivot: objective row missing` | value, forced by the `case` scrutinee |
| 880, 886 | `pivot` | values inside the pivoted dictionary |

Line 192 is the only site of the lazy-monad shape. The two `error` calls that
changes 1 and 3 add are the last statement of their branch.

Line 222 is a different thing, and I did not evaluate it. It is not skipped by
a lazy monad, but it is deferred in every monad: the fields of `FeasibleSystem`
are not strict (`Types.hs` line 22), so phase one returns `Just` and the error
is raised when `dict` is forced. The Lean throws there at once. This is as it
was before these changes. It makes the orchestrator's summary of Haskell
branch 1, "the impossible branches of phase one fail in every monad", too wide
for a commit message or a changelog. Change to the plan: word it as "the two
impossible branches on the result of the phase-one pivoting end in their
`error`".

### 3. The Lean rebuild is confirmed (no change needed)

I ran a copy of `rebuild.sh` that differs in two lines (it writes to
`review-scratch/` and reads the planner's `haskell-out` from a copy there), so
that the planner's kept files could be compared and not overwritten.

- All four stages build, each with 0 lines of warning or error
  (`review-scratch/rebuild.log`).
- `c1.diff`, `c2.diff`, `c3.diff`, the three `-tests.diff`, the four
  inventories, the four `invdiff-*.out` and `axioms-c3.out` are byte for byte
  the planner's. The build logs differ in timings only.
- The six main theorems have the same statement hash in all four inventories:
  `solve_sound`, `solve_correct`, `twoPhaseSimplexTotal_sound`,
  `twoPhaseSimplexTotal_agrees`, `exists_fuel_twoPhaseSimplex_eq_ok`,
  `twoPhaseSimplex_error`. So do `solve_terminates`,
  `simplexPivot_terminates`, `optimizeFeasibleSystem_error` and
  `exists_dict_optimizeFeasibleSystem_ok`.
- The ten files the script compares are unchanged in `c3`. So is
  `Test/Support.lean`, which the plan's rules name and the script does not
  compare.
- Axioms as recorded; no banned word.

The inventory hashes a statement with the constants it names, not their
definitions. "Unchanged" therefore means the same sentence about the changed
solver, read against the untouched `Spec.lean`. That is the right check for the
project's rule.

### 4. The Lean mirrors and the changed statements (no change needed)

Change 1: the same branch, the same static text, in `runPhaseOne` and in its
copy `phaseOneFinish`. Change 2: the same set (`objectiveVar :: slackVars ++
artificialVars`) and the same map of constants. Change 3: the same set,
`restrictKeys` for `M.restrictKeys`, the check before anything else, the same
static text. The guards `error-optimize-1` to `-4` compare that text with the
Haskell's in the build, and they pass.

Change 3, from `c3.diff`:

- Stronger: `optimizeFeasibleSystem_optimal`, `optimizeFeasibleSystem_unbounded`
  and the two restatements in `Proofs/Sound.lean` lose `hkeys` and keep their
  conclusions. The three `Represents.*_phase2` lemmas take `hfresh` for
  `hkeys`; `fresh_of_keys` gives `hfresh` from `hkeys` and the `h` they already
  take, so nothing is lost.
- Weaker, and necessarily so: `optimizeFeasibleSystem_eq_ok_of_simplexPivot_eq_ok`
  and `optimizeFeasibleSystem_eq_error` gain the hypothesis `hfresh`. Without
  it both are false for the new code, by `optimizeFeasibleSystem_of_not_fresh`.
- Neither: the two `_eq_ok_` equivalences gain the conjunct that the check
  passed.
- Removed: `Represents.objectiveVar_not_mem`. Nothing outside
  `Proofs/PhaseTwo.lean` used it.

Change 2, from `c2.diff`: `optimizeFeasibleSystem_optimal` is stronger (its
conclusion is `NonnegSolution`, which is the old two conjuncts without the
exception at the objective variable), and
`isOptimalNonneg_of_optimizeFeasibleSystem_eq_ok` is stronger (it asks for the
keys of its own objective only). Nothing is weaker.

### 5. Two documentation passages the plan misses (changes needed, small)

`docs/process/port-two-phase/haskell-expected/README.md` says "`gaps.ghci` and
`errors.ghci` hold the reviewer's blocks from review round 1", and the header
of `errors.ghci` says "The blocks are the reviewer's, from
review-scratch/tests/errors.ghci". After change 3, four of the eight blocks of
`errors.ghci` are new. The plan lists two other sentences of that README, and
`scripts_c3.py` rewrites the first sentence of the header only. Change to the
plan: add both passages to "README and records" of the Lean branch of
change 3.

### 6. The orchestrator's decisions

- **1 (static text), 3 (stronger theorems in the mirror), 4 (breaking markers,
  version unchanged), 5 (README names the commit):** agreed. For 3, the
  stronger statements build and are what point 4 describes. For 4, the
  changelog already carries an unreleased breaking change of the same kind
  (`Var` as `Natural`).
- **2 (a key with coefficient 0 is rejected):** I do not disagree, but the
  owner should see its cost, which is now measured (point 9): every objective
  that is rejected only for a zero-coefficient key was answered correctly
  before, 26,934 of 26,934 in my enumeration. The rule turns a working call
  into an error for a caller who writes objectives densely. The remedy in the
  message works for that caller. If the rule stays, the doc comment and the
  README must say it (point 11).
- **6, first addition:** agreed, with the edit of point 1 and the wording of
  point 2.
- **6, second addition (`MonadIO` under "Solving"):** agreed; it is not in the
  plan yet (point 11).

### 7. The Haskell suites and the new tests are confirmed (no change needed)

One working copy, reset to each stage with the planner's `apply.py` and
`apply_tests.py` and my `addition.py` (`review/stage.sh`, logs
`review/s*-test.log`).

| Stage | Source | Tests | Result | Plan |
|---|---|---|---|---|
| `s1` | change 1 + addition | as they are | 347, 0 failures | 347, 0 |
| `s2a` | change 1 + addition | + tests of change 2 | 350, **3 failures** | 350, 3 |
| `s2b` | changes 1, 2 + addition | + tests of change 2 | 350, 0 | 350, 0 |
| `s3a` | changes 1, 2 + addition | + tests of changes 2, 3 | 356, **5 failures** | 356, 5 |
| `s3b` | changes 1, 2, 3 + addition | + tests of changes 2, 3 | 356, 0 | 356, 0 |

- The failures are exactly the new tests. In `s2a` each one reports the extra
  entry: `(3,5 % 1)`, `(3,(-5) % 1)`, `(5,1 % 1)`. In `s3a` each of the five
  reports "did not get expected exception: ErrorCall".
- No GHC warning at any stage, and `fourmolu -m check` is clean on the source
  and the test file at every stage.
- The tests of change 2 pin the three cases that differ: a maximisation, a
  minimisation (where the old entry had the restored sign) and a system with
  an artificial variable (where the objective variable's id is 5, not 3).

### 8. The "pure monad" test of change 3 does its job (no change needed)

I wrote change 3 the wrong way, as `unless (M.null clashingTerms) $ do … error
errMsg` followed by the rest of the block, and ran the suite
(`review/c3-unless-mutant-test.log`): **356 examples, 1 failure**, the test
"rejects it in a pure monad too, when the outcome is demanded". The four tests
in `IO` pass on that mutant. So that one test is what holds the shape, and the
plan is right to have it.

### 9. The attack on the check of change 3 (one wording change; one sentence suggested)

Evaluated on the Haskell before and after change 3 (`review/attack3.ghci`,
`review/attack3-c2.out`, `review/attack3-c3.out`), with the planner's
`eval3.ghci` and `Fuzz3.hs` rerun on the last stage (same output as the
planner's).

**Answered correctly before, rejected now.**

| Input | Before | After |
|---|---|---|
| `Max 1·x1 + 0·x2` over `x1 <= 5` | optimal, `x1 = 5` | error |
| `Min 1·x1 + 0·x2 + 0·x3` over `x1 >= 1` | optimal, `x1 = 1` | error |
| no constraints, `Max x1` | unbounded | error |
| no constraints, `Min x1` | optimal, all 0 | error |

The first two are what a reasonable caller writes: an objective built densely
over a fixed list of variables, one of which the constraints do not mention.
I measured the class (`review/Fuzz4.hs`, `review/fuzz4-c2.out`, 52,200 cases
before change 3): of the 26,934 feasible cases where every clashing key has
coefficient 0, all 26,934 were answered and agreed with `twoPhaseSimplex`. So
for that class the new error replaces only correct answers. This is decision 2
of the orchestrator; see point 6.

The last two are right by accident (with no constraints the objective variable
gets id 1). They belong to the class the change is for.

Never rejected: an objective over variables of the constraints (proved:
`fresh_of_keys` with an empty reserved set), a variable that only a dropped
constant constraint has (`Max x7` over `0·x7 <= 1`, `x1 <= 5` is unbounded
before and after), an objective with no terms, variable 0.

**Still answered wrongly.** I found one way, and the change does not claim to
cover it: `optimizeFeasibleSystem` over the `feasibleSystem` of a
`SimplexResult`, with an objective in the caller's variables.

| Problem given to `twoPhaseSimplex` | Then `optimizeFeasibleSystem` | Answer | Truth |
|---|---|---|---|
| `x1` free, `x1 <= 5` | `Max x1` | unbounded | 5 |
| `x1 >= 2`, `x1 <= 5` | `Min x1` | optimal, `x1 = 0` | 2 |
| `x1`, `x2` free, `x1 + x2 <= 5`, `x1 − x2 <= 1` | `Max x1` | unbounded | 3 |

That feasible system is in the transformed variables, so `x1` is no variable
of it and is taken as a free column; the check has nothing to see. The answers
are the same before and after change 3. The README already says that the field
"is therefore the feasible system for the transformed non-negative problem".
With every variable `nonNegative` there is no transform and the answer is
right, and an objective over a variable that `twoPhaseSimplex` never saw is
now rejected (it was answered wrongly before).

For a feasible system that phase one produced and an objective in its
variables, I found no wrong answer: 11,990 of 11,990 in the planner's
enumeration and 2,670 of 2,670 in mine agree with `twoPhaseSimplex`, and the
Lean now proves it for the mirror (`optimizeFeasibleSystem_optimal` and
`_unbounded` without `hkeys`).

Changes to the plan:

- The changelog bullet of change 3 says "where it used to answer wrongly".
  By the planner's own count 14,161 of the 16,480 clashing cases were answered
  correctly. Write "where it could answer wrongly".
- Suggested, not required: one sentence in the README's "Phase One And Phase
  Two", after the paragraph on `optimizeFeasibleSystem`: "The objective must be
  in the variables of the feasible system. The `feasibleSystem` of a
  `SimplexResult` is in the transformed variables, so an objective in your own
  variables is only valid for it when no variable was shifted, split or
  fixed."

### 10. The regenerated expected values are confirmed (no change needed)

I ran the five recording scripts on my own copy of the Haskell with changes
1 and 2, and, with the scripts as `scripts_c3.py` edits them, with changes 1,
2 and 3 (`review/record.sh`, `review/out-c2/`, `review/out-c3/`). Both copies
had the edit of point 1.

- All ten `.out` files are byte for byte the planner's (`out-c2` in the
  Haskell scratch and `haskell-out/c2`, `haskell-out/c3` in the Lean scratch).
  Nothing was printed on stderr beyond nix's own lines.
- Against the recorded files, change 2 moves 7 lines of `solver.out`, 6 of
  `fuel.out` and 2 of `gaps.out`, and nothing in `functions.out` and
  `errors.out`, as the plan says. Change 3 moves `solver.out` and `errors.out`
  only.
- The rebuild of point 3 wrote `Test/TwoPhase.lean` from those same files with
  the unchanged `gen_tests.py`: 301 blocks and 327 guards at `c1` and `c2`, 311
  and 337 at `c3`, and the tests build. `c2-tests.diff` has 11 lines removed
  and 11 added.
- `random.ghci` on the last stage prints exactly the planner's
  `random-base.out`.

### 11. README, changelog and doc-comment texts (changes needed, small)

Read against the code and the runs above. Accurate as written: the changelog
bullets of changes 1 and 2; the README paragraph of change 2; the rewritten
"Phase One And Phase Two" (`collectAllVars objectives []` has the right type
and is exported; the three signatures match the source); the count of five
commits between `2da3c6f` and `<H1>`; the three commit messages.

Changes to the plan:

- **`MonadIO` under "Solving".** Line 69 of the Haskell README still has
  `(MonadIO m, MonadLogger m) =>` on `twoPhaseSimplex`. The orchestrator's
  decision 6 removes it in the README edit of change 3; the plan's text does
  not. Add: that line becomes `(MonadLogger m) =>`.
- **Coefficient 0.** The changelog says "A key with coefficient 0 counts as a
  mention". The doc comment of `optimizeFeasibleSystem`, its Lean mirror and
  the README's last paragraph say only "mentions". Add the changelog's sentence
  to all three, since this is the case a caller will meet (point 9).
- **"used to answer wrongly"**: see point 9.
- **Change 1**: see points 1 and 2.

One remark, no change: the bullets of the changelog end in a pull-request
link, and the plan's do not. That follows what was done for #46, where the
link came in a later commit (`52dbf80`). The plan could say so.

### 12. `cabal haddock` and `cabal check` pass (one line to add)

On the last stage (`review/s3b-haddock.log`, `review/s3b-cabal-check.log`):
`cabal haddock all --disable-documentation` exits 0 and writes the
documentation. Its three lines with "Warning" are "could not find link
destinations" for types of `monad-logger`, which that flag causes. `cabal
check` reports no errors or warnings. Both are steps of the `cabal-ci` target
of the Makefile, and the plan's rules name only the suite and the formatter.
Change to the plan: add the two commands to the verification of each Haskell
branch.

### 13. Staging

One implementor per repository can carry out each branch from the plan. The
Lean side is ready: `lean_cN.py` takes the root of a tree, each is the edit of
one stage on top of the one before, and `rebuild.sh` shows they apply in
order. Three things are missing for the Haskell side and one for both:

- **`apply.py` and `apply_tests.py` are cumulative from the base.**
  `apply.py <dir> 2` makes the edit of change 1 first and asserts that its old
  text is there, so it fails on a branch that already has change 1. The plan
  does not say how the implementor is to use them. Change to the plan: say
  that the Haskell edits are the diffs printed in the plan and that the
  scripts rebuild a stage from a copy of `refactor/var-natural` for
  comparison; or make the scripts take a single stage.
- **The edit of point 1** is in neither script. It does not collide with the
  later edits: `apply.py` for stages 2 and 3 applies with it in place, which is
  how every stage of point 7 was built.
- **The Lean branch of change 1 mirrors a Haskell commit that holds the edit
  of point 1.** The plan should say that the Lean has no change for it, so
  that the implementor does not look for one.
- **`make format-check` needs the git checkout** (`git ls-files`). It works in
  the worktree, which is where the implementor is. In a scratch copy,
  `fourmolu -m check` on the two files is the equivalent.

The order "Haskell branch first, then its Lean branch at that commit" is
stated and is enough.

## The changes asked for, together

Haskell, change 1:

1. Add the edit of point 1 (with the removed import), a changelog sentence and
   a commit bullet; size +22 −21.
2. Describe the branch as "the two impossible branches on the result of the
   phase-one pivoting end in their `error`", not "the impossible branches of
   phase one fail in every monad".

Haskell, change 3:

3. README, "Solving": `(MonadIO m, MonadLogger m) =>` becomes `(MonadLogger m)
   =>` on `twoPhaseSimplex`.
4. Doc comment of `optimizeFeasibleSystem` and README: add "A key with
   coefficient 0 counts as a mention."
5. Changelog: "where it used to answer wrongly" becomes "where it could answer
   wrongly".
6. Suggested: the README sentence of point 9 on the `feasibleSystem` of a
   `SimplexResult`.

Haskell, all branches:

7. Verification: add `cabal haddock all --disable-documentation` and `cabal
   check`.
8. Say how `apply.py` and `apply_tests.py` are to be used, or make them take a
   single stage.

Lean:

9. Change 1: say that the edit of point 1 has no mirror.
10. Change 3: mirror item 4 in the doc comment of `optimizeFeasibleSystem`.
11. Change 3, "README and records": add the sentence of
    `haskell-expected/README.md` on whose blocks `errors.ghci` holds, and the
    matching sentence in the header of `errors.ghci`.

For the owner: the measured cost of decision 2 (point 6).
