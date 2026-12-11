# Plan: three follow-up changes to the Haskell solver and their Lean mirrors

Planner's plan for `planner-brief.md`. Findings and open decisions are in
`planner-report.md`.

Every change below was tried before it was written down. The Haskell edits were
applied to copies of `hs-followups` and the suite was run on each; the Lean
edits were applied to copies of this library and built, with the tests
regenerated from the changed Haskell. The six main theorems keep their
statements in all three changes (`solve_sound`, `solve_correct`,
`twoPhaseSimplexTotal_sound`, `twoPhaseSimplexTotal_agrees`,
`exists_fuel_twoPhaseSimplex_eq_ok`, `twoPhaseSimplex_error`), and the files
that state them, `Proofs/Termination.lean` and `Solver/Total.lean`, are not
edited at all.

The Lean statements, the Lean and Haskell diffs and the inventory listings
shown in this file are copied from the scratch work by `scratch/make_plan.py`
(from `scratch/plan.template.md`); none of them is typed here. The proposed
README and changelog text and the commit messages are written here. The
scratch work is:

- Lean: `docs/process/followups/scratch/` in this worktree. `rebuild.sh` builds
  the three stages from the worktree (`build/c1`, `build/c2`, `build/c3`) with
  `lean_c1.py`, `lean_c2.py`, `lean_c3.py`, and writes the diffs, build logs and
  statement inventories that this plan cites. The `build/` directory is not
  kept; run the script to get it back.
- Haskell: `/Users/junaid/Documents/personal/git/simplex-method/.local-reviews/followups/scratch/`
  (`apply.py`, `apply_tests.py`, the copies `c1`, `c2`, `c3` and the logs;
  `notes.md` one level up lists them).

## Branches and order

| Change | Haskell branch | Lean branch |
|---|---|---|
| 1 | `fix/phase-one-unbounded-is-impossible` (exists; checked out in `hs-followups`, on `refactor/var-natural`) | `mirror/phase-one-unbounded-is-impossible` (exists; checked out in `lean-followups`, on `proof/total`) |
| 2 | `fix/optimal-map-without-objective-row`, on the branch of change 1 | `mirror/optimal-map-without-objective-row`, on the branch of change 1 |
| 3 | `fix/reject-clashing-objective`, on the branch of change 2 | `mirror/reject-clashing-objective`, on the branch of change 2 |

For each change the Haskell branch is committed first. Its Lean branch then
records the Haskell output at that commit and cites the commit in the README.
Below, `<H1>`, `<H2>`, `<H3>` stand for the short hashes of the heads of the
three Haskell branches (`git -C <hs worktree> rev-parse --short HEAD`), which
do not exist yet.

## Rules

Haskell branches:

- One commit per branch with the message given below. No co-author trailer.
- `nix develop -c cabal test` passes with the example count given below, and
  the build prints no warning (the package builds with `-Wall`).
- `nix develop -c make format-check` is clean.
- The changelog entry goes at the top of "Unreleased changes". No edit outside
  the files named.

Lean branches, as for the earlier branches:

- Lean 4.36.0, core and `Std` only. No `sorry`, `axiom`, `native_decide`,
  `unsafe` or `partial`. Standard axioms only. No warnings. `autoImplicit
  false`. Every declaration has a doc comment. New lines keep to 100 columns,
  string literals excepted, as the edited files do today.
- The mirror is function for function: the Lean edit is the Haskell edit.
- No statement of a main theorem changes. Not edited in any of the three
  branches: `Spec.lean`, `SpecSanity.lean`, `SpecTermination.lean`,
  `SpecTerminationSanity.lean`, `Types.lean`, `Util.lean`,
  `Proofs/Termination.lean`, `Solver/Total.lean`, `Test/Total.lean`,
  `Test/Util.lean`, `Test/Support.lean`.
- Expected values of the tests are never edited by hand. `Test/TwoPhase.lean`
  is written by `docs/process/port-two-phase/haskell-expected/gen_tests.py`
  from the `.out` files, and the `.out` files are what the `.ghci` scripts
  print on the Haskell branch.
- Commits carry no co-author trailer. No git writes by an implementor unless
  its brief says so.

---

## Change 1: phase one's "could not pivot" branch becomes an `error`

### Haskell: `fix/phase-one-unbounded-is-impossible`

**Edit**, `src/Linear/Simplex/Solver/TwoPhase.hs`, `runPhaseOne`, the `Nothing`
branch of `case mPhase1Dict of`:

```diff
{{hs change1-src.diff}}
```

The message has the shape of its neighbour ("Objective RHS is positive after
pivoting. This should be impossible. System ... (in Dict form) " followed by
the shown dictionary), and it is logged at `LevelError` before it is thrown,
as the neighbour is. The `error` is the last statement of the branch, so the
result of `runPhaseOne` is the error in every monad, a lazy one included.

**Tests.** None is added, because none can reach the branch: for every input of
`findFeasibleSolutionReserving` the branch is not taken. That is what the Lean
proves (`IsPhaseOneStart.not_unbounded`, and after this change
`findFeasibleSolutionReserving_error`). The existing suite is the test that
nothing else moved: **347 examples, 0 failures** before and after
(`scratch/base-test.log`, `scratch/c1-test.log` in the Haskell scratch).

**README.** No change.

**Changelog**, new first bullet of "Unreleased changes":

> - Call `error` when the pivoting of phase one reports an unbounded objective:
>   `findFeasibleSolution` used to log "could not pivot" and return `Nothing`,
>   which `twoPhaseSimplex` reports as infeasible. The phase-one objective is
>   minus a sum of non-negative artificial variables, so it is at most zero and
>   the branch cannot be reached. It now fails like the neighbouring impossible
>   branches, instead of answering "infeasible" for a state that would mean a
>   bug in the solver. No answer changes on any input.

**Commit message.**

```
fix(simplex): treat an unbounded phase-one objective as an internal error

- runPhaseOne calls error where it logged "could not pivot" and answered
  infeasible; the phase-one objective is at most zero, so the branch is
  unreachable
```

### Lean: `mirror/phase-one-unbounded-is-impossible`

**Code and proof edit.** The whole of it, in three files (`scratch/c1.diff`):

```diff
{{lean c1.diff}}
```

`Proofs/PhaseOneDefs.lean` holds the text of `runPhaseOne` cut in two
(`phaseOneFinish`), and `runPhaseOne_eq` proves by `rfl` that the cut changed
nothing, so the same edit is made there.

**Statement changes.** One, a helper of the phase-one files that no other
proof uses:

```lean
-- before
{{stmt base Proofs/PhaseOneFinish.lean phaseOneFinish_of_none}}

-- after
{{stmt c1 Proofs/PhaseOneFinish.lean phaseOneFinish_of_none}}
```

**Proof changes.** That lemma only. Everything else compiles as it is:

- `phaseOneFinish_cases` closes the case "`simplexPivot` answered `none`" with
  `IsPhaseOneStart.not_unbounded` and never looks at what the branch returns.
  So `phaseOneFinish_none`, `phaseOneFinish_error`, `runPhaseOne_error`,
  `findFeasibleSolutionReserving_error` and `twoPhaseSimplex_error` absorb the
  new site with no edit.
- `runPhaseOne_refines` (`Proofs/Fuel.lean`) follows the `do` block with
  `Refines.refl` for everything after the run of `simplexPivot`, so it does not
  see the branch either.

Kernel-level inventory of the difference (`scratch/invdiff-base-c1.out`; a
theorem is listed when the hash of its statement changes, a definition when its
type or its value does):

```
{{lean invdiff-base-c1.out}}
```

**Comments and docs that become false, to be rewritten.**

- `Proofs/PhaseOne.lean`, module doc, "## The errors": the list of "impossible"
  errors on the paths of phase one gains "objective is unbounded in phase one".
- `Proofs/PhaseOneFinish.lean`, doc comment of `phaseOneFinish_cases`: "No
  other error is possible: the fold does not throw, the objective row is
  present, and its constant is not positive" gains "and the run is not
  unbounded".
- `Proofs/PhaseOneFinish.lean`, the section comment before
  `phaseOneFinish_of_isEmpty` ("Four lemmas evaluate `phaseOneFinish`") stays
  true.

**Tests.** From the Haskell worktree at `<H1>`, with `$D` the directory
`docs/process/port-two-phase/haskell-expected` of this worktree:

```
for s in solver functions fuel gaps errors; do
  nix develop -c cabal repl -v0 lib:simplex-method < $D/$s.ghci > $D/$s.out
done
```

then, in this worktree, `python3 $D/gen_tests.py`. Expected, as found in
scratch: **no `.out` file changes and `Test/TwoPhase.lean` does not change**
(301 blocks, 327 guards). This is also the first time the scripts are run on a
Haskell with `Var = Natural`: they run unchanged, and on `refactor/var-natural`
itself they print exactly the recorded output.

**README and records.**

- `README.md`, first section. The mirrored commit moves from `2da3c6f` to
  `<H1>`, which is five commits later: a test, a changelog link, the change of
  `Var` from `Int` to `Natural`, a test, and change 1. Replace the first
  sentence of the second paragraph by:

  > The solver mirrors the Haskell library `simplex-method` as it is at commit
  > `<H1>` of https://github.com/rasheedja/simplex-method (branch
  > `fix/phase-one-unbounded-is-impossible`, not yet merged when this was
  > written). It was ported from commit `2da3c6f` (pull request #46); changes
  > made to the Haskell solver since then are made here too, and
  > `docs/process/followups/` records them.

- `README.md`, "Agreement with the Haskell library", the paragraph of known
  differences. "variable ids are `Nat` where the Haskell, at that commit, has
  `Int`" is no longer a difference. Replace the sentence by: "Variable ids are
  `Nat`; the Haskell has `Natural` (at the ported commit it had `Int`)." The
  last paragraph of the section becomes: "The process records under
  `docs/process/` call the ported commit `7e29aee`, its hash before the branch
  was rewritten; the source tree is the same."
- `README.md`, same section, the two bullets on evidence. Add to the first:
  "The runs were recorded again at the mirrored commit." Add to the second:
  "These runs were made at the ported commit, before the later changes."
- `docs/process/port-two-phase/haskell-expected/README.md`, "Rerun and
  compare": "From the Haskell checkout (`hs-fix`, `src` at commit `7e29aee`)"
  becomes "From a checkout of the Haskell library at the commit the root
  `README.md` names".

**Commit message.**

```
feat: mirror the Haskell's error for an unbounded phase-one objective

- runPhaseOne throws .impossible where it answered "infeasible" for a run of
  simplexPivot that reports "unbounded"; phase one never takes the branch
- The README names the mirrored Haskell commit
```

---

## Change 2: the result map no longer holds the objective row

### Haskell: `fix/optimal-map-without-objective-row`

**Edit**, `src/Linear/Simplex/Solver/TwoPhase.hs`, `optimizeFeasibleSystem`:

```diff
{{hs change2-src.diff}}
```

`restoreSign` and `valueOf` go. `isMax` is still used by `phase2ObjectiveRow`,
so no import changes.

**What depends on the entry.** Nothing in the repository:

- The suite passes unchanged with the edit: **347 examples, 0 failures**
  (`scratch/c2-test.log`). No test reads the map at the objective variable.
- `twoPhaseSimplex` does not change: `postprocess` already restricted the map
  to the original variables. The 127 recorded runs of `twoPhaseSimplex` in the
  Lean test data print the same output before and after, and so do the 600
  random systems of `random.ghci`.
- The README says of `varValMap` that it "contains values for original
  decision variables", which was false for a direct call of
  `optimizeFeasibleSystem` and is now true.
- The changelog entries for #34 and #22 describe `displayResults` as it was;
  they are history and stay.

**Tests to add**, `test/Linear/Simplex/Solver/TwoPhaseSpec.hs`, a new `describe`
before "constant constraints". The expected values are from a run
(`scratch/t2-on-c2-test.log`: **350 examples, 0 failures**). On the code
without the edit the three new tests fail, and only they
(`scratch/t2-on-c1-test.log`: 350 examples, 3 failures, each "expected
`fromList [(1,5 % 1)]` but got `fromList [(1,5 % 1),(3,5 % 1)]`" or the like).

```diff
{{hs change2-test.diff}}
```

**README**, section "Phase One And Phase Two", after the code block of
`optimizeFeasibleSystem`, add:

> For an `Optimal` outcome the map holds variable values only. The slack and
> artificial variables and the solver's objective variable are left out; use
> `computeObjective` for the objective value.

**Changelog**, new first bullet:

> - Breaking change for direct callers of `optimizeFeasibleSystem`: the
>   `Optimal` variable map no longer holds the solver's objective row. The map
>   used to carry one extra entry, keyed by the feasible system's
>   `objectiveVar`, with the objective value (sign-restored for a
>   minimisation). It now holds variable values only; `computeObjective` gives
>   the objective value. `twoPhaseSimplex` is unchanged, since `postprocess`
>   already dropped the entry. The entry is what turned a clash of variable ids
>   into a wrong variable value in the bug fixed in #46.

**Commit message.**

```
fix(simplex)!: keep the objective row out of optimizeFeasibleSystem's variable map

- displayResults drops the objective variable's row with the slack and
  artificial rows, so the map holds variable values only
- Add tests that pin the map for a maximisation, a minimisation and a system
  with an artificial variable

BREAKING CHANGE: a direct caller of optimizeFeasibleSystem that read the
objective value from the map at objectiveVar must use computeObjective.
```

### Lean: `mirror/optimal-map-without-objective-row`

**Code edit**, `Solver/TwoPhase.lean` (from `scratch/c2.diff`).
`displayResults.restoreSign` and `displayResults.valueOf` are deleted, and
`displayResults` loses its first parameter: it no longer captures the
objective.

```diff
{{diffpart c2.diff Solver/TwoPhase.lean}}
```

**Statement changes.** Four theorems change and one is deleted
(`scratch/invdiff-c1-c2.out`):

```
{{lean invdiff-c1-c2.out}}
```

1. `Proofs/PhaseTwo.lean`, what `displayResults` reports. It now speaks of
   every variable: no side condition `v ≠ z`, and no sentence about a value
   that "no statement needs".

   ```lean
   -- before
   {{stmt c1 Proofs/PhaseTwo.lean exists_displayResults_eq_optimal}}

   -- after
   {{stmt c2 Proofs/PhaseTwo.lean exists_displayResults_eq_optimal}}
   ```

2. `Proofs/PhaseTwo.lean`, the inversion lemma for "optimal": only the
   arguments of `displayResults`.

   ```lean
   -- before
   {{stmt c1 Proofs/PhaseTwo.lean optimizeFeasibleSystem_eq_ok_optimal}}

   -- after
   {{stmt c2 Proofs/PhaseTwo.lean optimizeFeasibleSystem_eq_ok_optimal}}
   ```

3. `Proofs/PhaseTwo.lean`, **"optimal" is true**. The conclusion was "the
   constraints hold, and the point is non-negative off the objective
   variable". It becomes "the point is a `NonnegSolution`", the same notion the
   competitors `y` are stated with. This is stronger.

   ```lean
   -- before
   {{stmt c1 Proofs/PhaseTwo.lean optimizeFeasibleSystem_optimal}}

   -- after
   {{stmt c2 Proofs/PhaseTwo.lean optimizeFeasibleSystem_optimal}}
   ```

4. `Proofs/Sound.lean`, phase two's "optimal" in the terms of the transformed
   problem. It needed the keys of every objective of the list to be reserved,
   to know that the problem does not mention the objective variable. It now
   needs the keys of its own objective only, like its sibling for "unbounded".

   ```lean
   -- before
   {{stmt c1 Proofs/Sound.lean isOptimalNonneg_of_optimizeFeasibleSystem_eq_ok}}

   -- after
   {{stmt c2 Proofs/Sound.lean isOptimalNonneg_of_optimizeFeasibleSystem_eq_ok}}
   ```

5. `Proofs/Nonneg.lean`: **deleted**, with no use left.

   ```lean
   {{stmt c1 Proofs/Nonneg.lean feasibleNonneg_of_nonneg_of_ne}}
   ```

**What gets simpler, and what can be deleted.**

- `feasibleNonneg_of_nonneg_of_ne`: deleted. `isOptimalNonneg_of_…` uses the
  plain `feasibleNonneg_of_nonneg`.
- In `isOptimalNonneg_of_optimizeFeasibleSystem_eq_ok`: the six-line proof that
  the problem does not mention the objective variable (`hz`) is deleted; the
  proof is two steps.
- In `exists_displayResults_eq_optimal`: the case split on the objective
  variable and the unfolding of `valueOf` go; the lemma is one membership
  rewrite and two cases.
- In `optimizeFeasibleSystem_optimal`: the middle conjunct and its hypothesis
  `v ≠ fs.objectiveVar` go.
- Two whole passages of documentation go (below): "What 'optimal' says, and
  what it leaves out" in `Proofs/PhaseTwo.lean`, and the first of the two
  reasons under "Non-negative on the mentioned variables, not everywhere" in
  `Proofs/Nonneg.lean`.

**Proof changes.** The proofs of the four changed statements, and one call
site in `Proofs/Sound.lean` (`twoPhaseSimplex_optimal_and_keys` passes
`hres tObj (List.of_mem_zip hpair).2` where it passed `hres`). All of them, as
built in scratch, are in `scratch/c2.diff` (46 lines added, 77 removed, over
`Solver/TwoPhase.lean`, `Proofs/PhaseTwo.lean`, `Proofs/Sound.lean` and
`Proofs/Nonneg.lean`); `scratch/lean_c2.py` makes exactly that edit.
`Proofs/Fuel.lean` compiles unchanged.

**Comments and docs that become false, to be rewritten.**

- `Proofs/PhaseTwo.lean`, module doc: the statement of
  `optimizeFeasibleSystem_optimal` in the code block; the section "## What
  'optimal' says, and what it leaves out", which is replaced by two sentences
  (the reported map holds the values of the variables and nothing else, so
  read as an assignment it is a `NonnegSolution`: 0 at the objective variable
  and at the slack and artificial variables); item 4 of "How the proofs are
  organised" ("at every variable that is not a slack variable, an artificial
  variable or the objective variable" becomes "and 0 at those").
- `Proofs/Nonneg.lean`, module doc: under "Non-negative on the mentioned
  variables, not everywhere", the first bullet ("the map phase two reports
  also holds the objective variable …") is deleted; the second reason stands
  alone. "Contents" loses `feasibleNonneg_of_nonneg_of_ne`. The intro of the
  section "The bridge to 'non-negative at every variable'" loses "with one
  exception: the map phase two reports also holds the objective variable" and
  its second bullet.
- `Proofs/Preprocess.lean`, two comments (the design note on `GenInv.unapply`
  and the doc comment of `assignmentOf_unapplyTransformsToVarMap`) give "the
  objective variable" as the example of a junk key in a reported map. The
  theorem is still stated for every map; drop the example ("including one with
  keys that are no variable of the transformed problem"). Comments only.
- `Proofs/Sound.lean`: the doc comment of
  `isOptimalNonneg_of_optimizeFeasibleSystem_eq_ok` (in the diff above).

**Tests.** Record the five `.out` files again at `<H2>` and run `gen_tests.py`,
as in change 1. Expected, as found in scratch (`scratch/c2-tests.diff`):

- `solver.out`: 7 result lines change, each by losing the entry of the
  objective variable (`bland-2b`, `bland-4`, `artificial-3b`,
  `basic-objective-1b`, `basic-objective-1c`, `reserved-2b`, `reserved-6b`).
- `fuel.out`: block `fuel-8`, its result line and its logged "Found optimal
  solution" line, and four more logged lines of that kind in the
  `twoPhaseSimplex` blocks `fuel-1`, `fuel-2` and `fuel-3`. The logged pivots,
  and so the fuels, do not change.
- `gaps.out`: `gap-ratio-1` and `gap-display-1`.
- `functions.out`, `errors.out`: unchanged.
- `Test/TwoPhase.lean`: **11 guards change** (11 lines removed, 11 added), all
  expected values of `optimizeFeasibleSystem`; still 327 guards. `reserved-2b`
  becomes `.optimal (varLitMap [])`: it is the wrong answer change 3 removes.
  The diff is `scratch/c2-tests.diff`.

`Test/Total.lean` does not change (`python3
docs/process/proof-total/gen_total_tests.py --check`).

**README.** First section: `<H1>` becomes `<H2>` and the branch name becomes
`fix/optimal-map-without-objective-row`. Nothing else: the counts of guards
and of recorded runs are the same.

**Commit message.**

```
feat: mirror the result map without the objective row

- displayResults drops the objective variable's row; restoreSign and valueOf
  are gone
- optimizeFeasibleSystem_optimal says the reported point is a solution that is
  non-negative at every variable; feasibleNonneg_of_nonneg_of_ne is deleted
- Regenerate the 11 guards whose expected map held the objective variable
```

---

## Change 3: `optimizeFeasibleSystem` rejects an objective it cannot handle

### Decision on the fix

The orchestrator's proposal is kept: `optimizeFeasibleSystem` calls `error`
when a key of the objective is a slack, artificial or objective variable id of
the feasible system. Three details were settled by trying it:

- **The check is on keys, coefficient 0 included.** That is the condition the
  Lean proofs need (`Represents.fresh` speaks of keys), it is what `Mentions`
  of the specification means, and it is one `M.restrictKeys`.
- **The result is the error, not a discarded action.** The check is a guard
  whose branch ends in `error`. Written as `unless … $ error …` followed by the
  rest of the `do` block, a lazy monad (`NoLoggingT Identity`, which the suite
  uses) would skip the error and return the wrong answer. A test pins this.
- **The exception text is static.** The clashing ids go to the `LevelError` log
  line, not into the exception. The Lean mirror carries the static text of
  each Haskell message, and the generator of the Lean tests compares the two
  texts as they are, so a static text is mirrored and tested exactly with no
  new rule in the generator.

A variable of the objective that is in no constraint and is none of the
allocated ids is accepted, and is handled correctly: it is a free non-negative
column. By evaluation (`scratch/eval3-c3.out`): over `x1 <= 5`, `Max x7` is
unbounded, `Min x7` is optimal with every variable 0, `Max x1 - x7` is optimal
at `x1 = 5`. By enumeration (`scratch/Fuzz3.hs`, `scratch/fuzz3-c3.out`): on
51,750 small problems the pairing `findFeasibleSolution` then
`optimizeFeasibleSystem` agrees with `twoPhaseSimplex` on all 11,990 feasible
ones where the check passes, and throws on all 16,480 where it does not;
before the change 2,319 of those 16,480 were answered wrongly. And by proof:
see the Lean branch, where the two theorems "optimal is true" and "unbounded
is true" lose their hypothesis on the keys of the objective.

Alternatives, and why not: see `planner-report.md`.

### Haskell: `fix/reject-clashing-objective`

**Edit**, `src/Linear/Simplex/Solver/TwoPhase.hs`:

```diff
{{hs change3-src.diff}}
```

The body of `optimizeFeasibleSystem` moves under `| otherwise = do` and is
re-indented; one of its lines is re-broken by `fourmolu`. Nothing else in it
changes.

**Tests to add**, `test/Linear/Simplex/Solver/TwoPhaseSpec.hs`, in the
`describe "objective-only variable allocation"`, after its first test. The
expected values are from a run (`scratch/t3-on-c3-test.log`: **356 examples, 0
failures**). On the code without the edit the first five fail, with "did not
get expected exception: ErrorCall" (`scratch/t3-on-c2-test.log`: 356 examples,
5 failures). The sixth pins the accepted case and passes either way.

```diff
{{hs change3-test.diff}}
```

No existing test changes: every existing direct call of
`optimizeFeasibleSystem` has an objective over variables of the constraints,
or over variables that were reserved.

**README**, section "Phase One And Phase Two", rewritten. It recommends
`findFeasibleSolution` for every use today, and its two signatures still show
the `MonadIO` constraint that #31 removed.

> ## Phase One And Phase Two
>
> The lower-level phase functions do not apply `VarDomainMap` transformations:
> every variable is taken to be non-negative. Use them when the system is
> already in that form, or call `twoPhaseSimplex` when solving a problem with
> variable domain metadata.
>
> Phase one finds a feasible system:
>
> ```haskell
> findFeasibleSolution ::
>   (MonadLogger m) =>
>   [PolyConstraint] ->
>   m (Maybe FeasibleSystem)
>
> findFeasibleSolutionReserving ::
>   (MonadLogger m) =>
>   Set Var ->
>   [PolyConstraint] ->
>   m (Maybe FeasibleSystem)
> ```
>
> Phase one gives ids to its own slack, artificial and objective variables,
> above every id it knows of. `findFeasibleSolution` knows the variables of the
> constraints only. Use it to decide feasibility, or when every objective you
> will optimise mentions only variables of the constraints. When an objective
> may mention a variable that is in no constraint, use
> `findFeasibleSolutionReserving` and pass the variables of the objectives, so
> that phase one keeps its own ids off them:
>
> ```haskell
> let reserved = collectAllVars objectives []
> mFeasibleSystem <- findFeasibleSolutionReserving reserved constraints
> ```
>
> Phase two optimises one objective over a feasible system:
>
> ```haskell
> optimizeFeasibleSystem ::
>   (MonadLogger m) =>
>   ObjectiveFunction ->
>   FeasibleSystem ->
>   m OptimisationOutcome
> ```
>
> For an `Optimal` outcome the map holds variable values only. The slack and
> artificial variables and the solver's objective variable are left out; use
> `computeObjective` for the objective value.
>
> `optimizeFeasibleSystem` calls `error` when the objective mentions an id that
> the feasible system uses for a slack, artificial or objective variable. That
> is the case `findFeasibleSolutionReserving` exists to prevent.

**Changelog**, new first bullet:

> - `optimizeFeasibleSystem` calls `error` when the objective mentions a
>   variable id that the feasible system uses for a slack, artificial or
>   objective variable, where it used to answer wrongly. This happens when a
>   variable of the objective is in no constraint and the feasible system comes
>   from `findFeasibleSolution`, which cannot keep its fresh ids off an
>   objective it never sees: `Max x2` over `x1 <= 5` came back optimal where
>   the truth is unbounded. Build the feasible system with
>   `findFeasibleSolutionReserving`, passing the objectives' variables, as
>   `twoPhaseSimplex` does. A key with coefficient 0 counts as a mention. An
>   objective variable that is in no constraint and is none of those ids is
>   still accepted, as a free non-negative variable. `twoPhaseSimplex` is
>   unchanged. The README now documents `findFeasibleSolutionReserving` and
>   says when to use it.

**Commit message.**

```
fix(simplex)!: reject an objective that mentions an id phase one allocated

- optimizeFeasibleSystem calls error when a key of the objective is a slack,
  artificial or objective variable id of the feasible system; it used to
  answer wrongly
- Add tests for each kind of id, a zero coefficient, a pure monad and the
  accepted case
- Document findFeasibleSolutionReserving in the README

BREAKING CHANGE: findFeasibleSolution followed by optimizeFeasibleSystem
throws for an objective over a variable whose id phase one reused; use
findFeasibleSolutionReserving.
```

### Lean: `mirror/reject-clashing-objective`

**Code edit**, `Solver/TwoPhase.lean` (from `scratch/c3.diff`). The `where`
binding `clashingTerms` becomes `optimizeFeasibleSystem.clashingTerms`, with
the variables it captures as parameters; the guard becomes an `if`; the
`error` becomes `throw (.impossible "<the static text>")`.

```diff
{{diffpart c3.diff Solver/TwoPhase.lean}}
```

**Statement changes** (`scratch/invdiff-c2-c3.out`):

```
{{lean invdiff-c2-c3.out}}
```

Unchanged, as the brief requires: `optimizeFeasibleSystem_error`,
`exists_dict_optimizeFeasibleSystem_ok`, and through them
`twoPhaseSimplex_error`, `terminates_of_simplexPivot` and everything in
`Proofs/Termination.lean` and `Solver/Total.lean`, none of which is edited.
Their statements after the change, for the record:

```lean
{{stmt c3 Proofs/PhaseTwo.lean optimizeFeasibleSystem_error}}

{{stmt c3 Proofs/PhaseTwo.lean exists_dict_optimizeFeasibleSystem_ok}}
```

The idea. The phase-two proofs used `hkeys` (every key of the objective is
reserved or is a key of a constraint) only through `Represents.fresh`, to get:
no key of the objective is a slack variable, an artificial variable or the
objective variable. That conclusion is exactly what the new check decides. So
the internal lemmas take it as their hypothesis `hfresh`, and there are two
ways to get it: from `hkeys` (`fresh_of_keys`), which shows the new branch is
not reached; or from a run that answered
(`fresh_of_optimizeFeasibleSystem_eq_ok`), which needs no hypothesis on the
objective at all.

1. New in `Proofs/PhaseTwo.lean`:

   ```lean
   {{stmt c3 Proofs/PhaseTwo.lean FeasibleSystem.Represents.fresh_of_keys}}

   {{stmt c3 Proofs/PhaseTwo.lean isEmpty_clashingTerms_iff}}

   {{stmt c3 Proofs/PhaseTwo.lean optimizeFeasibleSystem_of_not_fresh}}

   {{stmt c3 Proofs/PhaseTwo.lean optimizeFeasibleSystem_of_fresh}}

   {{stmt c3 Proofs/PhaseTwo.lean fresh_of_optimizeFeasibleSystem_eq_ok}}
   ```

   `optimizeFeasibleSystem_of_not_fresh` and `optimizeFeasibleSystem_of_fresh`
   are now the only places outside `Proofs/Fuel.lean` where
   `optimizeFeasibleSystem` is unfolded.

2. Deleted from `Proofs/PhaseTwo.lean`: `Represents.objectiveVar_not_mem`. With
   `hfresh` in hand it is `fun hm => (hfresh _ hm).2.2 rfl`, written at its
   three uses.

3. The three lemmas about the dictionary phase two starts on take `hfresh`
   where they took `hkeys`. Their conclusions do not change. For example:

   ```lean
   -- before
   {{stmt c2 Proofs/PhaseTwo.lean FeasibleSystem.Represents.feasible_insert_phase2ObjectiveRow}}

   -- after
   {{stmt c3 Proofs/PhaseTwo.lean FeasibleSystem.Represents.feasible_insert_phase2ObjectiveRow}}
   ```

   The same for `Represents.holds_of_feasiblePoint_phase2` and
   `Represents.exists_feasiblePoint_phase2`.

4. `optimizeFeasibleSystem`, taken apart. The two "answer" lemmas gain the
   conjunct that the check passed; the other two take `hfresh`.

   ```lean
   -- before
   {{stmt c2 Proofs/PhaseTwo.lean optimizeFeasibleSystem_eq_ok_unbounded}}

   {{stmt c2 Proofs/PhaseTwo.lean optimizeFeasibleSystem_eq_ok_optimal}}

   {{stmt c2 Proofs/PhaseTwo.lean optimizeFeasibleSystem_eq_ok_of_simplexPivot_eq_ok}}

   {{stmt c2 Proofs/PhaseTwo.lean optimizeFeasibleSystem_eq_error}}

   -- after
   {{stmt c3 Proofs/PhaseTwo.lean optimizeFeasibleSystem_eq_ok_unbounded}}

   {{stmt c3 Proofs/PhaseTwo.lean optimizeFeasibleSystem_eq_ok_optimal}}

   {{stmt c3 Proofs/PhaseTwo.lean optimizeFeasibleSystem_eq_ok_of_simplexPivot_eq_ok}}

   {{stmt c3 Proofs/PhaseTwo.lean optimizeFeasibleSystem_eq_error}}
   ```

5. **"Optimal" is true** and **"unbounded" is true** lose the hypothesis
   `hkeys`. They are stronger: they now hold for every objective, because a run
   that answered passed the check.

   ```lean
   -- before
   {{stmt c2 Proofs/PhaseTwo.lean optimizeFeasibleSystem_optimal}}

   {{stmt c2 Proofs/PhaseTwo.lean optimizeFeasibleSystem_unbounded}}

   -- after
   {{stmt c3 Proofs/PhaseTwo.lean optimizeFeasibleSystem_optimal}}

   {{stmt c3 Proofs/PhaseTwo.lean optimizeFeasibleSystem_unbounded}}
   ```

   With `findFeasibleSolution_some` these say that every answer of
   `findFeasibleSolution` followed by `optimizeFeasibleSystem` is true, for
   every objective. Before this change that needed `hkeys`, which that pairing
   does not give.

6. `Proofs/Sound.lean`: the two restatements lose `hkeys` the same way.

   ```lean
   -- before
   {{stmt c2 Proofs/Sound.lean isOptimalNonneg_of_optimizeFeasibleSystem_eq_ok}}

   {{stmt c2 Proofs/Sound.lean isUnboundedNonneg_of_optimizeFeasibleSystem_eq_ok}}

   -- after
   {{stmt c3 Proofs/Sound.lean isOptimalNonneg_of_optimizeFeasibleSystem_eq_ok}}

   {{stmt c3 Proofs/Sound.lean isUnboundedNonneg_of_optimizeFeasibleSystem_eq_ok}}
   ```

   So the soundness of `twoPhaseSimplex` no longer uses the fact that the
   reserved set holds the keys of the objectives. That fact is still used, in
   `Proofs/Termination.lean`, for "the only error is running out of fuel" and
   for termination.

**Proof changes.** `Proofs/Fuel.lean`: `optimizeFeasibleSystem_refines` gets a
`split` for the check. `Proofs/PhaseTwo.lean`: the sections "The dictionary
phase two starts on", "taken apart" (rewritten, with a new section "The check
of the objective" before it) and "The main theorems". `Proofs/Sound.lean`: the
two lemmas and their two call sites, where the binding of the fact about the
reserved set becomes `-`. All of them, as built in scratch, are in
`scratch/c3.diff` (181 lines added, 79 removed, over `Solver/TwoPhase.lean`,
`Proofs/Fuel.lean`, `Proofs/PhaseTwo.lean` and `Proofs/Sound.lean`);
`scratch/lean_c3.py` makes exactly that edit.

**Comments and docs that become false, to be rewritten.**

- `Proofs/PhaseTwo.lean`, module doc: the code block of the four main
  theorems (two lose `hkeys`); the opening paragraph ("the only error is
  running out of fuel" holds under `hkeys`); "## The two hypotheses" (`hkeys`
  is now a hypothesis of the error theorem and of the termination form only,
  and the sentence "phase two would also run on an objective that mentions the
  objective variable, and what it then answers says nothing about the problem"
  is replaced: phase two now rejects such an objective, which is the one
  "impossible" error a direct caller can reach); "## The errors" ("Phase two
  has no 'impossible' error of its own" becomes: it has one, the check, which
  `hkeys` excludes); item 5 of "How the proofs are organised" (six statements,
  two of which unfold the function).
- `Proofs/Sound.lean`, module doc, "How the proof is organised": the paragraph
  "The set of reserved ids that `twoPhaseSimplex` hands to phase one appears as
  'some set that holds every key of every transformed objective'. That is all
  any proof uses of it" gains: the proofs of this file do not use it;
  `Proofs/Termination.lean` does.
- `Proofs/PhaseOne.lean`, module doc, "## The errors", last sentence ("The
  errors of `pivot` and `simplexPivot` can also be reached from phase two,
  which has to exclude them on its own path") stays true.
- `Solver/TwoPhase.lean`, module doc: under "`findFeasibleSolution` performs
  phase one", nothing changes; the doc comments of `optimizeFeasibleSystem` and
  `findFeasibleSolution` are in the diff above.

**Tests.** The recording scripts change, because one recorded call now throws
and the new behaviour needs blocks of its own. The edit is
`scratch/scripts_c3.py`, applied to
`docs/process/port-two-phase/haskell-expected/`:

- `solver.ghci`: the block `reserved-2` keeps its phase-one half
  (`reserved-2a`) and loses its objective, so `reserved-2b` is no longer
  recorded there. Two new blocks, `reserved-7` and `reserved-8`, record an
  objective over a variable that is in no constraint and is none of the
  allocated ids, without and with artificial variables.
- `errors.ghci`: a new section with four blocks, `error-optimize-1` to
  `error-optimize-4`: the slack variable's id (the call that was
  `reserved-2b`), the objective variable's id, an artificial variable's id,
  and a key with coefficient 0.

Then record the five `.out` files at `<H3>` and run `gen_tests.py`, as in
change 1. `gen_tests.py` is not edited: it already turns an `error:` line into
`.error (.impossible "<text>")`. Expected, as found in scratch
(`scratch/c3-tests.diff`): 311 blocks and **337 guards** (327, less
`reserved-2b`, plus 7 and 4); `fuel.out`, `gaps.out` and `functions.out`
unchanged from change 2. The new and changed guards (`scratch/c3-tests.diff`):

```diff
{{lean c3-tests.diff}}
```

`Test/Total.lean` does not change.

**README and records.**

- `README.md`, first section: `<H2>` becomes `<H3>`, the branch name becomes
  `fix/reject-clashing-objective`.
- `README.md`, "Agreement with the Haskell library": "404 guards (327 in
  `Test/TwoPhase.lean`, 77 in `Test/Util.lean`), made from 378 recorded runs"
  becomes "414 guards (337 in `Test/TwoPhase.lean`, 77 in `Test/Util.lean`),
  made from 388 recorded runs". The sentence on `.impossible` ("Where the
  Haskell calls `error`, the Lean returns `.impossible` with the fixed text of
  the message; `twoPhaseSimplex` itself never does") gains: "A direct call of
  `optimizeFeasibleSystem` does, as the Haskell does, for an objective that
  mentions a slack, artificial or objective variable id of the feasible
  system."
- `docs/process/port-two-phase/haskell-expected/README.md`: "These are the
  only blocks whose input makes the Haskell throw" and "Apart from the four
  blocks of `errors.ghci`" now count eight blocks; the table row for
  `errors.ghci` is unchanged.

**Commit message.**

```
feat: mirror the check of the objective in optimizeFeasibleSystem

- optimizeFeasibleSystem throws .impossible when the objective mentions a
  slack, artificial or objective variable id of the feasible system
- The phase-two error and termination theorems keep their statements: with
  the objective's keys reserved the new branch is not reached
- optimizeFeasibleSystem_optimal and optimizeFeasibleSystem_unbounded lose the
  hypothesis on the keys of the objective: a run that answered passed the
  check
- Record the Haskell's error for four such objectives and regenerate the
  guards
```

---

## Verification, for each Lean branch

Run on the branch head, and where a comparison is named, on its parent too.

1. In a clean directory: `nix develop -c lake build` and `nix develop -c lake
   build Test`, with no warning in either log.
2. The banned-word grep of `docs/process/proof-total/checks.sh` (step 1 of
   it): no hit.
3. `nix develop -c lake env lean docs/process/proof-total/Axioms.lean` prints
   exactly `docs/process/proof-total/axioms.out`. That file holds the checked
   statements of `solve_terminates`, `solve_correct`, `twoPhaseSimplexTotal`,
   `twoPhaseSimplexTotal_sound`, `twoPhaseSimplexTotal_agrees` and
   `exists_fuel_twoPhaseSimplex_eq_ok` and the axioms of ten declarations, so
   equality shows those statements and their axioms unchanged. (Scratch:
   `scratch/axioms-c3.out` is identical to it.)
4. The kernel-level inventory,
   `docs/process/proof-bland/impl-review-scratch/Inventory.lean`, on the
   parent and on the head, compared with `scratch/invdiff.py`. The result must
   be the listing this plan shows for the change, plus whatever the doc-comment
   edits add (nothing: comments are not in the inventory). In particular none
   of `solve_sound`, `solve_correct`, `twoPhaseSimplexTotal_sound`,
   `twoPhaseSimplexTotal_agrees`, `exists_fuel_twoPhaseSimplex_eq_ok`,
   `twoPhaseSimplex_error` is listed.
5. `git diff --stat <parent>` over the files the rules name as not edited:
   empty.
6. `python3 docs/process/port-two-phase/haskell-expected/gen_tests.py --check`
   and `python3 docs/process/proof-total/gen_total_tests.py --check`: both
   pass. The "Rerun and compare" loop of the `haskell-expected` README, run in
   the Haskell worktree at the commit the README names, prints nothing.
7. Guard counts: `Test/TwoPhase.lean` 327, 327, 337 for the three branches;
   `Test/Util.lean` 77; `Test/Total.lean` 20.
8. The 600 random systems of `random.ghci`, as its README section describes,
   on both sides: no output from Lean. (Scratch: the Haskell prints the same
   600 results before change 1 and after change 3, and the Lean of `build/c3`
   agrees on all of them.)
9. For change 3, the mutation check of the generator on the new guards:
   `python3 gen_tests.py --mutate F.lean` and one error per guard that has a
   number to change.
10. The README claims that carry a number or a name are checked against the
    tree: the mirrored commit exists on the Haskell branch, the guard counts,
    the count of recorded runs.

For each Haskell branch: `nix develop -c cabal test` with the example count of
this plan (347, 350, 356), no warning in the build, `nix develop -c make
format-check` clean, and for changes 2 and 3 the new tests fail on the parent
commit's source as recorded above.
