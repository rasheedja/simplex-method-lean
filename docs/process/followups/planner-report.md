# Planner report: three follow-up changes

For `planner-brief.md`. The plan is `plan.md`.

## Outcome

All three changes work in both code bases, and no statement of a main theorem
has to change. Each was made in scratch copies of the Haskell and of the Lean,
the Haskell suite was run, the Lean library and tests were built, and the Lean
guards were regenerated from the changed Haskell. Nothing is blocked.

| | Haskell suite | Recorded Haskell runs that change | Lean statements that change | Lean build |
|---|---|---|---|---|
| Unchanged | 347 examples, 0 failures | (0 of 301: the scripts run as they are on `Var = Natural`) | | clean |
| Change 1 | 347, 0; no test can be added | 0 | 1 helper lemma | clean |
| Change 2 | 347, 0; 350 with 3 new tests | 10 results of `optimizeFeasibleSystem` | 4 changed, 1 deleted | clean, 11 guards regenerated |
| Change 3 | 347, 0; 356 with 6 more tests | 1 (it now throws); 11 new | 11 changed, 5 added, 1 deleted | clean, 327 → 337 guards |

"Clean" is `lake build` and `lake build Test` with no warning and no error. On
the last stage the output of `docs/process/proof-total/Axioms.lean` is
identical to the recorded `axioms.out`, and `Spec.lean`, `SpecSanity.lean`,
`SpecTermination.lean`, `SpecTerminationSanity.lean`, `Types.lean`,
`Util.lean`, `Proofs/Termination.lean`, `Solver/Total.lean`, `Test/Total.lean`
and `Test/Util.lean` are byte for byte the worktree's.

The check that the main theorems are unchanged is mechanical: the kernel-level
inventory of the earlier reviews (`proof-bland/impl-review-scratch/Inventory.lean`)
was run on each stage and compared. `solve_sound`, `solve_correct`,
`twoPhaseSimplexTotal_sound`, `twoPhaseSimplexTotal_agrees`,
`exists_fuel_twoPhaseSimplex_eq_ok` and `twoPhaseSimplex_error` are in none of
the difference lists (`scratch/invdiff-base-c3.out`).

Not done: the module-doc prose of the Lean files was not rewritten in scratch.
The plan lists each passage that becomes false and what it has to say. The
scratch holds the code, the statements, the proofs and the doc comments of the
changed declarations.

## Findings

### Change 1

- The branch is unreachable, so no Haskell test can reach it. The evidence
  that nothing moved is the unchanged suite and the unchanged recorded output.
- In Lean one lemma changes, `phaseOneFinish_of_none`, which only evaluates
  that branch and which nothing uses. The error theorems absorb the new site
  with no edit, because `phaseOneFinish_cases` already closed that case with
  `IsPhaseOneStart.not_unbounded` and never looked at what the branch
  returned.
- The message chosen: "findFeasibleSolution: Objective is unbounded in phase
  one. This should be impossible. System that could not be pivoted (in Dict
  form) " followed by the shown dictionary, logged at `LevelError` and then
  thrown, as the neighbouring branch does. The Lean carries the static part.

### Change 2

- Nothing in the Haskell repository depends on the entry: the suite passes
  unchanged, and `twoPhaseSimplex` prints the same result on all 127 recorded
  runs and on the 600 random systems. This confirms the earlier reviewer.
- The README sentence "`varValMap` contains values for original decision
  variables" was false for a direct call of `optimizeFeasibleSystem` and
  becomes true.
- In Lean the change removes more than it adds (46 lines added, 77 removed).
  Deleted: `displayResults.restoreSign`, `displayResults.valueOf`,
  `feasibleNonneg_of_nonneg_of_ne`, the proof in `Proofs/Sound.lean` that the
  problem does not mention the objective variable, and two passages of module
  documentation that explained why the reported point need not be
  non-negative. `optimizeFeasibleSystem_optimal` now concludes that the
  reported point is a `NonnegSolution`, which is stronger and is the notion
  its competitors are stated with.

### Change 3

The proposal is kept. Trying it settled three details and gave one result the
brief did not ask for.

1. **The check has to be the result, not a step.** Written as `unless … $
   error …` followed by the rest of the `do` block, the error is skipped in
   `NoLoggingT Identity`, which the suite runs the solver in: I evaluated it
   (`lazy-monad.out` in the Haskell scratch prints `1`). The plan writes the
   check as a guard whose branch ends in `error`, and a test demands the
   outcome in a pure monad.
2. **Keys, coefficient 0 included.** This is what the Lean proofs need and
   what "mentions" means in the specification. Its cost is in point 5 below.
3. **A static exception text.** See the first decision for the owner.
4. **The free column is right, and now proved.** A variable of the objective
   that is in no constraint and is none of the allocated ids is handled
   correctly: by evaluation (`Max x7` over `x1 <= 5` is unbounded, `Min x7` is
   optimal at 0, `Max x1 - x7` is optimal at `x1 = 5`), by enumeration (the
   pairing agrees with `twoPhaseSimplex` on all 11,990 feasible cases of
   51,750 where the check passes), and by proof. The proof is the result I did
   not expect: the phase-two proofs used the hypothesis on the objective's
   keys, `hkeys`, only to get "no key of the objective is a slack, artificial
   or objective variable id", and that is exactly what the new check decides.
   So `optimizeFeasibleSystem_optimal` and `optimizeFeasibleSystem_unbounded`
   lose `hkeys` and hold for every objective. `optimizeFeasibleSystem_error`
   and `exists_dict_optimizeFeasibleSystem_ok` keep `hkeys` and their
   statements, as the brief requires, and `Proofs/Termination.lean` is not
   edited.
5. **What else now throws.** Before the change, 16,480 of the enumerated cases
   had a clashing id; 2,319 were answered wrongly and 14,161 happened to be
   answered correctly. All 16,480 now throw. The second group includes an
   objective with coefficient 0 on such an id, and it would include a caller
   who deliberately optimises over a slack variable of the feasible system.
   Neither is distinguishable from the bug.

`twoPhaseSimplex` cannot reach the new error: `twoPhaseSimplex_error` still
holds with its statement unchanged.

### The recording scripts and `Var = Natural`

The five `.ghci` scripts behind `Test/TwoPhase.lean` had only been run on the
ported commit, where `Var` was `Int`. They run unchanged on the head of
`refactor/var-natural` and print exactly the recorded output. So the first
Lean branch can cite a Haskell commit after the `Natural` change with no test
moving.

### Three things I noticed and did not plan

- **The neighbouring impossible branch has the lazy-monad shape.** In
  `runPhaseOne`, "Objective RHS is positive after pivoting" is `unless
  (row.constant < 0) $ do … error errMsg` followed by more statements. By
  finding 1 of change 3, a run in `NoLoggingT Identity` would skip that error
  and answer "infeasible". The branch is unreachable, and the Lean proves it,
  so no answer is wrong. I did not evaluate that site itself (it cannot be
  reached); the inference is from the same shape.
- **The Haskell README still shows `MonadIO`** on its three signatures, which
  #31 removed. The plan's rewrite of "Phase One And Phase Two" corrects the two
  signatures in that section. The signature of `twoPhaseSimplex` under
  "Solving" is outside it and is left.
- **`SolverError.impossible` is now also the error a direct caller can reach**
  with a clashing objective. The name is in `Types.lean`, which is not to be
  edited, and its doc comment ("replaces a call to `error`") stays accurate.

## Decisions, and why

- **Branch names** for changes 2 and 3: `fix/optimal-map-without-objective-row`
  and `fix/reject-clashing-objective`, with `mirror/…` of the same name in
  Lean, following the two branches that exist for change 1.
- **Change 3, alternatives to the `error`.**
  - A checked result (`Either` or `Maybe`) changes the type of
    `optimizeFeasibleSystem`, and `twoPhaseSimplex` would have to handle a case
    that it never produces. Rejected for the reason the brief gives.
  - Removing `findFeasibleSolution` breaks callers who only want feasibility,
    and does not fix the fault: `findFeasibleSolutionReserving` with too small
    a set, or a hand-built `FeasibleSystem`, has the same problem. The check
    covers all three.
  - Repairing instead of rejecting (renumber the allocated ids above the
    objective's) would make the pairing work, but it changes which variable
    Bland's rule picks, and the Lean would need a proof that renaming keeps
    the solutions. Too much for what it buys.
  - Recording the reserved ids in `FeasibleSystem` changes a public type and
    checks a stronger condition than the proofs need.
- **No hoisting of the excluded set.** After changes 2 and 3 the set "objective
  variable, slack variables, artificial variables" is built in two places,
  `displayResults` and `clashingTerms`. Sharing it would change what
  `displayResults` captures, and so its Lean signature, a second time. I left
  the one-line duplication.
- **`hkeys` stays on the error and termination theorems**, so their statements
  and `Proofs/Termination.lean` do not move. The weaker hypothesis would do
  there too.
- **One Lean commit for change 3**, the scratch state. A split into "mirror"
  and "stronger theorems" would read well, but I did not build the
  intermediate state, so I do not plan it.
- **The long proof diffs are files, not plan text.** The plan shows every
  changed statement and every solver edit; the proofs are `scratch/c2.diff`
  and `scratch/c3.diff`, and `scratch/lean_cN.py` applies them.

## For the owner to decide

1. **Should the exception of change 3 name the clashing ids?** The plan keeps
   the text static and puts the ids in the `LevelError` log line. A static
   text is mirrored word for word in Lean and compared word for word by the
   test generator, with no new rule. The catch is that a caller without a
   logger sees no ids. Putting them in the exception needs a rule in
   `gen_tests.py` for the first Haskell message that is both reachable and not
   static.
2. **Is rejecting a key with coefficient 0 acceptable?** It is the simple
   rule and the one the proofs use. The alternative, ignoring zero terms,
   accepts a few more objectives and needs `M.filter (/= 0)` in the check and
   a matching change to the Lean lemma.
3. **Do you want the stronger phase-two theorems in the mirror branch?** I
   recommend yes: without them the Lean cannot tell the new code from the old,
   and with them it says what the change is for. The catch is a larger diff in
   `Proofs/PhaseTwo.lean` (most of 181 added and 79 removed lines). The minimal
   mirror keeps `hkeys` everywhere and only shows the new branch is not
   reached; it follows from the scratch proofs.
4. **Commit type and versioning.** The plan marks changes 2 and 3 as breaking
   (`fix(simplex)!:` with a `BREAKING CHANGE` footer), since direct callers of
   `optimizeFeasibleSystem` can see both. The package version is unchanged, as
   in the other unreleased breaking changes.
5. **The Lean README's reference to the mirrored commit.** It will name a
   commit of an unmerged branch with no pull request number yet, as it did for
   #46. The plan gives the wording with `<H1>`, `<H2>`, `<H3>` to fill in.
6. **The two side notes above**: whether to make the "RHS is positive" branch
   end in its `error` the same way, and whether to fix the `MonadIO` in the
   `twoPhaseSimplex` signature of the Haskell README. Neither is in the plan.

## Size estimates

Lines added and removed, from the scratch diffs. Lean figures are code,
statements, proofs and doc comments of changed declarations; module-doc prose
and README edits come on top.

| Branch | Files | Lines | Other |
|---|---|---|---|
| Haskell 1 | `TwoPhase.hs` | +7 −7 | changelog bullet |
| Lean 1 | `Solver/TwoPhase.lean`, `Proofs/PhaseOneDefs.lean`, `Proofs/PhaseOneFinish.lean` | +19 −6 | 2 doc passages; README; no test changes |
| Haskell 2 | `TwoPhase.hs`, `TwoPhaseSpec.hs` | +6 −9 source, +36 tests | README paragraph, changelog bullet |
| Lean 2 | `Solver/TwoPhase.lean`, `Proofs/PhaseTwo.lean`, `Proofs/Sound.lean`, `Proofs/Nonneg.lean` | +46 −77 | 4 doc passages, 2 comments in `Proofs/Preprocess.lean`; 3 `.out` files and 11 guards regenerated |
| Haskell 3 | `TwoPhase.hs`, `TwoPhaseSpec.hs` | +33 −14 source, +43 −1 tests | README section rewritten, changelog bullet |
| Lean 3 | `Solver/TwoPhase.lean`, `Proofs/Fuel.lean`, `Proofs/PhaseTwo.lean`, `Proofs/Sound.lean` | +181 −79 | `Proofs/PhaseTwo.lean` module doc largely rewritten; 2 `.ghci` scripts edited, 2 `.out` files and 10 more guards; README counts |

Lean 1 is small; most of its text is the README. Lean 2 is small and mostly
deletion. Lean 3 is the one that needs a careful implementor and reviewer:
the code is in scratch and builds, but the module doc of `Proofs/PhaseTwo.lean`
has to be rewritten around the new hypothesis.

## Where things are

- `docs/process/followups/plan.md`: the plan. Generated by
  `scratch/make_plan.py` from `scratch/plan.template.md`; edit the template,
  not the plan.
- `docs/process/followups/scratch/`: `rebuild.sh` rebuilds the three Lean
  stages from the worktree in about a minute and rewrites the diffs, build
  logs, inventories and `axioms-c3.out` that are kept there. `lean_c1.py`,
  `lean_c2.py`, `lean_c3.py` are the Lean edits; `scripts_c3.py` is the edit to
  the recording scripts; `haskell-out/` is what the recording scripts print on
  the changed Haskell. The `build/` directory it makes (80 MB, with `.lake`)
  was deleted and is not ignored by `.gitignore`: delete it again after a run.
- `/Users/junaid/Documents/personal/git/simplex-method/.local-reviews/followups/`:
  `notes.md` and the Haskell scratch (edits as scripts, copies, suite logs,
  the evaluation and enumeration for change 3).

No tracked file was edited and no git write was made in either repository.
