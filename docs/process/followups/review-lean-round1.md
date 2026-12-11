Reviewed commits: 4caa73c 6d0c04a dae37f9

# Implementation review, round 1: the three Lean mirror branches

For `review-brief-lean.md`. Each commit, and the base `b487869`, was exported
with `git archive` and built in its own directory; the three Haskell commits
were exported the same way. Nothing was built or edited in a worktree, and no
git write was made.

## Verdict

| Commit | Branch | Mirrors | Verdict |
|---|---|---|---|
| `4caa73c` | `mirror/phase-one-unbounded-is-impossible` | `67ac229` | **approve** |
| `6d0c04a` | `mirror/optimal-map-without-objective-row` | `e335e38` | **approve** |
| `dae37f9` | `mirror/reject-clashing-objective` | `dc67b06` | **approve** |
| | overall | | **approve** |

Each commit is a faithful mirror, builds clean from an export, keeps the six
main theorems and the protected files, and has expected values that are
exactly what the recording scripts print on its Haskell commit. Every
statement that changed was announced by the plan or the amendment. There are
three findings: two of low severity, about the order of pushing and about the
commit messages, and one nit. None asks for a change to the Lean code.

## What was checked

### 1. Faithful mirror

The code, statements, proofs and the doc comments of declarations in each
commit are exactly the planned scripts applied to the parent
(`lean_c1.py`; `lean_c2.py`; `lean_c3.py` then `lean_amend.py`). What is left
after applying them is hand-written prose only: 7, 16 and 58 added lines
(`impl-review-lean/prose-*.diff`), read in point 5.

| Commit | Haskell edit | Lean edit |
|---|---|---|
| `4caa73c` | `runPhaseOne`: the `Nothing` branch ends in `error` with the "unbounded in phase one" text; the "RHS is positive" branch is `if row.constant < 0 then … else error` | the `none` branch throws `.impossible` with that text, in `runPhaseOne` and in its copy `phaseOneFinish`; the other branch already was `else if row.constant < 0 then pure none else throw` and is untouched |
| `6d0c04a` | `displayResults` excludes `objectiveVar : slackVars ++ artificialVars` and maps each row to `.constant`; `restoreSign` and `valueOf` go | the same set in the same order, `fun _ row => row.constant`; the two definitions go |
| `dae37f9` | `clashingTerms = M.filter (/= 0) $ M.restrictKeys objective (Set.fromList (objectiveVar : slackVars ++ artificialVars))`; first guard `not (M.null clashingTerms)` ends in `error`, second guard is the old body | `clashingTerms` is `(restrictKeys … (ofList (objectiveVar :: slackVars ++ artificialVars))).filter (fun _ coeff => coeff != 0)`; `if !(…).isEmpty then throw … else` the old body |

Same check, same order, and the objective handed on is unchanged in both.

Message texts, compared by script on the exports: at each pair of commits the
Haskell has as many `error` texts as the Lean solver has `.impossible` texts
(9, 9 and 10), and every static Haskell text is a Lean literal character for
character. The one text that is not static in the Haskell
("basic variable … does not appear in its own row") is as it was at the port.
The guards `error-optimize-1` to `-4` compare the new text with the Haskell's
in the build.

### 2. Nothing weakened

Kernel-level inventory of every tree (`Inventory.lean`), each commit against
its parent (`impl-review-lean/invdiff-*.out`).

- **The six main theorems** (`solve_sound`, `solve_correct`,
  `twoPhaseSimplexTotal_sound`, `twoPhaseSimplexTotal_agrees`,
  `exists_fuel_twoPhaseSimplex_eq_ok`, `twoPhaseSimplex_error`) have the same
  statement hash in all four trees. So do `solve_terminates`,
  `optimizeFeasibleSystem_error` and `exists_dict_optimizeFeasibleSystem_ok`.
- **Axioms.** `#print axioms` of those six, of `solve_terminates` and of the
  four phase-two theorems gives `[propext, Classical.choice, Quot.sound]` at
  each commit. `docs/process/proof-total/Axioms.lean` prints exactly the
  recorded `axioms.out` at each commit.
- **Banned words.** No `sorry`, `axiom`, `native_decide`, `unsafe`, `partial`
  or `opaque` in `Linear/`, `Linear.lean`, `Test/`, `Test.lean` at any of the
  three.
- The inventories are byte for byte the planner's for the base, `4caa73c` and
  `6d0c04a`, and the amendment's for `dae37f9`.

**Every statement that changed.**

`4caa73c` (0 removed, 0 added):

| Statement | Change | Announced |
|---|---|---|
| `phaseOneFinish_of_none` | different: concludes the `.impossible` error where it concluded `.ok none`; a helper nothing uses | plan |
| `runPhaseOne`, `phaseOneFinish` | definitions, value only | plan |

`6d0c04a` (3 removed: `feasibleNonneg_of_nonneg_of_ne`,
`displayResults.restoreSign`, `displayResults.valueOf`; 0 added):

| Statement | Change | Announced |
|---|---|---|
| `optimizeFeasibleSystem_optimal` | stronger: concludes `NonnegSolution cs (assignmentOf m)`, with no exception at the objective variable | plan |
| `isOptimalNonneg_of_optimizeFeasibleSystem_eq_ok` | stronger: asks for the keys of its own objective, not of every objective of the list | plan |
| `exists_displayResults_eq_optimal` | stronger: speaks of every variable, the objective variable included; loses the objective as an argument | plan |
| `optimizeFeasibleSystem_eq_ok_optimal` | different: only the arguments of `displayResults` | plan |
| `displayResults` (type), `optimizeFeasibleSystem` (value) | definitions | plan |
| the three removed | nothing uses them | plan |

`dae37f9` (2 removed, 7 added):

| Statement | Change | Announced |
|---|---|---|
| `optimizeFeasibleSystem_optimal`, `optimizeFeasibleSystem_unbounded` | stronger: no hypothesis on the objective | plan; amendment confirms it for the amended rule |
| `isOptimalNonneg_of_optimizeFeasibleSystem_eq_ok`, `isUnboundedNonneg_of_optimizeFeasibleSystem_eq_ok` | stronger: lose `hkeys` | plan |
| `Represents.feasible_insert_phase2ObjectiveRow`, `.holds_of_feasiblePoint_phase2`, `.exists_feasiblePoint_phase2` | stronger: take "no nonzero coefficient on an allocated id" where they took `hkeys`, and `hkeys` gives it (`fresh_of_keys`) | plan (on keys), amendment (on coefficients) |
| `coeff_phase2ObjectiveRow_eq_zero`, `value_phase2ObjectiveRow_of_sat` | stronger: "coefficient 0" where they asked "not a key" | amendment |
| `optimizeFeasibleSystem_eq_ok_optimal`, `optimizeFeasibleSystem_eq_ok_unbounded` | different: gain the conjunct that the check passed | plan, amendment |
| `optimizeFeasibleSystem_eq_error`, `optimizeFeasibleSystem_eq_ok_of_simplexPivot_eq_ok` | weaker, and necessarily: gain the hypothesis that the check passes; without it both are false for the new code (`optimizeFeasibleSystem_of_not_fresh`) | plan, amendment |
| `optimizeFeasibleSystem` | definition, value | plan |
| removed `Represents.objectiveVar_not_mem`, `mem_signedObjective` | nothing uses them | plan; amendment |
| added `clashingTerms`, `Represents.fresh_of_keys`, `coeff_signedObjective_eq_zero`, `isEmpty_clashingTerms_iff`, `optimizeFeasibleSystem_of_not_fresh`, `optimizeFeasibleSystem_of_fresh`, `fresh_of_optimizeFeasibleSystem_eq_ok` | new, with the amended statements | plan, amendment |

Nothing changed that was not announced. The only two weaker statements are
internal lemmas that could not keep their old form, and the theorems built on
them, `optimizeFeasibleSystem_error` and
`exists_dict_optimizeFeasibleSystem_ok`, keep their statements.

### 3. Protected files

`Spec.lean`, `SpecSanity.lean`, `SpecTermination.lean`,
`SpecTerminationSanity.lean` and `Types.lean` have the same blob at
`b487869`, `4caa73c`, `6d0c04a` and `dae37f9`. So do `Util.lean`,
`Proofs/Termination.lean`, `Solver/Total.lean`, `Test/Total.lean`,
`Test/Util.lean`, `Test/Support.lean`, `Test/Readme.lean`, `Linear.lean`,
`Test.lean`, the build configuration and `gen_tests.py`.

### 4. Tests

**Expected values.** I ran each Lean commit's own recording scripts on an
export of its Haskell commit (`impl-review-lean/record.log`):

| Lean commit | Haskell commit | `solver`, `functions`, `fuel`, `gaps`, `errors` | `util`, `step0` of `port-algorithm` |
|---|---|---|---|
| `4caa73c` | `67ac229` | all five as committed | both as committed |
| `6d0c04a` | `e335e38` | all five as committed | both as committed |
| `dae37f9` | `dc67b06` | all five as committed | both as committed |

"As committed" is byte for byte. `gen_tests.py --check` then confirms that
`Test/TwoPhase.lean` is exactly what the unchanged generator writes from
those files, and `gen_total_tests.py --check` the same for `Test/Total.lean`:

| Commit | Blocks | Guards in `Test/TwoPhase.lean` | `Test/Util.lean` | `Test/Total.lean` |
|---|---|---|---|---|
| `4caa73c` | 301 | 327 | 77 | 20 |
| `6d0c04a` | 301 | 327 | 77 | 20 |
| `dae37f9` | 317 | 343 | 77 | 20 |

So no expected value was edited by hand: every one is the generator's
rendering of what the Haskell prints at the mirrored commit.

**The generator's mutation check** (`--mutate`, then `lake env lean`):

| Commit | Guards mutated | Errors, one per guard | Blocks with no number to change |
|---|---|---|---|
| `4caa73c` | 274 | 274 | 27 |
| `6d0c04a` | 273 | 273 | 28 |
| `dae37f9` | 288 | 288 | 29 |

At `dae37f9`, 15 of the 17 blocks the commit adds have a mutant and each
fails; `reserved-7b` (`.unbounded`) and `reserved-7c` (an empty map) have no
number to change.

**The amended rule is pinned in the Lean too.** The stage report left this
open. I built `dae37f9` with the filter on nonzero coefficients removed from
`clashingTerms`, which is the rule on keys: `Test/TwoPhase.lean` fails at
exactly four guards, `reserved-9b`, `reserved-9c`, `reserved-10b` and
`reserved-10c` (`impl-review-lean/mutant-keys-build.log`).

**The 600 random systems.** At each of the three pairs of commits the Haskell
prints 600 blocks and the Lean check on the 600 guards made from them prints
nothing.

### 5. Docs

**Module docs.** Every passage the plan and the amendment list is rewritten,
and I found none that is false at its commit.

- `4caa73c`: `Proofs/PhaseOne.lean`, "The errors", names the new error; the
  doc comment of `phaseOneFinish_cases` gains "and the run is not unbounded".
- `6d0c04a`: `Proofs/PhaseTwo.lean` (the quoted statement, the section now
  headed "What "optimal" says", item 4), `Proofs/Nonneg.lean` (the removed
  reason, "Contents", the bridge section), the two comments of
  `Proofs/Preprocess.lean`. The sentence that phase two "would also run on an
  objective that mentions the objective variable" is still there and is still
  true at this commit.
- `dae37f9`: `Proofs/PhaseTwo.lean` (opening paragraph, the code block, "The
  two hypotheses", "The errors", the eight items of "How the proofs are
  organised") and one paragraph of `Proofs/Sound.lean`.

Checked by machine: at `6d0c04a` and `dae37f9` the four statements quoted in
the module doc of `Proofs/PhaseTwo.lean` are the statements of the file. The
two sentences of that doc that say more than a theorem of the file states are
proved in `lean-stage3/DocClaims.lean`, which compiles with no output against
my build of `dae37f9`. The count "seven statements" of the section taken
apart is right.

The implementor's two departures in wording are both corrections and I agree
with them: the heading in `errors.ghci` says "with a nonzero coefficient on",
and the section comment counts seven statements where `lean_c3.py` had six.

**README at each commit.**

| Claim | `4caa73c` | `6d0c04a` | `dae37f9` |
|---|---|---|---|
| mirrored commit and branch | `67ac229`, head of `fix/phase-one-unbounded-is-impossible` | `e335e38`, head of `fix/optimal-map-without-objective-row` | `dc67b06`, on `fix/reject-clashing-objective` |
| guards | 404 = 327 + 77 | 404 = 327 + 77 | 420 = 343 + 77 |
| recorded runs | 378 = 301 + 77 | 378 = 301 + 77 | 394 = 317 + 77 |
| "8 runs" with logged fuel | 8 blocks in `fuel.out` | 8 | 8 |
| "26 further guards" | 327 − 301 | 327 − 301 | 343 − 317 |
| "recorded again at the mirrored commit" | true, all seven scripts | true | true |

- The head of `fix/reject-clashing-objective` is now `bb587b1`, one commit
  after `dc67b06`. It changes `ChangeLog.md` and `README.md` only, so the
  three ported modules there are those of `dc67b06` and the README's sentence
  stays true. See finding 1 for the remote.
- At `dae37f9` the sentence on a direct call of `optimizeFeasibleSystem` has
  the amended wording, and `haskell-expected/README.md` counts eight blocks in
  `errors.ghci`, which is what the file has.

One remark, not a finding: at `4caa73c` the headers of the six `.ghci`
scripts still say "Run from the Haskell checkout (hs-fix)", a name the
`haskell-expected` README stops defining in that commit. The line is older
than this series and `6d0c04a` corrects it.

### 6. Clean build

Each of `b487869`, `4caa73c`, `6d0c04a` and `dae37f9`, from an export with no
`.lake`: `lake build` (64 jobs) and `lake build Test` (76 jobs) succeed, with
no Lean warning and no Lean error (`impl-review-lean/*-build.log`). The only
lines with "warning" or "error" in the logs are nix's own: the note that the
worktree is dirty, and "SQLite database … is busy" from running four nix
processes at once.

## Findings

### 1. The README names Haskell commits that are on no remote (low)

`git branch -r --contains` prints nothing for `67ac229`, `e335e38` and
`dc67b06` in the Haskell repository. The README of each Lean commit says the
solver mirrors "commit `…` of https://github.com/rasheedja/simplex-method
(branch `…`, not yet merged when this was written)". The sentence is true of
the local repository and can be followed by a reader only once the branches
are pushed. The three stage reports say the same.

Proposed change: none to the text. Push the three Haskell branches before, or
together with, the Lean branches. If a Haskell commit is ever reworded before
that, its hash changes and the README of the Lean commit that names it has to
follow; `dc67b06` was not reworded (the changelog fix went into `bb587b1`),
so today all three hashes are right.

### 2. The commit messages do not mention the process records they carry (low)

Besides the code, tests and READMEs their messages describe, the commits add
or change files under `docs/process/followups/`: 112 in `4caa73c`, 6 in
`6d0c04a`, 38 in `dae37f9` (plans, reviews, stage reports, scratch scripts and
their outputs; no build output). No message mentions them. In the history
below `b487869`, process records came in commits of their own
(`docs(process): record the termination branch plan and reviews`, `docs: add
the README and the final branch's process record`), and a `feat` commit held
no file under `docs/process` (`18de107`).

This is outside the six items of the brief and does not affect the library.
The records do belong at `4caa73c` or before, because its README points at
`docs/process/followups/`.

Proposed change, the owner's call since it rewrites the three commits: either
add one bullet to each message,

```
- Add the process records of this follow-up (docs/process/followups/)
```

or move the records into a `docs(process):` commit before each `feat` commit.

### 3. Two statements of `Proofs/Sound.lean` carry a fact that nothing uses any more (nit)

`twoPhaseSimplex_eq_ok_cases` and `exists_of_mem_objectiveResults` still
conclude `∀ o ∈ tObjs, ∀ v, v ∈ o.objective → v ∈ reserved`. After `dae37f9`
every consumer in the file discards it (`-` at lines 294, 304, 315, and in
the two field proofs), as the plan said the call sites would. The module doc
says so honestly ("The proofs of this file do not use that").
`Proofs/Termination.lean` gets the fact from
`exists_reserved_twoPhaseSimplex_iff` directly, not from these two.

Proposed change: none now. Dropping the conjunct from the two statements
would be a tidy follow-up, but it changes two more statements than the plan
and the amendment announced, so it should not be slipped into this branch.

## Scratch

`docs/process/followups/impl-review-lean/`: the scripts (`build-one.sh`,
`expect.sh`, `record.sh`, `post.sh`, `SixAxioms.lean`), the build logs, the
inventory differences, the axiom outputs, the recorded Haskell outputs
without the random systems, the mutation logs and the prose diffs. The
`build` directory, the inventories (equal to the planner's and the
amendment's) and the generated mutated and random test files were deleted.
