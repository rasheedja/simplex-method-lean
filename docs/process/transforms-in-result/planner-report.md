# Planner report: change 4, the transforms in `SimplexResult`

For `planner-brief.md`. The plan is `plan.md`.

This report is as written before plan review round 1, except for the section
"After plan review round 1" at the end, which says where the plan now differs
from it. Where the two disagree, that section and `plan.md` are right.

## Outcome

The change works in both code bases, and no statement of a main theorem has to
change. It was made in scratch copies, built, and tested, with every recorded
Lean expectation regenerated from the changed Haskell. Nothing is blocked, but
one thing needs the owner's approval (the first point under "For the owner").

The base is the landed change 3, not the commits the brief names: Haskell
`bb587b1` (`dc67b06` plus the docs commit) and Lean `dae37f9`. The Lean branch
has since gained `24cdc5d`, which only adds process records under
`docs/process/followups/`; the code is unchanged, so the plan stacks on it. The work began
on a reconstruction of change 3 and was redone from those two commits; the
reconstruction's source turned out to be identical to them.

| | Before (`bb587b1`, `dae37f9`) | With change 4 |
|---|---|---|
| Haskell suite | 358 examples, 0 failures | 377 examples, 0 failures; no warning; formatter, haddock and `cabal check` clean |
| Lean build | clean | clean: 66 jobs, and 78 with the tests; no warning |
| Lean guards | 343 + 77 + 20 | the same counts; 137 + 20 have a regenerated expected value |
| Main theorems | | six statements unchanged; `Axioms.lean` prints the recorded `axioms.out` |
| 600 random systems | | the Lean returns the Haskell's whole result on all 600, the two new fields included |

## Findings

### 1. The recipe is exact for an objective over the problem's own variables

For a further objective whose variables are all in `originalVars`, the recipe
(transform with the stored list, `optimizeFeasibleSystem`, `postprocess` with
the two stored values) gives exactly the outcome that `twoPhaseSimplex` gives
for that objective in a call with both. In 658,944 enumerated cases over every
pair of kinds of domain: 255,200 infeasible on both sides, 403,744 feasible
and identical, none different, and `optimizeFeasibleSystem` never called
`error`. The two calls of `twoPhaseSimplex` returned the same feasible system
every time.

The brief's worry about reserved ids does not arise for such an objective.
The later objective's transformed keys were not reserved, but each is the
transformed key of an original variable, so it was either reserved through a
given objective or is a key of a transformed constraint, and phase one takes
its ids above both. So the check of change 3 has nothing to reject, with the
amended rule or the original one.

### 2. An objective with a variable the problem never had can be answered wrongly

This is the case the owner's fourth caveat describes as "treated as a
non-negative variable". That holds only when the variable's id is used for
nothing else. Measured against `twoPhaseSimplex` with both objectives and the
new variable declared non-negative (2,193,408 cases):

- the id is the fresh variable of a shifted or split variable, with a nonzero
  coefficient: 217,792 feasible cases, of which **35,342 get another answer**
  and 1,260 the right value at another point. Nothing reports it. Example:
  `x1 >= 2`, `x1 <= 5`, further objective `Max x1 + x2` comes back optimal at
  `x1 = 5`; with a non-negative `x2` it is unbounded;
- the id is a slack, artificial or objective variable's, with a nonzero
  coefficient: rejected by change 3. Of 1,017,984 feasible cases where the new
  id is no transform id, **356,024 are rejected** and the rest are exactly
  right;
- coefficient 0 on any of these ids: always right (108,896 of 108,896).

A clash is likely in ordinary use, because the solver numbers its own
variables from just above the problem's largest id, which is where a caller's
next variable goes. The domain map's entry for the new variable is ignored in
every case.

What the plan does about it: the README states the condition (only variables
of `originalVars`), gives the one-line check, and describes the three
outcomes with the example. What it does not do is in point 3 for the owner.

### 3. The order of the transforms does not matter, for a list `preprocess` built

Every permutation of the stored list gives the same transformed objective
(2,846,742 permuted lists tried) and the same mapped-back outcome (1,795,716).
The Lean library proves the list's own order and has no theorem about another
order; `Block.decode_of_ne` is the fact that explains it. For an arbitrary
list of transforms the order matters. The README says "in the order of the
list", as the owner asked, and claims nothing about other orders.

### 4. Lean: the mirror is small, but two sanity files must change

- `Spec.lean` and `SpecTermination.lean` need no edit and are byte for byte
  unchanged.
- `SpecSanity.lean` and `SpecTerminationSanity.lean` build `SimplexResult`
  values with `⟨…, …⟩` in 12 places, and Lean rejects each once the type has
  four fields. Each gains `[]` and `∅`. Default values on the new fields do
  not avoid this (tried), so there is no way to mirror the type without these
  edits.
- Two lemmas of `Proofs/Sound.lean` change their statements because they spell
  out the result of a run; their proofs do not change. Nothing else in
  `Proofs/` or `Solver/Total.lean` is edited.
- `Test/Support.lean` needs one reordering, `gen_tests.py` two lines. The
  `.ghci` scripts are not edited.

### 5. A theorem about the recipe was cheap, so it is planned

A new file, `Proofs/FurtherObjective.lean` (285 lines, 67 of them module doc),
proves that for a result of `twoPhaseSimplex` and an objective over
`result.originalVars`, an answer of the recipe is true of the problem that was
solved: `IsOptimal` for an optimal outcome, with its keys among the mentioned
variables, and `IsUnbounded` for an unbounded one. It also states what the two
stored values are. It changes no existing statement and adds no definition.

It was cheap for two reasons. Since change 3 the phase-two theorems hold for
every objective. And an objective that mentions no new variable can be
appended to the list of objectives: `Std` proves that two sets with the same
members have the same `toList` and `max?`, which is all `preprocess` reads, so
every existing theorem applies to the longer list unchanged.

Not proved: that the recipe answers rather than returning an error, and that
its outcome is the same map a call with both objectives reports. Both are
tested in Haskell. The first needs one lemma about the keys of a transformed
objective that does not exist yet; the second needs `runPhaseOne` unfolded.

### 6. Smaller things

- The fault the change is for was measured again on the source of `bb587b1`:
  for a free `x1` and `x1 <= 5`, `optimizeFeasibleSystem (Max x1)` over the
  returned feasible system says unbounded where the answer is 5.
- The five recording scripts, run on `bb587b1`, print exactly the `.out` files
  committed in `dae37f9`.
- The generator's mutation check on the regenerated guards: 302 guards that
  must fail, 302 errors.

## Decisions, and why

- **Field names `transforms` and `originalVars`, in that order.** They are the
  names `twoPhaseSimplex`, `postprocess` and `optimizeAllObjectives` already
  use for the two values, and `originalVars` follows `slackVars` and
  `artificialVars`. The local bindings now shadow the selectors; GHC does not
  warn, because the package enables `NamedFieldPuns` and `RecordWildCards`
  (built with `-Wall` to confirm).
- **Positional construction kept in `twoPhaseSimplex`**, as the code has it.
- **The four tests that compared with `SimplexResult Nothing []` now compare
  the two fields they were about.** The whole result differs from problem to
  problem now, and one of the four runs over a list of constraints. New tests
  pin the whole result for two infeasible problems.
- **The README shows the recipe as a function with a positional pattern**, so
  it needs no language extension, like the existing example. The README uses
  the spelling "optimize", as the landed README does; source comments keep
  "optimise".
- **In Lean, `SimplexResult` moves below `VarTransform`**, which it mentions.
  No default values on the new fields: the Haskell has none.
- **The theorems are in a new file** and existing statements are left alone.
  The alternative, generalising a dozen lemmas from "the objective is in the
  list" to "its variables are mentioned", touches four proof files for the
  same result.
- **The theorems' hypothesis is `var ∈ result.originalVars`**, the check the
  README gives, not `Mentions`.
- **One commit per branch.** The Lean script has the stages `core` and
  `recipe`, so the mirror and the theorems can be two commits if wanted. The
  state with `core` alone was built clean only on the reconstructed base, not
  on `dae37f9`.
- **Commit type `feat(simplex)!`** with a `BREAKING CHANGE` footer: it adds a
  capability and breaks positional uses of a public type.

## For the owner to decide

1. **Approve the edits to `SpecSanity.lean` and `SpecTerminationSanity.lean`.**
   Twelve constructions gain `, [], ∅`; six lines are re-broken for length; no
   proof and no meaning changes. The plan lists the lines and shows the diff.
   Without them the Lean type cannot gain the fields.
2. **`Spec.lean`'s doc comment.** `Sound` says nothing about the two new
   fields, as it says nothing about the contents of `feasibleSystem`, and its
   "Not claimed" sentence names `feasibleSystem` only. I left `Spec.lean`
   alone. A sentence there would be accurate; say if you want it.
3. **Should the library guard the recipe, not only the README?** I recommend
   keeping the plan as it is for this branch (README with the check), since
   that is what you decided. The catch is that a caller who skips the check
   and adds a new variable can get a wrong answer with no error (finding 2).
   The alternative is a library function that does the three steps and calls
   `error` when the objective has a variable outside `originalVars`, in the
   style of change 3: about 15 lines of Haskell, a Lean mirror, and the new
   theorems would then apply to it directly. It is not planned.
4. **A test that pins the wrong answer.** One of the three tests for a
   variable the problem never had asserts the misread result
   (`Max x1 + x2` gives `x1 = 5`), so that the README's warning is checked. If
   you would rather not pin a wrong answer, drop that one test; the count
   becomes 376.
5. **The Lean theorems in the mirror branch.** I recommend yes: they are what
   gives the two fields a proved meaning, and they cost one new file. If you
   want the mirror branch minimal, omit the `recipe` stage and the README
   subsection.

## Sizes

Lines added and removed, from the scratch diffs.

| Branch | Files | Lines |
|---|---|---|
| Haskell source | `Types.hs`, `TwoPhase.hs` | +21 −5 |
| Haskell tests | three test modules | +268 −32: 25 patterns and 4 comparisons refactored, 19 examples added |
| Haskell docs | `README.md`, `ChangeLog.md` | +66 −3 |
| Lean code and proofs | `Types.lean`, `Solver/TwoPhase.lean`, `Proofs/Sound.lean`, the two sanity files, `Linear.lean` | +85 −31 |
| Lean, new | `Proofs/FurtherObjective.lean` | +285 |
| Lean tests | `Test/Support.lean`, `gen_tests.py` by hand; two `.out` files and two test files regenerated | +4 −2 by hand; 127 recorded results, 157 guards |
| Lean docs | `README.md` | +56 −8 |

The Haskell branch is mostly mechanical. The Lean branch is the type, twelve
sanity-file constructions, two statements and a regeneration; the one part
that needs a careful reviewer is the new proofs file, which is in scratch and
builds.

## Not done

- No library function for the recipe (point 3 above).
- No Lean proof that the recipe answers, or that it equals a call with both
  objectives (finding 5).
- `Solver/Total.lean`'s module doc still says only that nothing is claimed
  about the contents of `feasibleSystem`. It stays true and the file is not
  edited.

## Where things are

- `_orchestration/change4/plan.md`: the plan. Written by
  `scratch/make_plan.py` from `scratch/plan.template.md`; edit the template.
- `_orchestration/change4/scratch/`: the Lean scratch. `NOTES.md` lists it;
  `rebuild.sh` rebuilds both stages from `dae37f9` and rewrites every file the
  plan cites; `scripts/lean_c4.py` is the edit; `new/FurtherObjective.lean` is
  the new file.
- `/Users/junaid/Documents/personal/git/simplex-method/.local-reviews/followups/change4/`:
  the Haskell scratch. `notes.md` lists it; `scripts/hs_c4.py` is the edit;
  `scripts/verify.sh` rebuilds and checks; `scripts/Recipe.hs` is the
  enumeration.

No tracked file was edited, no git write was made, and nothing was built
inside `hs-followups` or `lean-followups`.

## After plan review round 1

The review (`plan-review-round1.md`) asked for changes and left the design as
it was; `plan-response-round1.md` answers it point by point. What is different
from the report above:

- **Branches:** `feat/transforms-in-result` and `mirror/transforms-in-result`.
  The Lean branch is on `24cdc5d` and has **two commits**, the mirror and the
  theorems; each was built clean in scratch.
- **The README's function carries the check** and calls `error` for an
  objective with a key outside `originalVars` (the orchestrator's decision on
  the review's point 9). It is still README text, not a library function. So
  point 3 of "For the owner" is half answered: a caller who copies the function
  is safe; one who writes the three steps without the check is not.
- **No test pins a wrong answer.** The third test for a variable the problem
  never had is now a test of the check. The suite is still **377 examples**.
  Point 4 of "For the owner" is settled.
- **One more wrong implementation is caught.** The reviewer found that a
  result whose `originalVars` left out a variable that only an objective
  mentions passed the suite when the problem was infeasible. The first
  infeasible test now has such a variable. All eight of the reviewer's wrong
  implementations fail the suite.
- **Wording.** The README says the answer "can be wrong", not "is wrong". The
  changelog says the old misuse "could be answered wrongly", and lists what
  breaks for a caller: positional uses, record constructions that still compile
  with a warning, and the two new exported names. The doc comment of
  `twoPhaseSimplex` gives the condition with the recipe. The Lean docs say that
  equality with a call with both objectives is not proved.
- **Records.** They are committed under `docs/process/transforms-in-result/`
  in the Lean repository, with `AxiomsFurther.lean` and its output, which the
  README cites.
- **Sizes now:** Haskell source +28 −9, tests +281 −32, docs +71 −3. Lean
  first commit +81 −30 in `Linear/`, README +23 −15; second commit the new
  file (289 lines), +5 −1 elsewhere in `Linear/`, README +44 −2.

- **Added after the response: declaring a variable.** A caller avoids the
  `error` for a variable of a later objective by mentioning it in the first
  call, with coefficient 0 in an objective if nothing else mentions it, and
  giving it its domain there. Checked on 326,656 cases (142,336 feasible, all
  exactly the outcome of a call with both objectives, no `error`). The README
  says so in one paragraph and one test pins it. The suite is now **378
  examples**; Haskell tests +295 −32, docs +81 −3.

One thing for the owner that the review raised and nobody has decided: the
check is on keys, so it also rejects a key with coefficient 0 on a variable
the problem never had. In change 3 the owner preferred that such keys be
accepted. Here they are harmless in every case measured (108,896 of 108,896 in
my enumeration, 34,655 of 34,655 in the reviewer's), so a check on nonzero
coefficients would be safe by the evidence. I kept the check on keys because
it is the hypothesis of the Lean theorems; a coefficient version of those
theorems is not proved.
