# Report (implementor B, branch `port/two-phase`)

`TwoPhase.hs` is ported and the Lean code gives the Haskell's whole result on
every case tried: 285 recorded Haskell runs (311 `#guard`s) and a further 600
random systems. Both builds pass from a clean build directory with no errors
and no warnings. I edited only my two files and added `docs/process/port-two-phase/`.
No git writes, nothing changed in `hs-fix`, no request to A was needed.

| File | State |
|---|---|
| `Linear/Simplex/Solver/TwoPhase.lean` | the port: 58 definitions, ending with `solve` |
| `Test/TwoPhase.lean` | 311 `#guard`s, generated from the Haskell output files |
| `docs/process/port-two-phase/haskell-expected/` | ghci scripts, their raw output, the generator, a README |

Three things you may want to decide, detailed under "Open points": the tests
are a generated file; the eight `error` sites have no committed test, because
the plan forbids inputs on which the Haskell throws; and plain value bindings
in a `where` block are `let`s in the parent, not separate definitions.

Everything before the last section describes the port as first submitted.
"Fix round 1" at the end has what changed after review: 16 more blocks, four
of which pin three of the `error` sites, and one correction to the banned-word
result.

## What was translated

Every function of `TwoPhase.hs`, exported or not, under the plan's rules. The
file is in dependency order, so `pivot` comes first and `twoPhaseSimplex` last,
the reverse of the Haskell. Functions that reach `simplexPivot` take
`fuel : Nat` first and pass it down unchanged. The two signatures the plan
fixes are as given:

```lean
def pivot (leavingVariable enteringVariable : Var) (dict : Dict) : Except SolverError Dict
def twoPhaseSimplex (fuel : Nat) (domainMap : VarDomainMap) (objFunctions : List ObjectiveFunction)
    (constraints : List PolyConstraint) : Except SolverError SimplexResult
```

The shapes the plan fixes are used exactly: `simplexPivot` matches
`| 0, _, _ => throw .outOfFuel | fuel + 1, objectiveVar, dictionary => ...`;
both `M.lookupMin (M.filter p m)` sites are `(m.filter p).minKey?`; `ratioTest`
is a `match` on `minimumBy (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2))`;
`removeArtificialBasics` is bound with `←` inside the `row.constant = 0` branch
only; `solve` is the plan's two lines.

### Haskell to Lean, name by name

A `where` helper `h` of `f` is `f.h`. Its captured variables are leading
parameters in this order: the enclosing function's parameters, then the
enclosing `where` bindings, then pattern-bound variables, each group in the
order the Haskell binds them. That is my reading of "in the order the Haskell
binds them"; the other reading (textual order) would put
`enteringVariableCoeff` before `dictEntertingRow` in `pivot.pivotEnteringRow`.

Lines are those of `TwoPhase.hs`. "let" means a `let` of the same name in the
Lean body of the parent.

| Haskell | Line | Lean |
|---|---|---|
| `findFeasibleSolution` | 88 | `findFeasibleSolution (fuel)`, still point-free |
| `isConstantConstraint` | 95 | `isConstantConstraint` |
| `isContradiction` | 99 | `isContradiction` |
| `contradictingConstantConstraints` | 106 | `contradictingConstantConstraints` |
| `findFeasibleSolutionReserving` | 116 | `findFeasibleSolutionReserving (fuel)` |
| `runPhaseOne` | 129 | `runPhaseOne (fuel)` |
| its `phase1System`, `eliminateArtificialVarsFromPhase1Tableau` | 150, 157 | let |
| its `row` | 168 | bound by the `match` on the lookup that throws |
| `removeArtificialBasics` | 213 | `runPhaseOne.removeArtificialBasics (artificialVars) (artificialVarSet)`, in `Except` |
| `removeBasic` | 218 | `runPhaseOne.removeArtificialBasics.removeBasic (artificialVarSet)`, in `Except` |
| `system`, `variableConstraints`, `maxVar` | 228 to 240 | let |
| `(systemWithSlackVars, slackVars)`, `maxVarWithSlackVars` | 242, 244 | let |
| `(systemWithBasicVars, artificialVars)` | 246 | `let ... ←` |
| `artificialVarSet`, `finalMaxVar`, `systemWithBasicVarsAsDictionary`, `artificialObjectiveRow`, `objectiveVar` | 248 to 256 | let |
| `systemInStandardForm` | 267 | `runPhaseOne.systemInStandardForm` |
| its `equations`, `slackVarsInCreationOrder` | 270, 274 | let |
| `toStandardEquation` | 278 | `runPhaseOne.systemInStandardForm.toStandardEquation` |
| `withSlackVar` | 283 | `runPhaseOne.systemInStandardForm.withSlackVar` |
| `systemWithArtificialVars` | 300 | `runPhaseOne.systemWithArtificialVars`, in `Except` |
| its `builtRows` | 304 | `let ... ←` on `mapAccumLM` |
| `toTableauRow` | 308 | `runPhaseOne.systemWithArtificialVars.toTableauRow`, in `Except` |
| `artificialRow` (with `artificialVar`, `coeff`) | 323 | `runPhaseOne.systemWithArtificialVars.artificialRow` (lets) |
| `createArtificialObjectiveRow` | 340 | `runPhaseOne.createArtificialObjectiveRow` |
| its `artificialVarsToRemoveSet`, `rowsToAdd`, `negatedRowsWithoutArtificialVars` | 348 to 351 | let |
| `optimizeFeasibleSystem` | 365 | `optimizeFeasibleSystem (fuel)` |
| `displayResults` | 383 | `optimizeFeasibleSystem.displayResults (objFunction) (slackVars artificialVars) (objectiveVar)` |
| its `originalRows`, `excludedVars` | 386, 388 | let |
| `restoreSign` | 392 | `optimizeFeasibleSystem.displayResults.restoreSign (objFunction)` |
| `valueOf` | 394 | `optimizeFeasibleSystem.displayResults.valueOf (objFunction) (objectiveVar)` |
| `phase2ObjectiveRow` | 407 | `optimizeFeasibleSystem.phase2ObjectiveRow (objFunction) (phase1Dict)` |
| `signedObjective` | 410 | `optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective (objFunction)` |
| `substitute` | 414 | `optimizeFeasibleSystem.phase2ObjectiveRow.substitute (phase1Dict)` |
| `twoPhaseSimplex` | 433 | `twoPhaseSimplex (fuel)` |
| `optimizeAllObjectives` | 483 | `optimizeAllObjectives (fuel)` |
| `optimizeOne` | 495 | `optimizeAllObjectives.optimizeOne (fuel) (originalVars) (transforms) (feasibleSystem)` |
| `postprocess` | 504 | `postprocess` |
| `computeObjective` | 514 | `computeObjective` |
| `preprocess` | 522 | `preprocess` |
| `collectAllVars` | 542 | `collectAllVars` |
| `generateTransform` | 551 | `generateTransform` |
| `getTransform` | 559 | `getTransform`; its `_ ->` branch is `getTransform.boundTransforms` (new) |
| its `upperTransforms` (a `let`) | 567 | let, inside `getTransform.boundTransforms` |
| `applyTransforms`, `applyTransform` | 584, 592 | same names |
| `applyTransformToObjective`, `applyTransformToConstraints` | 599, 617 | same names |
| `applyShiftToObjective` | 645 | `applyShiftToObjective` |
| `withLhs`, `withRhs` | 651, 658 | same names |
| `applyShiftToConstraint`, `applySplitToObjective`, `applySplitToConstraint`, `applyFixToConstraint` | 669 to 691 | same names |
| `shiftVarInMap`, `splitVarInMap` | 701, 709 | same names |
| `unapplyTransformsToVarMap`, `unapplyTransformToVarMap` | 716, 722 | same names |
| `simplexPivot` | 757 | `simplexPivot`, fuel in place of the log-only `pivotNumber` |
| its `objectiveRow` | 803 | bound by the `match` on the lookup that throws |
| its `objectiveFunc` | 808 | written out as `objectiveRow.varMapSum` |
| its `objectiveConstant` | 810 | dropped, log-only |
| `ratioTest` | 812 | `simplexPivot.ratioTest (objectiveVar)` |
| `ratios` | 819 | `simplexPivot.ratioTest.ratios (objectiveVar)` |
| `pivot` | 834 | `pivot`, in `Except` |
| `pivotEnteringRow` | 841 | `pivot.pivotEnteringRow (leavingVariable enteringVariable) (dictEntertingRow) (enteringVariableCoeff)` |
| `divideByNegatedEnteringVariableCoeff` | 855 | `pivot.pivotEnteringRow.divideByNegatedEnteringVariableCoeff (enteringVariableCoeff)` |
| `substitute` | 859 | `pivot.substitute (enteringVariable) (pivotEnteringRow)` |
| `updatedRows` | 874 | `pivot.updatedRows (leavingVariable enteringVariable) (dict) (pivotEnteringRow)` |
| `dictEntertingRow` | 884 | bound by the `match` on the lookup that throws |
| `filterOutEnteringVarTerm` | 889 | `pivot.filterOutEnteringVarTerm (enteringVariable)` |

### Every `error` site and its `throw`

Eight sites in the Haskell. All become `throw (.impossible "...")`.

| Line | Haskell | Lean function | Message in Lean |
|---|---|---|---|
| 170 | `fromMaybe (error ...)` on the objective row | `runPhaseOne` | `findFeasibleSolution: objective row missing after phase one` |
| 189 to 192 | `unless (row.constant < 0) $ ... error errMsg` | `runPhaseOne`, as `if row.constant < 0 then pure none else throw ...` | `findFeasibleSolution: Objective RHS is positive after pivoting. This should be impossible. System without artificial vars (in Dict form)` |
| 222 | guard `row.constant /= 0` | `runPhaseOne.removeArtificialBasics.removeBasic` | `removeArtificialBasics: artificial basic variable is nonzero` |
| 313 to 316 | basic variable not in its row | `runPhaseOne.systemWithArtificialVars.toTableauRow` | `systemWithArtificialVars: basic variable does not appear in its own row` |
| 321 | second clause of `toTableauRow` | same function, its `.leq` and `.geq` alternatives | `systemWithArtificialVars: expected only equations, got` |
| 805 | `fromMaybe (error ...)` on the objective row | `simplexPivot` | `simplexPivot: objective row missing from the dictionary` |
| 880 | entering variable not in the leaving row | `pivot` | `pivot: non basic variable not found in basic row` |
| 886 | `fromMaybe (error ...)` on the leaving row | `pivot` | `pivot: Basic variable not found in Dict` |

Three messages interpolate a value (189, 313, 321). The value is dropped as the
plan says. Where that left a trailing space or two spaces in a row I removed
the extra space; say so if you want the Haskell literals joined byte for byte.

`pivot` checks the leaving row before the entering coefficient, which is the
order the Haskell forces them in.

## Departures from the Haskell, and why

The plan's three accepted departures apply unchanged (division by zero is
Lean's total `/`; with zero objectives Lean throws up front where the Haskell
leaves a thunk; messages lose their interpolated values). Beyond those, these
are choices of mine. None changes a result.

1. **Value bindings in a `where` block are `let`s.** A `where` binding that is
   a function, or has helpers of its own (`phase2ObjectiveRow`), or that the
   plan names (`pivotEnteringRow`, `updatedRows`), is a top-level definition.
   A binding that only names an intermediate value (`maxVar`, `slackVars`,
   `finalMaxVar`, `objectiveVar` and so on in `runPhaseOne`) is a `let` of the
   same name in the parent, in dependency order. Making each of those a
   definition would mean both a definition and a `let` for every name, or
   recomputing the whole chain in each one.
2. **`isConstantConstraint` reads `constraint.lhs.toList`**, not `values`.
   `Std.TreeMap.values` has two lemmas in 4.36, both congruences; `toList` has
   29. Same spirit as the plan's avoidance of `mergeWith`.
3. **`sum` is `List.sum`**, a right fold, where the Haskell's is a left fold
   (`createArtificialObjectiveRow`, `computeObjective`). Rational addition is
   exact, so the value is the same.
4. **`if` conditions are propositions** (`row.constant = 0`, `l = u`,
   `r ≠ 0 ∧ signum basicVarCoeff ≠ signum r`), so a proof gets the hypothesis
   directly. Predicates passed to `filter` and `all` are `Bool`.
5. **`optimizeFeasibleSystem` takes `feasibleSystem` and uses its projections**
   where the Haskell pattern-matches the record. A structure pattern in a
   definition's head makes the equation apply only to a constructor term.
6. **`toTableauRow` lists `.leq` and `.geq`** where the Haskell has a catch-all
   clause, so the alternatives do not overlap. `getTransform` does keep one
   overlapping alternative, mirroring the Haskell's guard that falls through.
7. **`Just 0 ->` in `getTransform`** is `if l = 0`; Lean has no literal
   patterns on `Rat`.
8. **`M.singleton v 1`** is `(∅ : VarLitMapSum).insert v 1`.
9. **`null artificialVars`** is `artificialVars.isEmpty`.
10. **The file imports `Linear.Simplex.Spec`**, because `solve` has type
    `Solver`. It also sets `autoImplicit false`. I found out why that matters
    the hard way: without the import, `Solver` in `def solve (fuel : Nat) : Solver`
    was silently taken as an implicit type variable and the error appeared
    only in the body.

## Helpers introduced

Two definitions have no Haskell counterpart, apart from `solve`:

- `withObjective (newObjective : VarLitMapSum) : ObjectiveFunction → ObjectiveFunction`.
  The Haskell writes `objFunction {objective = ...}` at lines 614, 647 and 679.
  Lean has no record update on a type with two constructors. It sits next to
  `withLhs` and `withRhs`, which the Haskell has for the same reason.
- `getTransform.boundTransforms (nextFreshVar var : Var) (mLower mUpper : Option SimplexNum)`.
  It is the body of the `_ ->` alternative at line 564. The Haskell reaches it
  two ways (bounds that differ, and the guard `l == u` failing), so Lean needs
  it by name to avoid writing it twice.

## Tests

`Test/TwoPhase.lean` is written by
`docs/process/port-two-phase/haskell-expected/gen_tests.py` from three Haskell
output files. I did this instead of pasting values because a pasted value can
be mistyped, or edited to make a guard pass. Here both the arguments and the
expected result of every guard are printed by one Haskell helper call and
rewritten as Lean syntax by the script; the script computes nothing. The only
things it adds are the fuel argument and `.ok`. `README.md` in that directory
has a worked example and the rerun commands.

| Output file | Blocks | `#guard`s | Contents |
|---|---|---|---|
| `solver.out` | 151 | 151 | whole results of `twoPhaseSimplex` (122), `findFeasibleSolution`, `findFeasibleSolutionReserving`, `optimizeFeasibleSystem`, and of the unexported `simplexPivot`, `runPhaseOne`, `optimizeAllObjectives` |
| `functions.out` | 126 | 126 | every other exported function, and the unexported `applyFixToConstraint`, `isConstantConstraint`, `isContradiction`, `contradictingConstantConstraints` |
| `fuel.out` | 8 | 34 | fuel, below |

Feasible systems are compared whole: dictionary, slack and artificial ids in
order, objective id.

### The plan's coverage list

| Asked for | Labels |
|---|---|
| Bland cycling LP | `bland-1`, `bland-2a`, `bland-2b`; also `bland-3a` (137), `bland-4` (169) |
| The three `removeArtificialBasics` cases | `artificial-1` (186), `artificial-2` (212), `artificial-3a`, `artificial-3b` (238) |
| Each "Made Easy" case | `made-easy-p50-1` to `-4`, `p49-1`, `-2`, `p52-1`, `-2`, `p59a-1` to `-4`, `p59b-1` to `-4`, `p59c-1` to `-4`: all 20 |
| Two-phase cases | `two-phase-1` to `-4` |
| Infeasible systems | `infeasible-1`, `-2`, `-4`, `polypaver-4`, `-7`, `shift-5`, `-13`, `split-7`, `fix-2`, `upper-1`, `objectives-3`, `construction-5a` |
| Unbounded objectives | `made-easy-p50-3`, `two-phase-2`, `empty-5`, `empty-8`, `split-3`, `upper-4`, `objectives-5`, `reserved-1b`, `reserved-3`, `reserved-4` and four more "Made Easy" ones |
| Constant constraints, id-collision regression | `constant-1` (989), `constant-2` (1001), `constant-3a` to `constant-14` |
| Zero objectives | `zero-objective-1`, `-2` (empty objective), `objectives-2`, `empty-7`, `constant-4` to `-6` (empty list) |
| Multiple objectives | `objectives-1` to `-5`, and `bland-1`, `artificial-1`, `-2`, `mixed-5`, `-6` |
| Objective over a variable basic after phase one | `basic-objective-1a`, `-1b`, `-1c`, `basic-objective-2` |
| Each transform, and combinations | `shift-1` to `-13`, `split-1` to `-9`, `fix-1` to `-5`, `upper-1` to `-8`, `mixed-1` to `-6` |
| Empty constraint systems | `empty-1` to `-8` |
| Fractional data | `polypaver-1` to `-9`, `shift-9`, `-10`, `mixed-5` |
| Explicit zero coefficient, in a non-constant constraint and in an objective | `quickcheck-1` (917), `zero-coefficient-1`, `-2`; `pivot-3` and `pivot-4` for zeros inside a pivot |
| One LEQ/GEQ reduction case | `leq-geq-1` (620), `-2`, and `leq-geq-3` for the corner `simplifySystem` leaves |
| `findFeasibleSolutionReserving`, non-empty reserved set | `reserved-1a`, `reserved-5a`, `reserved-6a`, `internal-5` |
| `preprocess`, three unbounded variables | `preprocess-6`; `split-9` runs the same shape through the solver |
| Every exported function | all 23; the generator refuses to write the file if one has no block. Fewest: `computeObjective`, `applyShiftToObjective` and `findFeasibleSolutionReserving`, 3 each |

127 blocks are whole `twoPhaseSimplex` results, against a target of about 45.
209 of the 285 blocks cite a line of `TwoPhaseSpec.hs`; the rest are new
inputs, each one there to reach something the spec's inputs do not (the order
of transforms, a reserved set with a gap, a replacement variable that is
already a key).

### Fuel

Each block of `fuel.out` carries the Info lines the Haskell logged. The fuel
the Lean call needs is the largest `n` among the `simplexPivot: pivot n:` lines.
For each block there is a guard with that fuel (the Haskell result), one with
one less (`.error .outOfFuel`), and one with 1000 (the same result); the five
`twoPhaseSimplex` blocks also check `solve` both ways (`some` and `none`).

| Label | What | Fuel needed |
|---|---|---|
| `fuel-1` | page 50 LP, one descent, three pivots | 4 |
| `fuel-2` | already optimal | 1 |
| `fuel-3` | phase one and two objectives; the descents end at pivots 3, 1 and 3 | 3 |
| `fuel-4` | phase one ends at pivot 5, then an unbounded objective at pivot 1 | 5 |
| `fuel-5` | infeasible, only phase one pivots | 2 |
| `fuel-6` | `simplexPivot` itself | 2 |
| `fuel-7` | `findFeasibleSolution` | 3 |
| `fuel-8` | `optimizeFeasibleSystem` | 2 |

`fuel-3` is the one that shows each call of `simplexPivot` gets the whole
amount: three descents of 3, 1 and 3 pass with fuel 3, not 7.

### Checks that are not committed tests

- **The guards are not vacuous.** `gen_tests.py --mutate` writes the same
  guards with one number of each expected value changed. All 258 fail. The
  other 27 blocks have a result with no number in it (`Nothing`, `Unbounded`,
  empty maps), so there was nothing to change.
- **600 random systems agree.** `random.ghci` draws small systems from a fixed
  generator: one to four variables with gaps in their ids, up to four
  constraints, up to two objectives, every kind of domain, halves and zeros
  among the coefficients. The Haskell found 353 feasible and 247 infeasible;
  192 needed artificial variables. Lean gives the same whole `SimplexResult`
  on all 600. The script is kept; its 470 kB of output is not. README has the
  commands.
- **Error messages.** For the three `error` sites I could reach from ghci
  (`pivot` twice, `simplexPivot`), the Haskell exception text equals the Lean
  message. For `toTableauRow` (both) and `removeBasic` I evaluated the Lean
  side only; those Haskell helpers are `where`-bound and cannot be called.
  The two remaining sites, both in `runPhaseOne`, I could not reach from any
  input on either side.
- **Shape of the `Except` code.** Seven definitions use `do`. `#print` of the
  six that are not recursive shows no `__do_jp` join point. The seventh,
  `simplexPivot`, unfolds as hoped: `simplexPivot 0 v d = .error .outOfFuel`
  holds by `rfl`, and both the missing-row case and the already-optimal case
  of `simplexPivot (n + 1) v d` close with `simp [simplexPivot, h]; rfl`.
  `removeBasic` equals its written-out `match` by `rfl`. In 4.36 a
  `let x := e` inside `do` elaborates to `have`, not `let`.
- `#print axioms twoPhaseSimplex`: `propext`, `Classical.choice`, `Quot.sound`,
  as for the reviewer's probe.

## Commands run, with results

Haskell side, from `hs-fix` at `4acd749` (`git diff 7e29aee HEAD -- src` is
empty, `git status` clean before and after):

```
$ nix develop -c cabal repl -v0 lib:simplex-method < solver.ghci      # 151 blocks, stderr empty
$ nix develop -c cabal repl -v0 lib:simplex-method < functions.ghci   # 126 blocks, stderr empty
$ nix develop -c cabal repl -v0 lib:simplex-method < fuel.ghci        #   8 blocks, stderr empty
```

A second run of each printed byte-identical output.

Lean side, from the worktree root:

```
$ python3 docs/process/port-two-phase/haskell-expected/gen_tests.py --check
TwoPhase.lean matches: 285 blocks, 311 guards

$ python3 .../gen_tests.py --mutate $S/Mutated.lean
258 guards that must fail, 27 blocks without a number to change
$ nix develop -c lake env lean -DmaxErrors=100000 $S/Mutated.lean     # 258 errors, one per guard

$ python3 .../gen_tests.py --from $S/random.out $S/Random.lean
wrote .../Random.lean: 600 blocks, 600 guards
$ nix develop -c lake env lean -DmaxErrors=100000 $S/Random.lean      # exit 0, no errors
```

Banned words: `grep -rnwF` for each of `sorry`, `partial`, `unsafe`, `panic!`,
`axiom`, `mergeWith`, `eraseMany`, `minEntry?`, `Id.run`, `unless`, `try` over
`Linear/`, `Linear.lean`, `Test/`, `Test.lean` gives one hit in all:

```
Linear/Simplex/SpecSanity.lean:281:The textbook notion enforces every domain. The two agree unless the domain map
```

It is the word "unless" in the prose of a docstring, not the `unless`
construct, and the file is not mine. My two files have no hit.
(Amended in fix round 1. This paragraph first said there was no hit at all:
I ran the search before the rebase that brought `SpecSanity.lean` into this
worktree, and the review of commit `cb16cfc` found the hit.)
`TwoPhase.lean` also has no `termination_by`, `decreasing_by`, `mut`, `for`,
`return` or `private`.

Builds, last, after `rm -rf .lake/build`:

```
$ nix develop -c lake build
✔ [2/12] Built Linear.Simplex.Types (319ms)
✔ [4/12] Built Linear.Simplex.Spec (204ms)
✔ [6/12] Built Linear.Simplex.Util (289ms)
✔ [8/12] Built Linear.Simplex.Solver.TwoPhase (327ms)
✔ [10/12] Built Linear (165ms)
Build completed successfully (12 jobs).

$ nix develop -c lake build Test
✔ [10/18] Built Test.Support (232ms)
✔ [12/18] Built Test.Util (195ms)
✔ [14/18] Built Test.TwoPhase (2.3s)
✔ [16/18] Built Test (166ms)
Build completed successfully (18 jobs).
```

The only other output is nix's "Git tree is dirty" line.

`git status --short` in the worktree at the end:

```
 M Linear/Simplex/Solver/TwoPhase.lean
 M Test/TwoPhase.lean
?? docs/process/port-two-phase/
```

## Open points

1. **The test file is generated, and is 3819 lines.** The generator needs
   `python3`, which is not in the flake's dev shell (I used the system one).
   Building and checking the tests needs only Lean. If you would rather have a
   hand-written file, the blocks stay valid as its source.
2. **No committed test reaches an `error` site.** The plan says no test may use
   an input on which the Haskell throws, and I kept to that. If you read that
   sentence as being about division by zero only, three sites can be pinned
   with provenance (`pivot` twice and `simplexPivot`); a script that catches
   `ErrorCall` and prints the message is a few lines.
3. **`let` or definition for value bindings** (departure 1). If the proofs
   want to name `runPhaseOne`'s `maxVar` or `objectiveVar`, turning a `let`
   into a definition is mechanical and does not touch the tests.
4. **Parameter order of helpers** follows scope order, as described above the
   mapping table. The plan's sentence allows the textual reading too.
5. **My results rest on step 0 code whose full tests are A's stage 2.**
   `simplifySystem`, `tableauInDictionaryForm`, `mapAccumL` and the map
   stand-ins are exercised by every solver case here and agree with the
   Haskell through them, but they have no direct tests on this branch beyond
   A's two step 0 guards.
6. **`autoImplicit`.** `Util.lean` relies on it for `α β cmp`. With it on, a
   misspelt or unimported type name in a signature becomes an implicit
   argument without a word (see departure 10). Not my file; worth knowing
   before the proof files start.
7. **Message whitespace** at the three interpolation seams, as noted under the
   `error` table.

## Fix round 1

Review round 1 (`review-round1.md`, commit `cb16cfc`) asked for changes in the
tests only, and `responses.md` accepted all four findings. This round adds 16
blocks and changes nothing in `Linear/Simplex/Solver/TwoPhase.lean`
(`git diff --stat -- Linear` is empty). No git writes.

### What changed

| File | Change |
|---|---|
| `haskell-expected/gaps.ghci`, `gaps.out` | new: the reviewer's 12 blocks (findings 1 and 3) |
| `haskell-expected/errors.ghci`, `errors.out` | new: the reviewer's 4 error blocks (finding 2), without their control block |
| `haskell-expected/gen_tests.py` | reads the two new files; an `error:` line becomes `== .error (.impossible "<text>")` |
| `haskell-expected/README.md` | describes the two files and the `error:` form |
| `Test/TwoPhase.lean` | regenerated |
| `report.md` | banned-word paragraph amended (finding 4); this section |

| Finding | Blocks added |
|---|---|
| 1, `removeArtificialBasics` | `gap-remove-1` to `gap-remove-4` |
| 2, `error` sites | `error-pivot-1`, `-2`, `-3`, `error-simplex-1` |
| 3, behaviours visible only in direct calls | `gap-ratio-1`, `gap-display-1`, `gap-apply-1`, `gap-shift-map-1`, `gap-split-map-1`, `-2`, `gap-unapply-1`, `-2` |
| 4, banned-word search | no block; the paragraph under "Commands run" now lists the one hit |

I kept the reviewer's labels, descriptions and inputs, and put the blocks in
two scripts of their own so that the output can be compared with theirs
directly.

**The Haskell was rerun for every added block.** My `gaps.out` is
byte-identical to `review-scratch/tests/gaps.out`. My `errors.out` equals the
first four blocks of the reviewer's `errors.out`; the only differences are my
section line and their fifth block, a control that does not throw, which I
left out because the brief asks for the four error blocks.

**The generator.** A block may now end in `error: "<text>"` where the others
have `result:`. The text must be a string that Haskell's `show` prints
unescaped (the script stops otherwise), and it goes into the guard between the
same quotes. Such a block is refused for a function that does not return
`Except` in Lean. Open point 2 of the report is closed by this: the three
sites that can be reached from ghci are pinned, and `error-pivot-3` pins that
`pivot` checks the leaving row first. The other five sites are in
`where`-bound helpers or behind states I could not construct, and stay
unpinned, as the review says.

### Guard counts

| | Blocks | `#guard`s | Lines of `Test/TwoPhase.lean` |
|---|---|---|---|
| Before (`cb16cfc`) | 285 | 311 | 3819 |
| After | 301 | 327 | 3973 |

Each added block is one guard. With `--mutate`, 274 guards are written (258
before, plus the 16 new ones; an error block is mutated by changing its
message) and all 274 fail. The same 27 blocks as before have no number to
change.

### The three wrong ports of finding 1

Each was built in a copy of the project outside the worktree (the session
scratch directory): `Linear/`, `Test/` and the lake files copied, one change
made to the copy of `TwoPhase.lean`, then `lake build Test`, once with the
test file of `cb16cfc` and once with the new one. The unchanged port went
through the same steps as a control. No copy gave an error or a warning in
`TwoPhase.lean` itself.

| Change in the copy | Line | Failing, 311 guards | Failing, 327 guards |
|---|---|---|---|
| none (control) | | 0 | 0 |
| `minKey?` to `maxKey?` in `removeBasic` | 190 | 0 | 3: `gap-remove-1`, `-2`, `-3` |
| `coeff != 0` to `coeff > 0` in `removeBasic` | 190 | 0 | 2: `gap-remove-2`, `-3` |
| `artificialVars.foldlM` to `artificialVars.reverse.foldlM` | 201 | 0 | 1: `gap-remove-4` |

So all three fail at least one guard now, and none did before. One number
differs from the review text, which says the three fail "3, 3 and 1" guards:
`coeff > 0` fails 2. The reviewer's own log agrees with 2
(`review-scratch/tests/mutants-gaps.out`, row `rb-06`: `gap-remove-2`,
`gap-remove-3`), so the sentence in the review is a slip, not a difference
between our runs.

### Commands run, with results

Haskell side, from `hs-fix` at `4acd749`, `git status` clean before and after:

```
$ for s in solver functions fuel gaps errors; do
    nix develop -c cabal repl -v0 lib:simplex-method < $D/$s.ghci | diff -q - $D/$s.out
  done                                     # no output: all five reproduce
$ diff $D/gaps.out review-scratch/tests/gaps.out      # no output
```

Lean side, from the worktree root:

```
$ python3 docs/process/port-two-phase/haskell-expected/gen_tests.py --check
TwoPhase.lean matches: 301 blocks, 327 guards

$ python3 .../gen_tests.py --mutate $S/Mutated2.lean
274 guards that must fail, 27 blocks without a number to change
$ nix develop -c lake env lean -DmaxErrors=100000 $S/Mutated2.lean    # 274 errors, one per guard
```

Banned words: one hit, as in the amended paragraph above
(`Linear/Simplex/SpecSanity.lean:281`, "unless" in a docstring); none in my
files.

Builds, last, after `rm -rf .lake/build`:

```
$ nix develop -c lake build
✔ [2/14] Built Linear.Simplex.Types (357ms)
✔ [4/14] Built Linear.Simplex.Spec (218ms)
✔ [6/14] Built Linear.Simplex.Util (321ms)
✔ [8/14] Built Linear.Simplex.SpecSanity (280ms)
✔ [10/14] Built Linear.Simplex.Solver.TwoPhase (354ms)
✔ [12/14] Built Linear (185ms)
Build completed successfully (14 jobs).

$ nix develop -c lake build Test
✔ [10/18] Built Test.Support (251ms)
✔ [12/18] Built Test.Util (448ms)
✔ [14/18] Built Test.TwoPhase (2.6s)
✔ [16/18] Built Test (183ms)
Build completed successfully (18 jobs).
```

No errors and no warnings; the only other output is nix's "Git tree is dirty"
line.

### Left as it was

- The reviewer's files under `review-scratch/` are untouched.
- The earlier sections of this report still give the counts of the first
  submission (285 blocks, 311 guards); the table above has the current ones.
