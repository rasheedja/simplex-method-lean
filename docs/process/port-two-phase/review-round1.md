Reviewed commit: cb16cfc

# Review round 1: port of `TwoPhase` (branch `port/two-phase`)

**Verdict: changes needed, in the tests only.** `Linear/Simplex/Solver/TwoPhase.lean`
needs no change. Two should-fix findings, both about what the guards pin, and
two nits.

I found no input on which the Lean and the Haskell differ, other than the
departures the plan already accepts. The two were run side by side on
1,411,956 cases (831,956 whole `twoPhaseSimplex` results and 580,000 lines of
direct calls to the lower-level functions) and the outputs are byte-identical,
including the fuel each run needs and the text of every exception.

Scope: `git diff port/algorithm...HEAD`, which touches only B's two files and
`docs/process/port-two-phase/`. Haskell side: `hs-fix` at `4acd749`, whose
`src` is identical to `7e29aee`.

## Findings

### 1. should-fix: three decisions of `removeArtificialBasics` are not pinned by any guard

- **Location:** `Test/TwoPhase.lean` and `haskell-expected/solver.ghci`. The
  code is `TwoPhase.lean:190` (`coeff != 0` and `minKey?`) and `:201`
  (`foldlM` over `artificialVars`); Haskell lines 224 and 216.
- **Evidence:** three wrong ports pass all 311 guards. I rebuilt each one
  myself (port text with one change, then the unchanged test text): 0 errors.

  | Change at line 190 / 201 | Guards failing | Systems out of 20,000 where it changes the result |
  |---|---|---|
  | `maxKey?`: the largest candidate enters | 0 | 1,747 |
  | `coeff > 0`: only a positive coefficient may enter | 0 | 289 |
  | `artificialVars.reverse.foldlM` | 0 | 52 |

  The plan's coverage list asks for the "negative pivot coefficient" case
  (spec 238). It is there as `artificial-3a/b`, but it gives the same
  dictionary when the negative candidate is refused, so it cannot fail. B's
  600 random systems catch only the first change.
- **The port is right at all three.** The differential run (section 2) covers
  them: the `maxKey?` port differs from the Haskell on 412 lines of a 26,700
  line sample.
- **Expected:** blocks that fail under each change. Four inputs with their
  Haskell output are in `review-scratch/tests/gaps.ghci` and `gaps.out`
  (`gap-remove-1` to `-4`). `Gaps.lean`, made from them by B's generator,
  passes on the real port, and the three wrong ports fail 3, 3 and 1 of its
  guards.

### 2. should-fix: pin the three reachable `error` sites (B's open point 2)

I agree with the orchestrator.

- **Location:** `TwoPhase.lean:89`, `:97` (`pivot`) and `:139` (`simplexPivot`).
- **Evidence:** wrong ports that return a value instead of throwing at these
  sites, or swap the two messages of `pivot`, pass all 311 guards. The Haskell
  exception text equals the Lean message on every throwing call of the
  differential run: 16,988 "Basic variable not found in Dict", 7,607 "non
  basic variable not found in basic row", 8,467 "objective row missing from
  the dictionary" (`review-scratch/diff/exception-texts.txt`).
- **Expected:** four blocks (the three sites, plus `pivot` with both missing,
  which pins the order of its checks). `review-scratch/tests/errors.ghci`,
  `errors.out` and `Errors.lean` have them. The generator needs an `error:`
  line rendered as `== .error (.impossible "<text>")`.
- **On the plan sentence** "No test may use an input on which the Haskell run
  throws": it sits in the division-by-zero bullet, where the Lean value has no
  Haskell provenance. At an `error` site the exception text is the
  provenance. B kept to the letter, so the request should say this explicitly.
- The other five sites cannot be reached from ghci and stay unpinned.

### 3. nit: seven behaviours visible only through direct calls are not pinned

Each wrong port below passes all 311 guards. None is reachable through
`twoPhaseSimplex` with the transforms `preprocess` generates.

| Line | Unpinned behaviour |
|---|---|
| 110 | the ratio test skips a row with a negative constant (`row.constant ≥ 0`) |
| 402 | `displayResults` drops artificial rows as well as slack rows |
| 598 | `applyTransforms` folds the objective from the right |
| 503 | `shiftVarInMap` with `newVar = oldVar` |
| 510 | `splitVarInMap` with `oldVar` equal to `posVar` or `negVar` |
| 618, 623 | unapplying `Shift v v _` and `Split v v _` |

**Expected:** optional. Eight blocks in `gaps.ghci` close them; the one for
line 110 is the one worth having.

### 4. nit: the report says the banned-word search has no hit; it has one

- **Evidence:** `grep -rnwF unless Linear` gives
  `Linear/Simplex/SpecSanity.lean:281`, the word in a docstring. Not B's file,
  and not a construct.
- **Expected:** the plan asks the report to list such a hit with its reason.

## 1. Fidelity, by reading

Every definition was read against its original. Result: the same checks in
the same order, the same fold directions and operand orders, the same
treatment of zeros and missing keys, the same ids.

| Lean | Haskell lines | Result |
|---|---|---|
| `pivot` and its four helpers | 834–889 | identical; leaving row looked up first, then the entering coefficient |
| `simplexPivot.ratioTest`, `.ratios` | 812–826 | identical filters in the same order; the plan's `minimumBy` |
| `simplexPivot` | 757–810 | identical after the fuel match; `minKey?` of the positive coefficients |
| `removeBasic`, `removeArtificialBasics` | 213–226 | identical: missing row, nonzero constant, least nonzero non-artificial key, erase or pivot; left fold in list order |
| `systemInStandardForm` and helpers | 267–286 | identical: `eq` takes no id, `leq` +1, `geq` −1, slack list reversed |
| `systemWithArtificialVars` and helpers | 300–330 | identical rule and order; coefficient 1 iff `r ≥ 0` |
| `createArtificialObjectiveRow` | 340–359 | identical; constant by `List.sum` (departure 3) |
| `runPhaseOne` | 129–256 | every quantity from the same list: `maxVar` from the system as given plus the reserved set, slack ids from `maxVar`, artificial ids from `maxVarWithSlackVars`, `objectiveVar = finalMaxVar + 1`; `removeArtificialBasics phase1Dict` bound in the zero branch only |
| `findFeasibleSolution`, `…Reserving`, the three constant-constraint functions | 88–124 | identical |
| `displayResults`, `restoreSign`, `valueOf` | 383–396 | identical |
| `phase2ObjectiveRow`, `signedObjective`, `substitute` | 407–425 | `TreeMap.foldr` is the same right fold; `new + old`; `acc` on the left of the union; `c * coeff` |
| `optimizeFeasibleSystem`, `optimizeAllObjectives`, `postprocess`, `computeObjective` | 365–516 | identical |
| `getTransform`, `generateTransform`, `preprocess` | 522–580 | identical: `foldr` from `([], maxVar + 1)`, `newTransforms ++ transforms`, split ids `n`, `n + 1` |
| the `apply…` functions, `shiftVarInMap`, `splitVarInMap`, `withLhs`, `withRhs` | 584–713 | identical, including erase-then-insert order |
| `unapplyTransformToVarMap`, `unapplyTransformsToVarMap` | 716–741 | identical; `foldl` |
| `twoPhaseSimplex`, `solve` | 433–478 | identical; `solve` is the plan's two lines |

### Every difference found

None is a finding.

1. **Ids are `Nat`** (rule 2). Negative ids cannot be written. The Haskell
   `Int` also wraps: with a variable at `maxBound` its slack id is `minBound`,
   where Lean gives 2^63 (`review-scratch/diff/intbound.*`).
2. **Division by zero in `pivot`** (accepted): the Haskell throws "Ratio has
   zero denominator" when the row is read, Lean returns zeros
   (`divzero.*`). 357 generated cases were skipped for this reason.
3. **Fuel.** `outOfFuel` has no Haskell counterpart, and fuel is matched
   before the objective row is looked up.
4. **Strictness.** `removeArtificialBasics` runs when `runPhaseOne` returns;
   the Haskell leaves a thunk. This is the plan's "zero objectives" departure.
5. **Messages:** three lose their interpolated value and a space at the seam.
   Accept as written; nothing compares against them.
6. **B's departures 1 to 10**, and two helpers with no Haskell counterpart
   (`withObjective`, `getTransform.boundTransforms`).
7. **Unlisted, same kind as departure 5:** `phase2ObjectiveRow.substitute`,
   `getTransform` and `preprocess` use projections where the Haskell matches a
   constructor.
8. **Log-only bindings dropped:** `pivotNumber`, `objectiveConstant`;
   `objectiveFunc` is inlined.

### Faithful by reading, but no test can show it

`phase2ObjectiveRow`'s fold direction and the operand order of its two
unions, the operand order in `pivot.substitute`, `basicVar ≠ objectiveVar` in
the ratio test, the second clause of the `minimumBy` order, `withoutKeys` in
`createArtificialObjectiveRow`, and the objectives' `foldr` in `preprocess`.
Changing any of them changes no result (0 differing lines for the two I ran
as controls). All match the Haskell text.

## 2. Fidelity, by running

`review-scratch/diff/prelude.ghci` (Haskell) and `Diff.lean` (Lean) build the
same inputs from the same generator and print one line per case: input,
result, and fuel. Each line carries its input, so a mismatch between the two
generators would also show. `section.sh` compares the two outputs with `cmp`;
`results/*.txt` has line counts and SHA-256 per section, `summary.txt` the
table.

| Section | Cases | What |
|---|---|---|
| T1–T9 | 760,000 | random systems, nine profiles: up to 8 variables and 12 constraints, up to 3 objectives, ids with gaps and id 0, every domain shape including empty and coincident bounds, explicit zeros, empty left-hand sides, constant constraints, repeats under another relation, scaled copies, dependent equations |
| X1–X3 | 67,212 | exhaustive small systems, including every triple over 12 constraints for the `simplifySystem` paths |
| HC | 1,728 | Chvátal's, Beale's and Kuhn's cycling examples under every renumbering and row order |
| HK | 16 | Klee–Minty cubes up to dimension 8 (67 pivots) |
| HA | 3,000 | assignment problems: all equations, one redundant |
| F | 100,000 | 24 functions per line: the transform functions on arbitrary and coinciding ids, `preprocess`, `getTransform`, `postprocess`, and the rest |
| P | 100,000 | `pivot`, including missing rows and columns |
| S80, S81 | 200,000 | `simplexPivot` on feasible and on arbitrary dictionaries |
| PH | 60,000 | `runPhaseOne`, `findFeasibleSolutionReserving`, `findFeasibleSolution` with reserved sets |
| O2, O3 | 120,000 | `optimizeFeasibleSystem` and `optimizeAllObjectives`, with objectives over slack, artificial and objective ids |

All 22 sections are identical. Of the 831,956 solver cases, 410,855 are
infeasible and 275,712 are feasible with artificial variables.

- **Fuel.** The Haskell side prints the largest pivot number it logged; the
  Lean side tries fuel 0, 1, 2, … and prints the first that is enough. They
  agree on every line, and the result at that fuel equals the result at fuel
  2000. Largest value: 68.
- **Controls.** `controls.py` runs wrong ports through the same harness.
  First pass, 26,700 lines: the unchanged port differs on 0; 20 wrong ports
  differ on 2 to 5,354 lines; 3 that should be equivalent differ on 0. Three
  more were mis-measured (a compiler warning shifted the lines). I fixed the
  comparison and started a rerun with two more ports and sections S81 and O2;
  it had not finished when this was written and will overwrite
  `controls.txt`.

## 3. Plan conformance

Conforms. Rules 1 to 11 checked; the fixed shapes (fuel match, both
`(m.filter p).minKey?` sites, `minimumBy` with the given order, where
`removeArtificialBasics` is bound, `solve`) are exact. No banned construct in
B's files; helper parameter order follows one rule throughout. Both files
compile with no output; `lake build --no-build Linear Test` is up to date.

**B's departures: accept all ten.**

| # | Decision |
|---|---|
| 1 `let` for value bindings | accept; no proof problem (section 5) |
| 2 `toList` in `isConstantConstraint` | accept; `values` has 2 lemmas, `toList` 29 |
| 3 `List.sum` | accept |
| 4 conditions as propositions | accept; `split` hands the hypothesis over |
| 5, 6, 7, 8, 9 | accept; same computation |
| 10 imports `Spec`, `autoImplicit false` | accept; rule 10 needs the import |

Open points 4 (parameter order) and 7 (message whitespace): accept as written.

## 4. Tests

The generated file is trustworthy.

- **Reruns.** The three ghci scripts reproduce the recorded `.out` files byte
  for byte.
- **Generator.** It rewrites syntax and computes only the fuel.
  `gen_tests.py --check` passes. An independent script
  (`review-scratch/tests/crosscheck.py`) pairs all 311 guards with their 285
  blocks and compares 8,889 numbers, constructors and field order: no
  mismatch.
- **Teeth.** Of 145 single-change wrong ports, 123 fail a guard, 12 are
  equivalent, 10 are the gaps of findings 1 and 3 (`mutants.out`).
- **Coverage.** Every item of the plan's list has its labels, with the
  exception in finding 1. All listed functions have guards.

## 5. Provability

The definitions unfold cleanly. `review-scratch/prove/Prove.lean` has 71
theorems, no `sorry`, and compiles in about 4 seconds; I recompiled it and
read the statements.

- `simplexPivot 0 v d = .error .outOfFuel` is `rfl`; B's two `simp` claims hold.
- `pivot l e d = .ok d'` gives the exact shape, `e ∈ d'`, and `l ∉ d'` when `l ≠ e`.
- `simplexPivot … = .ok (some d')` gives an objective row with no positive coefficient.
- More fuel never changes an `ok` result, proved up to `twoPhaseSimplex`.
- Slack and artificial ids are fresh; no row of `removeArtificialBasics`'
  result mentions an artificial; `ratioTest` returning `some b` means the
  pivot cannot throw.

**Departure 1.** After `unfold runPhaseOne`, `split` fails until the `have`s
are dealt with. `extract_lets` or a `rfl` bridge to named pieces both work,
so the choice can be made in the proof files without touching the port.

What fought back, none of it B's: core has no `Except` lemmas for `bind`
against `.ok` (three are needed on day one), and `omega` does not see through
`abbrev Var := Nat`.

## Reviewer's files

All under `docs/process/port-two-phase/review-scratch/`. No tracked file was
edited and no git writes were made.

| Directory | Contents |
|---|---|
| `diff/` | the differential harness, per-section results, controls, the two departure probes |
| `tests/` | reruns, the cross-check, the wrong-port table, the gap and error blocks |
| `prove/` | `Prove.lean` and the `#print` output |
