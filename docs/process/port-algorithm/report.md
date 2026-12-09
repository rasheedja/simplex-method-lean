# Report: implementor A, branch `port/algorithm`

Stage 2 is done. `Test/Util.lean` now holds 77 `#guard`s, all passing, each
with an expected value taken from a Haskell run. Both builds pass from a clean
build directory with no errors and no warnings.

**No bug was found in the stage 1 code.** Nothing under `Linear/`, nor
`Test/Support.lean`, `Test/TwoPhase.lean`, `Test.lean`, `Linear.lean` or
`lakefile.toml`, has changed since the step 0 commit `952e9ac`
(`git diff --quiet 952e9ac -- <those paths>` succeeds). B's base is unchanged.

Stage 2 changed or added only:

| File | Change |
|---|---|
| `Test/Util.lean` | 2 guards from step 0, plus 75 new ones |
| `docs/process/port-algorithm/haskell-expected/util.ghci` | new: the script, one labelled block per new guard |
| `docs/process/port-algorithm/haskell-expected/util.out` | new: its raw output |

No git writes were made.

## What was translated

`Linear.Simplex.Util` (Haskell `src/Linear/Simplex/Util.hs`, source of truth
`7e29aee`) into `Linear/Simplex/Util.lean`, function for function:

| Haskell | Lean |
|---|---|
| `isMax` | `isMax` |
| `RelationKind`, `RelationSummary`, `ConstraintKey` | same names |
| `constraintKey`, `constraintKind` | same names |
| `singleRelationSummary`, `mergeRelationSummary` | same names |
| `simplifySystem` | `simplifySystem` |
| its `where` helpers `summaries`, `emitAtKey`, `emitted`, `firstOccurrence`, `repeatsFirstKind` | `simplifySystem.summaries`, `.emitAtKey`, `.emitted`, `.firstOccurrence`, `.repeatsFirstKind` |
| `tableauInDictionaryForm` | `tableauInDictionaryForm` |
| `combineVarLitMapSums`, `foldVarLitMap` | same names |
| `showT`, `logMsg`, `runTimestampedStdoutLoggingT` | not ported (rule 11) |

`Types.lean` gained `Var := Nat` and `SolverError`. Exact signatures are in
`step0-report.md` and have not changed.

## Departures from the Haskell

Each of these was either fixed by the plan or listed in `step0-report.md` and
accepted. None changes a result on any input the tests use.

1. **`Var` is `Nat`** (rule 2).
2. **`ConstraintKey` is the ascending list**, `List (Var × SimplexNum) × SimplexNum`,
   not the map. `Data.Map` compares maps as ascending lists, so the grouping
   is the same; the list makes equal keys equal terms, which `TreeMap` lemmas
   need. Tests `util-simplify-17` and `-18` pin both directions: insertion
   order does not split a key, an explicit zero coefficient does.
3. **`firstOccurrence` builds `.eq constraint.lhs constraint.rhs`.** The
   Haskell rebuilds from `constraintKey constraint`; here the key no longer
   holds the map.
4. **`firstKindCount` and the `seen` counts are `Nat`**, `Int` in the Haskell.
   They are only incremented and capped with `min 2`.
5. **Division by zero** in `tableauInDictionaryForm` is Lean's total `/`
   (accepted departure in the plan). No test uses a zero basic coefficient.
6. **`where` helpers are public top-level definitions** (rule 1).
   `emitAtKey` takes the `summaries` map as its leading parameter, since the
   Haskell helper captures it. They are declared in dependency order, not the
   Haskell's `where` order.
7. **`summaries` is one `foldl` of `insertWith`**; the Haskell maps to pairs
   and calls `M.fromListWith`. Test `util-insertWith-3` checks that fold
   against `M.fromListWith (-)`.
8. **`combineVarLitMapSums` and `foldVarLitMap`** are a `foldl` of `alter`,
   not `M.unionWith`/`M.unionsWith` (bodies fixed by the plan, rule 7).
9. **`RelationKind`** constructors are `relationLeq`, `relationGeq`,
   `relationEq`, and it derives `DecidableEq` for the Haskell `Eq`.
   `RelationKind`, `RelationSummary` and `SolverError` also derive `Repr`.
10. **Three scoped `Ord` instances** (`Rat`, `Var × SimplexNum`,
    `ConstraintKey`) have no Haskell counterpart; Lean 4.36 has no `Ord Rat`.
11. **`SolverError`** is new (rule 4).

## Helpers introduced

Library, in `Util.lean`, standing in for functions `Std` lacks:
`insertWith`, `withoutKeys`, `restrictKeys`, `keysSet`, `unions`, `signum`,
`minimumBy`, `mapAccumL`, `mapAccumLM`.

Test-only, in `Test/Support.lean`: derived `BEq` for the `Types.lean` types,
`SolverError`, `RelationSummary` and `Except`; literal helpers `mapOf`,
`varLitMap`, `dict`, `tableau`, `varDomainMap`, `varSet`.

Test-only, private to `Test/Util.lean`: `a`, `m` (shared inputs) and `ratioLt`
(the order the plan gives `ratioTest`). They are `private` so they cannot
clash with names in B's `Test/TwoPhase.lean`.

## Tests

77 guards. The label in the comment above each guard names its block in the
script and output; I checked by script that the 77 labels in `Test/Util.lean`
and the 77 labels in `step0.out` plus `util.out` match one to one.

| Group | Guards | Notes |
|---|---|---|
| `isMax` | 4 | the four `UtilSpec` cases |
| `simplifySystem` | 21 | all 12 `UtilSpec` unit cases (labels cite the spec line), the documented corner, and 8 more |
| `constraintKey`, `constraintKind`, `singleRelationSummary`, `mergeRelationSummary` | 8 | including both argument orders of `mergeRelationSummary` |
| `tableauInDictionaryForm` | 4 | both `UtilSpec` cases, plus non-unit, negative and missing basic coefficients |
| `combineVarLitMapSums` | 6 | the `UtilSpec` cases, plus a sum landing on zero (the key is kept) |
| `foldVarLitMap` | 5 | the four `UtilSpec` cases, plus fractions with a cancellation |
| `insertWith` | 4 | `(-)` on a present and an absent key; a `fromListWith (-)` fold; `(++)` at `String` keys |
| `withoutKeys`, `restrictKeys` | 5 | including the empty set and keys absent from the map |
| `keysSet`, `unions` | 6 | including empty inputs and a non-`Rat` value type |
| `signum` | 3 | negative, zero, positive |
| `minimumBy` | 5 | the `ratioTest` order; a tie; `[]`; minimum last; singleton |
| `mapAccumL` | 3 | a non-commutative step; `[]`; a list accumulator |
| `mapAccumLM` | 3 | all succeed; two steps fail; `[]` |

The eight extra `simplifySystem` cases cover: the corner with `geq` first; the
corner with a third `leq`; `eq` first and repeated; ten constraints over four
keys; one key built in two insertion orders; an explicit zero coefficient;
an empty left-hand side with fractions and negatives; interleaved keys.

Where the Haskell expression is not literally the Lean function:

- **`util-minimumBy-2` (the tie).** Haskell `minimum` on `(ratio, var)` pairs
  cannot show which of two equal elements wins. The script uses `minimum` on
  `Data.Semigroup.Arg`, whose order looks at the first component only; the
  Lean side calls `minimumBy` with `x.1 < y.1`. Both return the first.
- **`util-minimumBy-3`.** `minimum []` throws, so the script runs the guarded
  form the solver uses, `case xs of [] -> Nothing; _ -> Just (minimum xs)`.
- **`mapAccumLM`.** The Haskell solver has no monadic `mapAccumL` (it calls
  `error` inside a pure one). The script uses `Data.Traversable.mapAccumM` in
  `Either String`; the Lean side uses `Except String`.
- **`util-insertWith-3`.** Haskell `M.fromListWith (-)`; Lean a `foldl` of
  `insertWith`, which is how `simplifySystem.summaries` is written.
- **`util-summary-*`.** `RelationSummary` has no `Show`, and the Haskell key
  holds a map; the script prints the fields and `M.toList` of the key.

**Do the guards have teeth?** A scratch file, not committed, defined wrong
variants and asserted each gives a value different from a committed expected
value: `insertWith` with `f old new`; `minimumBy` with the last minimum
winning; `minimumBy` comparing the ratio only; `mapAccumL` right to left;
`mergeRelationSummary` with swapped arguments; `withoutKeys` and
`restrictKeys` exchanged; `signum` without the zero case;
`tableauInDictionaryForm` without negation and division. All were
distinguished. The same file checked that the derived `BEq` tells apart values
differing in relation, map, right-hand side, set contents and error message.

## Commands run

All from the worktree root unless stated. Haskell runs are from `hs-fix`, at
`4acd749`; `git diff 7e29aee HEAD -- src` there is empty, and `hs-fix` has no
uncommitted changes after the runs.

**Expected values, and a rerun to confirm they reproduce:**

```
$ cd hs-fix
$ nix develop -c cabal repl -v0 lib:simplex-method < <haskell-expected>/util.ghci  | diff - <haskell-expected>/util.out
$ nix develop -c cabal repl -v0 lib:simplex-method < <haskell-expected>/step0.ghci | diff - <haskell-expected>/step0.out
```

Both diffs are empty. Standard error holds only nix's "fetching git input"
line.

**Banned words.** `grep -rnwF` for each of `sorry`, `partial`, `unsafe`,
`panic!`, `axiom`, `mergeWith`, `eraseMany`, `minEntry?`, `Id.run`, `unless`,
`try` over `Linear/`, `Linear.lean`, `Test/`, `Test.lean`: zero hits for
every word, so there is nothing to explain.

**Builds, last, after `rm -rf .lake/build`:**

```
$ nix develop -c lake build
✔ [2/12] Built Linear.Simplex.Types
✔ [4/12] Built Linear.Simplex.Spec
✔ [6/12] Built Linear.Simplex.Util
✔ [8/12] Built Linear.Simplex.Solver.TwoPhase
✔ [10/12] Built Linear
Build completed successfully (12 jobs).

$ nix develop -c lake build Test
✔ [6/14] Built Test.Support
✔ [8/14] Built Test.TwoPhase
✔ [10/14] Built Test.Util
✔ [12/14] Built Test
Build completed successfully (14 jobs).
```

Both exit 0 with no warnings. The only other output is nix's "Git tree is
dirty" line.

## Open concerns

- **The `UtilSpec` QuickCheck properties are not ported.** There is no
  property testing here; idempotence, the length bound, agreement with the
  quadratic reference implementation, and the commutativity and associativity
  of `combineVarLitMapSums` are checked only on the fixed cases above.
- **The tableau round-trip tests are not ported.** `dictionaryFormToTableau`
  is a helper defined inside `UtilSpec.hs`, not library code, so it and its
  two round-trip properties have no Lean counterpart.
- **The five `simplifySystem.*` helpers have no direct guard.** They are
  `where`-bound in the Haskell and cannot be called from ghci, so there is no
  Haskell value to compare against. They are exercised through the 21
  `simplifySystem` cases.
- **`mapAccumLM` is compared against `mapAccumM`**, a base function the
  Haskell solver does not itself call. It is the closest Haskell behaviour to
  test against.
- **Anyone who writes `open Linear.Simplex` gets an `Ord Rat`** (accepted in
  the plan). Code inside the namespace, including B's, sees it too.
- **An elaboration trap for later proof files** (details in
  `step0-report.md`): a `Std.TreeSet Var` or `Std.TreeMap Var _` binder fails
  when the same signature applies `++` to it. Writing the comparator out, or
  using the `Types.lean` abbreviations, avoids it.
- **The mutant check was a scratch file** and is not part of the build.
