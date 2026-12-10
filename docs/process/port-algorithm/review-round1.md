Reviewed commit: afd5430

# Review round 1: port of `Util` (branch `port/algorithm`)

**Verdict: approve.** No must-fix and no should-fix findings. Two nits, neither
of which needs a change before the proof branches start.

I found no input on which the Lean and the Haskell disagree, other than the
division by zero the plan already accepts. The two were run side by side on
100,253 `simplifySystem` inputs and 5,000 random cases of the other functions,
and the outputs are byte-identical.

Scope reviewed: `git diff spec-review...HEAD` for `Linear/Simplex/Types.lean`,
`Linear/Simplex/Util.lean`, `Test/Support.lean`, `Test/Util.lean`, `Test.lean`,
`Linear.lean`, `lakefile.toml`. The two `TwoPhase` placeholders were ignored.
Haskell side: `hs-fix` at `4acd749`, whose `src` is identical to `7e29aee`.

## Findings

### 1. nit: the two `alter` bodies use anonymous matchers, which `rw` cannot restate

- **Location:** `Linear/Simplex/Util.lean:22-24` (`insertWith`) and `:202-203`
  (`combineVarLitMapSums`). Both bodies are fixed verbatim by the plan, so this
  is not the implementor's choice.
- **Evidence:** `fun | none => some new | some old => some (f new old)`
  elaborates to an auxiliary constant (`insertWith.match_1`,
  `combineVarLitMapSums.match_1`; printed in `review-scratch/Prove.lean`). A
  lemma that writes the same lambda gets its own matcher, so the two terms are
  definitionally but not syntactically equal. In `Prove.lean`,
  `rw [getElem?_foldl_alter ...]` fails against the unfolded
  `combineVarLitMapSums` (checked with `fail_if_success`), while
  `exact`/`refine (...).trans ?_` succeeds. For comparison I wrote the same two
  functions with `Option.elim` (`insertWith'`, `combine'` in `Prove.lean`):
  they are provably the same functions, the `rw` fires, `mem_insertWith'` drops
  from four lines to two, and `getElem?_insertWith'_self` is a bare `simp`.
- **Cost as written:** small. Every lemma I tried still went through; the price
  is one `cases m[k]? <;> rfl` per lemma and knowing to use `exact` rather than
  `rw`.
- **Expected:** no change on this branch. The first proof file should prove
  the access lemmas for these two functions once and never unfold them again;
  the ones in `review-scratch/Prove.lean` (`getElem?_insertWith_self`,
  `getElem?_insertWith_of_ne`, `mem_insertWith`,
  `getElem?_combineVarLitMapSums`) compile and can be lifted. Switching the
  bodies to `Option.elim` is the alternative, but it is a plan amendment, not a
  fix the implementor can make alone.

### 2. nit: the docstring of `tableauInDictionaryForm` does not record the zero-coefficient departure

- **Location:** `Linear/Simplex/Util.lean:191-193`.
- **Evidence:** on the tableau `{1: row {1: 0, 2: 1} = 3}` the Haskell prints
  `fromList [(1,DictValue {varMapSum = fromList [(2,*** Exception: Ratio has
  zero denominator` (`review-scratch/divzero.ghci`) and the Lean returns
  `{1: {2: 0} + 0}` (`#eval` in `review-scratch/Probe.lean`). The plan accepts
  this, and `report.md` lists it, but the definition that later proofs are
  written against says only that a missing coefficient is read as 1.
- **Expected:** one sentence in the docstring saying that a basic coefficient
  of 0 gives zeros here where the Haskell throws. Optional.

## 1. Fidelity

### Method

- **Reading.** Each Lean definition against its Haskell original, line by line
  (table below).
- **Running both.** `review-scratch/diff.ghci` (Haskell) and
  `review-scratch/Diff.lean` (Lean) print one line per case, input and output,
  in one canonical format. Both outputs are 105,260 lines with the same
  SHA-256 (`review-scratch/diff-result.txt`).

| Section | Cases | Inputs |
|---|---|---|
| E1 | 9,841 | every list of length 0 to 8 over the three relations at one key |
| E2 | 55,987 | every list of length 0 to 6 over three relations and two keys, `({1:1}, 5)` and `({1:1, 2:0}, 5)` |
| E3 | 14,425 | every list of length 0 to 3 over three relations and eight keys (four left-hand sides, including `∅` and an explicit zero, by two right-hand sides) |
| R | 20,000 | pseudo-random systems of length 0 to 12 over 1 to 5 keys, with fractional and negative data; 15,814 of them are actually reduced |
| O | 5,000 | pseudo-random cases of `combineVarLitMapSums`, `foldVarLitMap`, `insertWith (-)`, `withoutKeys`, `restrictKeys`, `keysSet`, `unions`, `tableauInDictionaryForm`, `minimumBy` with the `ratioTest` order, `mapAccumL` |
| S | 1 | `signum` on six values |

E1 covers every arrangement of first kind, other kind and repeats up to eight
constraints of one key, which is every branch of `emitted`, `firstOccurrence`
and `repeatsFirstKind` and the cap in `mergeRelationSummary`. E2 and E3 cover
interleaved keys, so the position at which each survivor is emitted.

Not covered by running: negative variable ids (not representable, see below),
a zero basic coefficient (the Haskell throws), and `mapAccumLM` (no Haskell
counterpart in the library).

### Line by line

| Definition | Result |
|---|---|
| `isMax` | identical |
| `constraintKey` | list of `lhs.toList` and `rhs`, as the plan fixes; same grouping (see difference 4) |
| `constraintKind`, `singleRelationSummary` | identical |
| `mergeRelationSummary` | identical, `new older` order kept, cap `min 2 (older + 1)` kept |
| `simplifySystem.summaries` | `foldl` of `insertWith mergeRelationSummary key single acc`, which is the definition of `M.fromListWith`; `f new old` order kept |
| `simplifySystem.emitAtKey` | identical: `getD key default` for both `findWithDefault`s, the same default summary, `insert key (seenFirstKind + 1)` only when the kind is the first kind |
| `simplifySystem.emitted` | identical, guards in the same order |
| `simplifySystem.firstOccurrence` | identical condition; builds `.eq constraint.lhs constraint.rhs` (difference 5) |
| `simplifySystem.repeatsFirstKind` | identical, three conjuncts in the same order |
| `simplifySystem` | `(mapAccumL (emitAtKey summaries) ∅ constraints).2.flatten`, identical |
| `tableauInDictionaryForm` | identical: `getD 1` on the lookup, `erase` then `map`, `(-c) / coeff`, `rhs / coeff` |
| `combineVarLitMapSums` | plan body; for a shared key it computes `a's value + b's value`, the same operand order as `M.unionWith (+) a b` |
| `foldVarLitMap` | plan body; `M.unionsWith` is the same left fold from the empty map |
| `insertWith`, `withoutKeys`, `restrictKeys`, `minimumBy` | plan bodies, verbatim |
| `keysSet`, `unions`, `signum`, `mapAccumL`, `mapAccumLM` | implementor's bodies; correct, left to right |

### Every behaviour difference found

None of these is a finding; 1, 2 and 4 are fixed by the plan.

1. **Variable ids are `Nat`.** The Haskell accepts negative `Int` ids; the
   Lean cannot represent them. Plan rule 2.
2. **Division by zero** in `tableauInDictionaryForm`: the Haskell throws when
   the offending entry is forced, the Lean returns 0. Accepted departure;
   see finding 2.
3. **Counters are `Nat`** (`firstKindCount`, the `seen` counts), `Int` in the
   Haskell. They are only incremented, capped at 2 and compared with 0, 1 and
   2, so nothing is observable.
4. **`ConstraintKey` holds the ascending list, not the map.** `Data.Map`'s
   `Eq` and `Ord` are both defined on the ascending list, so equality of keys
   and their order are the same. The order is never visible in the output
   anyway; only key equality is.
5. **`firstOccurrence` takes the map from the constraint**, not from the key.
   Same value.
6. **Strictness.** The Lean is strict. The only place this shows is
   difference 2.
7. **`minimumBy`** takes an explicit `lt` and returns an `Option`; Haskell
   `minimum` is partial and uses `Ord`. They agree on every non-empty list
   tried (4,282 random lists with many ties on the ratio).
8. **`emitAtKey` takes the summaries map as a parameter.** The Haskell helper
   captures it. Same computation.
9. **`mapAccumLM`, `SolverError`, the three scoped `Ord` instances** have no
   Haskell counterpart; the logging helpers are not ported (rule 11).
10. **Derived instances:** `RelationKind` derives `DecidableEq` and `Repr`,
    `RelationSummary` and `SolverError` derive `Repr`. The plan's
    `SolverError` block has no `deriving`; this is disclosed in
    `step0-report.md` and harmless.

## 2. Plan conformance

Conforms. Checked:

- **Rule 1.** Same names and argument order. The five `where` helpers are
  public, in namespace `simplifySystem`, declared before the parent, with the
  captured value as the leading parameter.
- **Rule 2.** `abbrev Var := Nat`. `Spec.lean` is untouched in the diff.
- **Rules 4 and 9.** `SolverError` as specified. No `Id.run`, `for`, mutable
  variables, `unless`, `try` or early `return`; `mapAccumLM` uses only
  `let ←` and `pure`.
- **Rule 7 and the fixed bodies.** `insertWith`, `combineVarLitMapSums`,
  `foldVarLitMap`, `withoutKeys`, `restrictKeys` and `minimumBy` match the
  plan character for character. `Util.lean` imports `Std.Data.TreeSet`.
- **Rule 8.** Zeros are kept everywhere the Haskell keeps them (guards
  `util-simplify-18`, `util-combine-6`, `util-tableau-3`; sections E2, E3 and
  O of the comparison).
- **Scoped instances.** The three instances are `scoped` and as written in the
  plan; both `inferInstance` examples are present. Outside the namespace
  `Ord Rat` is not found (`Probe.lean`). Core 4.36 has no `Ord` on pairs
  either, so the pair instance is needed and does not duplicate one.
- **Step 0 contents.** `Test/Support.lean` derives `BEq` for all eleven types
  of `Types.lean`, `SolverError`, `Except` and `RelationSummary`; `Linear.lean`
  and `Test.lean` import both implementors' modules; `Test` is a library
  outside `defaultTargets`.
- **Banned words.** `grep -rnwF` for each of the eleven words over `Linear/`,
  `Linear.lean`, `Test/`, `Test.lean`: no hits.
- **Build.** `lake build --no-build Linear Test` reports all targets up to
  date, and running `lean` on each of the six reviewed files prints nothing
  (no errors, no warnings). I did not delete `.lake/build` and rebuild, because
  the brief makes the worktree read-only; the orchestrator's clean rebuild is
  still the authoritative check.

## 3. Tests

The 77 guards assert what they claim.

- **Count and labels.** 77 `#guard`s; their 77 labels match the 77 labelled
  blocks of `step0.out` and `util.out` one to one (checked by script).
- **Provenance.** Both ghci scripts were rerun from `hs-fix`; the output
  equals the committed `.out` files exactly. I compared all 77 guards with
  their blocks by reading, input against the script and expected value against
  the output: all match.
- **`UtilSpec` coverage.** All 12 `simplifySystem` unit cases, the 4 `isMax`
  cases, both `tableauInDictionaryForm` cases, the `combineVarLitMapSums`
  cases and the 4 `foldVarLitMap` cases are present with the inputs of the
  spec, and the cited line numbers are right.
- **Plan coverage.** Every item under "A's coverage" is there, including
  `M.insertWith (-)`, a non-commutative `mapAccumL` step, and `minimumBy` with
  a tie.
- **Teeth.** `review-scratch/mutants.py` shadows one library function at a
  time with a wrong variant and reruns the unchanged text of `Test/Util.lean`
  (`review-scratch/mutants.out`). Both controls pass, and 28 of 29 mutants
  fail at least one guard. This also confirms that the derived `BEq` and
  `Std.TreeMap`'s `BEq` tell values apart.
- **The surviving mutant is equivalent.** Dropping `firstKindCount > 1` from
  `repeatsFirstKind` changes no result: that conjunct is only reached when
  `seenFirstKind == 1` on a constraint of the first kind, so this constraint
  is the second of that kind and the summary's count is already 2. The Haskell
  has the same structure, so the conjunct is redundant there too. No
  `simplifySystem` guard can therefore pin it, and a direct guard on the
  helper has no Haskell value to compare against. Proof authors should expect
  `firstKindCount` to be redundant.

Gaps, none of which needs action on this branch:

- The five `simplifySystem.*` helpers have no direct guard (they are
  `where`-bound in the Haskell). I checked them by reading and through the
  enumeration.
- The QuickCheck properties of `UtilSpec` are not ported, as `report.md` says.
  The comparison in `review-scratch` covers the same ground for this review;
  the orchestrator may want to keep `diff.ghci` and `Diff.lean` as a
  rerunnable check, since they need about 40 seconds for the Haskell and 5 for
  the Lean.

## 4. Provability

I found nothing that makes proofs needlessly hard beyond finding 1. All of the
following compile with no `sorry` (`#print axioms` shows only `propext`,
`Classical.choice`, `Quot.sound`). They are in `review-scratch/Prove.lean`
unless marked (P) for `review-scratch/Probe.lean`.

| Function | Lemma | What happened |
|---|---|---|
| `insertWith` | `(insertWith f k v m)[k]?` is `some` of `v` or `f v old` | 2 lines: `simp only [insertWith, getElem?_alter_self]`, then `cases m[k]? <;> rfl` |
| `insertWith` | lookup at another key is unchanged | 1 line |
| `insertWith` | `k' ∈ insertWith f k v m ↔ cmp k k' = .eq ∨ k' ∈ m` | 4 lines |
| `withoutKeys` | `(withoutKeys m ks)[k]? = if k ∈ ks then none else m[k]?` | 2 lines; needs `TransCmp` and `LawfulEqCmp`, both available for `Var` |
| `withoutKeys` | `k ∈ withoutKeys m ks ↔ k ∈ m ∧ k ∉ ks` | 2 lines from the previous one |
| `mapAccumL` | both equations, also in projection form | `rfl` |
| `mapAccumL` | output length; `mapAccumL` over `xs ++ ys` | induction, each case `simp [mapAccumL, ih]`; the destructuring `let` causes no trouble |
| `mapAccumL` | every output element is `(f s' x).2` for some `x ∈ xs` | 8 lines |
| `combineVarLitMapSums` | pointwise value: `a`'s, `b`'s, or their sum | about 45 lines. `Std` has no lemma for a `foldl` of `alter`, so it goes through `foldl_eq_foldl_toList`, an induction over a list with distinct keys, and the two `find?_toList` lemmas. Everything needed exists. This is where finding 1 showed up. |
| `simplifySystem` | every output is an input constraint or the `eq` of an input's two sides | 15 lines; the `if` chain in `emitted` splits cleanly |
| `simplifySystem.summaries` (P) | its keys are exactly the keys of the constraints | 12 lines once `mem_insertWith` exists |
| `keysSet` (P) | `k ∈ keysSet m ↔ k ∈ m` | `simp [keysSet]`, as `step0-report.md` claims |
| `unions` (P) | `k ∈ unions ss ↔ ∃ s ∈ ss, k ∈ s` | 10 lines |
| `tableauInDictionaryForm` (P) | lookup is `t[k]?.map` of the row formula | 1 line |
| `signum`, `minimumBy` (P) | `signum q = 0 ↔ q = 0`; the minimum is a member of the list | short |
| `constraintKey` (P) | equal keys give equal `evalLinear` and equal `rhs` | 2 lines. The list key fits `Spec.lean`, where `evalLinear` is a fold and so only sees `toList`. |

Two things proof authors should know. Both are consequences of the plan, not
defects of the port.

- **A proof file has to open `Linear.Simplex`** (or sit inside it) to write
  the type `Std.TreeMap ConstraintKey _`: without the scoped instances the
  comparator cannot be synthesised. Lemmas about a map that already has that
  type work from anywhere; `simp` finds `TransCmp` for it (`Probe.lean`).
- **The elaboration trap in `step0-report.md` is real.** A binder
  `List (TreeSet Var)` fails when the same statement applies `++` to it, and
  `TreeSet Var compare` avoids it. Reproduced in `Probe.lean`, which is why
  that file prints two expected errors (lines 34 and 59).

## Reviewer's files

All under `docs/process/port-algorithm/review-scratch/`; nothing tracked was
edited, no git writes were made, and `hs-fix` has no changes.

| File | Purpose |
|---|---|
| `diff.ghci`, `Diff.lean`, `diff-result.txt` | the side-by-side comparison and its result |
| `divzero.ghci` | the Haskell side of the division-by-zero departure |
| `mutants.py`, `mutants.out` | the mutation check of the guards |
| `Prove.lean` | lemmas for `insertWith`, `withoutKeys`, `mapAccumL`, `combineVarLitMapSums`, `simplifySystem`, and the `Option.elim` comparison |
| `Probe.lean` | scoped-instance probes, the report's claims, the remaining lemmas |
