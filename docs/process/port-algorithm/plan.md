# Plan: port the algorithm to Lean (revision 3, agreed in plan review round 2)

Two stacked branches in `simplex-method-lean`:

- `port/algorithm` (implementor A): shared foundations, `Util.lean`, its tests.
- `port/two-phase` (implementor B), stacked on A's step 0 commit and rebased
  onto A's final commit by the orchestrator: `Solver/TwoPhase.lean`, its tests.

Each implementor has its own worktree. Files are disjoint (table below).

## Intention

Translate the Haskell solver into Lean 4, function for function, with no
proofs. After these branches the Lean code computes the same answers as the
Haskell, down to the ids of slack, artificial and objective variables, and
compile-time tests show it. Proofs come later and will be written against
exactly this code, so it should be boring: structural recursion and folds.

**Source of truth: Haskell commit `7e29aee`**, checked out at
`/Users/junaid/Documents/personal/git/simplex-worktrees/hs-fix`. (It still has
`type Var = Int`; nothing in the solver subtracts or negates ids, so porting to
`Nat` is safe. When the Haskell `Natural` branch lands, the orchestrator
confirms its `src` diff against `7e29aee` is confined to the type of `Var`.
Test-only commits may be added on top of `7e29aee`; they do not change `src`.)
Line numbers below are for `src/Linear/Simplex/Solver/TwoPhase.hs` there.

## Rules of translation

1. **Same names, same structure.** Every top-level Haskell function gets a
   Lean function of the same name in the corresponding module, same argument
   order. `where`-bound helpers become **public** top-level definitions in a
   namespace named after the parent (`runPhaseOne.systemInStandardForm`,
   `simplexPivot.ratioTest`, `pivot.substitute`), declared before the parent,
   because proofs in other files must name them (`private` definitions are
   not visible across files). Variables a Haskell helper captures become
   explicit leading parameters, in the order the Haskell binds them. A helper
   that does not itself `error` stays pure: in `pivot`, `pivotEnteringRow`,
   `substitute` and `updatedRows` are pure and `pivot` is two lookups around
   them.
2. **`Var` is `Nat`.** `Types.lean` changes `abbrev Var := Int` to `Nat`.
   `Spec.lean` is frozen: no agent edits it.
3. **Logging is dropped.** A function in `MonadLogger m => m a` becomes a
   function in `Except SolverError a` when it can fail (rule 4), otherwise a
   pure function. `simplexPivot`'s `pivotNumber` is log-only and is dropped.
4. **`error` becomes `throw`.** Every Haskell `error` call becomes
   `throw (.impossible "<static text>")`, and the enclosing function returns
   `Except SolverError _`. The message is the static text of the Haskell
   message; interpolated values are dropped. No `panic!`, no fallback value.
   ```lean
   inductive SolverError where
     | outOfFuel
     | impossible (message : String)
   ```
   Why `throw` and not a fallback: `Spec.Sound` only speaks about answers
   given, and a thrown error becomes "no answer" (rule 10). A fallback value
   would flow into an answer that `Sound` says must be true, so every such
   branch would need an unreachability proof before soundness. Do not
   "simplify" this later.

   **Laziness.** A `where` binding that can throw is bound with `←` inside
   the branch that uses it, never above a branch that does not.
   `removeArtificialBasics` runs only in the `row.constant == 0` branch of
   `runPhaseOne` (line 172); in the infeasible branch some artificial basic is
   nonzero and it would throw where the Haskell returns `Nothing`. The other
   throwing bindings (`systemWithArtificialVars`, `row`, `objectiveRow`,
   `dictEntertingRow`, the fold of `removeBasic`) are forced on every
   returning path, so strict evaluation is equivalent there.
5. **Guarded partial functions are fused with their guard.**
   `if null xs then d else maximum xs` becomes `xs.max?.getD d`;
   `case ratios of [] -> Nothing; _ -> Just (snd (minimum ratios))` becomes a
   `match` on the `Option` from `minimumBy`. No fallback and no throw is
   added for these.
6. **Fuel.** `simplexPivot` matches on fuel first:
   `| 0, _, _ => throw .outOfFuel | fuel + 1, objectiveVar, dictionary => ...`,
   recursing on `fuel`. So n pivots need fuel n + 1, an already-optimal
   dictionary needs fuel 1, and more fuel never changes an `ok` result. Every
   function that reaches `simplexPivot` takes `fuel : Nat` as its first
   argument and passes it down unchanged (each `simplexPivot` call gets the
   full amount). No `partial`, no `termination_by`/`decreasing_by` with
   `sorry`.
7. **Maps.** `Data.Map` is `Std.TreeMap`, `Data.Set` is `Std.TreeSet`, default
   `compare`. The translation preserves every order the Haskell depends on:
   `foldr` vs `foldl`, `M.foldrWithKey`, `M.lookupMin`, `minimum` on
   `(ratio, var)` pairs (lexicographic, first minimum wins), `mapAccumL` left
   to right, `M.fromList` (last wins), `M.fromListWith f` (`f new old`),
   `M.unionWith`, `M.insertWith f k new` (`f new old`).
   The stand-ins are fixed in "Shared definitions" below. They avoid
   `mergeWith`, `eraseMany` and `minEntry?`, which have almost no lemmas in
   Lean 4.36's `Std`, in favour of `alter`, `filter`, `foldl` and `minKey?`,
   which are well covered. Do not substitute "simpler" `Std` functions.
8. **Zero coefficients are data.** The Haskell keeps explicit zero
   coefficients and several behaviours depend on which keys exist. Do not
   normalise zeros away anywhere the Haskell does not.
9. **Plain control flow.** No `Id.run do`, no mutable variables, no `for`. In
   `Except` code: `match` and `if ... then ... else` with every branch ending
   in a value, and `let x ← e` for sequencing. No `unless`/`when`, no `if`
   without `else` followed by further statements, no early `return`, no
   `try`/`catch`. Monadic folds are `List.foldlM` and `List.mapM` (and
   `mapAccumLM` below).
10. **Meeting the spec.** `TwoPhase.lean` ends with
    ```lean
    def solve (fuel : Nat) : Solver := fun domainMap objs constraints =>
      (twoPhaseSimplex fuel domainMap objs constraints).toOption
    ```
11. **Not ported:** `Prettify` and the logging helpers (`logMsg`, `showT`,
    `runTimestampedStdoutLoggingT`). Everything else is, including the
    test-only wrappers `applyTransforms`/`applyTransform`.

### Known departures from the Haskell (accepted)

- **Division by zero.** `Rational` division by zero throws in Haskell and is 0
  in Lean. `/` stays Lean's total division and `tableauInDictionaryForm`
  stays pure. Not reachable from `twoPhaseSimplex` (slack and artificial
  coefficients are ±1; line 224 filters `/= 0`; line 824 requires
  `coeff < 0`), but `pivot` and `tableauInDictionaryForm` are exported. No
  test may use an input on which the Haskell run throws.
- **Zero objectives.** With no objectives the Haskell returns a result whose
  `dict` thunk is never forced, so an "impossible" state would surface only
  when the caller reads it; Lean throws up front.
- **Error messages** drop interpolated values (rule 4).

## Shared definitions (step 0, implementor A)

All in `Linear/Simplex/Util.lean`, namespace `Linear.Simplex`, with exactly
these definitions where a body is given:

```lean
-- M.insertWith: f new old
def insertWith {α β} {cmp : α → α → Ordering} (f : β → β → β) (k : α) (new : β)
    (m : Std.TreeMap α β cmp) : Std.TreeMap α β cmp :=
  m.alter k (fun | none => some new | some old => some (f new old))

-- M.unionWith (+)
def combineVarLitMapSums (a b : VarLitMapSum) : VarLitMapSum :=
  b.foldl (fun acc k v => acc.alter k (fun | none => some v | some old => some (old + v))) a

-- M.unionsWith (+)
def foldVarLitMap (ms : List VarLitMap) : VarLitMap := ms.foldl combineVarLitMapSums ∅

-- M.withoutKeys / M.restrictKeys
def withoutKeys  (m : Std.TreeMap α β cmp) (ks : Std.TreeSet α cmp) := m.filter (fun k _ => !ks.contains k)
def restrictKeys (m : Std.TreeMap α β cmp) (ks : Std.TreeSet α cmp) := m.filter (fun k _ => ks.contains k)

def keysSet (m : Std.TreeMap Var β) : Std.TreeSet Var                 -- M.keysSet
def unions (ss : List (Std.TreeSet Var)) : Std.TreeSet Var            -- Set.unions
def signum (q : SimplexNum) : SimplexNum                              -- Prelude signum: -1, 0 or 1
-- minimum; none on []; first minimum wins
def minimumBy (lt : α → α → Bool) : List α → Option α
  | [] => none
  | x :: xs => some (xs.foldl (fun best y => if lt y best then y else best) x)
def mapAccumL (f : σ → α → σ × β) (s : σ) (xs : List α) : σ × List β
def mapAccumLM [Monad m] (f : σ → α → m (σ × β)) (s : σ) (xs : List α) : m (σ × List β)
def isMax : ObjectiveFunction → Bool
def simplifySystem (constraints : List PolyConstraint) : List PolyConstraint
def tableauInDictionaryForm (t : Tableau) : Dict
```

`Util.lean` imports `Std.Data.TreeSet` as well as `Std.Data.TreeMap`.

**Step 0 is all of `Util.lean`'s library code**: the definitions above, the
three scoped `Ord` instances, `simplifySystem` with its helper types and
functions (next section), and `tableauInDictionaryForm`. B's `runPhaseOne`
calls both, so B cannot build or test without them. Step 0 also includes two
`#guard`s in `Test/Util.lean`, the `[LEQ l r, GEQ l r, LEQ l r]` corner and
one `tableauInDictionaryForm` case; the rest of A's tests follow after step 0.

`M.lookupMin (M.filter p m)` is `(m.filter p).minKey?` at both call sites
(224, 764); both discard the value. `ratioTest` calls `minimumBy` with
`fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)`.

Step 0 also contains: the `Types.lean` edit (`Var := Nat`, `SolverError`);
`Test/Support.lean` with `deriving instance BEq` for the types in
`Types.lean`, for `SolverError` and for `Except` (core has no
`BEq (Except ε α)` and every solver result is an `Except`)
(`TreeMap` has an extensional `BEq`, so deriving works and maps built in
different insertion orders compare equal) and a map-literal helper, since
`TreeMap.ofList [(3, 1)]` against an expected `TreeMap Nat Rat` otherwise
elaborates the literals as `Nat`; `Linear.lean`, `Test.lean` and
`lakefile.toml` with the import lines for **both** implementors' modules
(A creates one-line placeholders `Solver/TwoPhase.lean` and
`Test/TwoPhase.lean` that B replaces); a `Test` library built by
`lake build Test`, not in the default target.

A finishes step 0, writes `step0-report.md`, and the orchestrator commits it.
B starts from that commit. A keeps everything building after step 0.

The two signatures where the port meets the proofs and the spec:

```lean
def pivot : Var → Var → Dict → Except SolverError Dict
def twoPhaseSimplex (fuel : Nat) (domainMap : VarDomainMap) (objFunctions : List ObjectiveFunction)
    (constraints : List PolyConstraint) : Except SolverError SimplexResult
```

## `simplifySystem` (implementor A)

`ConstraintKey := List (Var × SimplexNum) × SimplexNum`, with
`constraintKey c = (c.lhs.toList, c.rhs)`. Keep the Haskell structure
(`mapAccumL emitAtKey`, a `fromListWith` fold via `insertWith`,
`findWithDefault`). The key order needs

```lean
instance : Ord Rat := ⟨fun a b => compareOfLessAndEq a b⟩
instance : Ord (Var × SimplexNum) := lexOrd
instance : Ord ConstraintKey := lexOrd
```

declared as `scoped instance` inside `namespace Linear.Simplex`, so a user who
has not opened the namespace gets no `Ord Rat` from this library (someone who
writes `open Linear.Simplex` does; accepted). The reviewer checked that
`TransCmp` and `LawfulEqCmp` still resolve by instance search with `scoped`
(`scratch/Round2Probe.lean`). Include the two `inferInstance` examples.

## Files and ownership

| File | Owner |
|---|---|
| `Linear/Simplex/Types.lean`, `Linear/Simplex/Util.lean`, `Test/Support.lean`, `Test/Util.lean`, `Linear.lean`, `Test.lean`, `lakefile.toml` | A |
| `Linear/Simplex/Solver/TwoPhase.lean`, `Test/TwoPhase.lean` | B |

B does not edit A's files; if B needs another helper, B asks through the
orchestrator.

## Tests

Compile-time checks (`#guard`) in the `Test` library. They are not proofs and
may use the compiler's evaluator.

- **Every expected value comes from running the Haskell**, not from
  reasoning. Recipe, from `hs-fix`:
  `nix develop -c cabal repl -v0 lib:simplex-method < script.ghci`. In the
  script, `EQ` clashes with `Prelude.EQ` (import the types qualified or hide
  it) and monadic functions need `runNoLoggingT`. The existing Haskell specs
  mostly check single fields, so whole results must come from fresh runs.
- **Provenance.** The ghci scripts and their raw output are kept under
  `docs/process/port-algorithm/haskell-expected/` (A) or
  `docs/process/port-two-phase/haskell-expected/` (B), one labelled block per `#guard`,
  so the orchestrator can rerun and diff.
- For `twoPhaseSimplex` the whole `SimplexResult` is compared, feasible system
  included.
- **A's coverage.** `simplifySystem` on the `UtilSpec.hs` cases, including the
  `[LEQ l r, GEQ l r, LEQ l r]` corner; `tableauInDictionaryForm`; every
  stand-in helper against Haskell output, with a non-commutative function
  where one is taken (`M.insertWith (-)`, `mapAccumL` with a non-trivial
  accumulator), `withoutKeys`, `restrictKeys`, `keysSet`, `unions`, `signum`
  on negative, zero and positive, `minimumBy` with a tie.
- **B's coverage.** At least one case from each group in `TwoPhaseSpec.hs`:
  the Bland cycling LP; the three `removeArtificialBasics` cases (186, 212,
  238: delete-row branch, pivot-out branch, negative pivot coefficient); each
  "Linear and Integer Programming Made Easy" case; the two-phase cases;
  infeasible systems; unbounded objectives; constant constraints including
  the id-collision regression; zero objectives; multiple objectives; an
  objective over a variable basic after phase one; each transform (`Shift`,
  `Split`, `Fix`, `AddUpperBound`) and combinations; empty constraint
  systems; fractional data; an explicit zero coefficient in a non-constant
  constraint and in an objective (see line 917 of the spec); one LEQ/GEQ
  reduction case (619); `findFeasibleSolutionReserving` with a non-empty
  reserved set; a `preprocess` case with three unbounded variables (pins the
  `foldr` direction of fresh ids). Around 45 whole-result cases is the
  target. Plus at least one `#guard` for every exported function:
  `pivot`, `preprocess`, `postprocess`, `getTransform`, `generateTransform`,
  `collectAllVars`, `computeObjective`, `shiftVarInMap`, `splitVarInMap`,
  `applyTransforms`, `applyTransform`, `applyTransformToObjective`,
  `applyTransformToConstraints`, `applyShiftToObjective`,
  `applyShiftToConstraint`, `applySplitToObjective`, `applySplitToConstraint`,
  `unapplyTransformsToVarMap`, `unapplyTransformToVarMap`,
  `findFeasibleSolution`, `optimizeFeasibleSystem`.
- **Fuel.** For one LP, take k from the Haskell: under a stdout logger
  `simplexPivot` prints one Info line per pivot and ends with "pivot k: no
  positive objective coefficient left". Fuel k succeeds and fuel k - 1 gives
  `.outOfFuel`. Other tests use
  fuel 1000.

## Out of scope

Proofs, performance, pretty-printing, an executable, `Spec.lean`, Mathlib.

## Verification

From each worktree: `nix develop -c lake build` and
`nix develop -c lake build Test`, no errors, no warnings, and none of
`sorry`, `partial`, `unsafe`, `panic!`, `axiom`, `mergeWith`, `eraseMany`,
`minEntry?`, `Id.run`, `unless`, `try` in the library sources (whole-word
`grep -nw`; the report lists any remaining hit, such as a word in a comment,
with the reason). The
orchestrator reruns all of these and reruns a sample of the ghci scripts.

## Report

Each implementor writes `docs/process/port-algorithm/report.md` (A) or
`docs/process/port-two-phase/report.md` (B): what was
translated, every departure from the Haskell and why, every helper
introduced, the commands run with real results (build last), open concerns.
No git writes; the orchestrator commits.
