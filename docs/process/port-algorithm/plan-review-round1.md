# Plan review, round 1

**Verdict: changes needed.**

The overall design holds: `error` -> `throw` in `Except`, fuel as a first
argument, `Std.TreeMap`/`TreeSet`, expected values taken from the Haskell. I
would not change any of those. But the plan as written leaves two implementors
to make about a dozen decisions on their own, several of which change
behaviour or decide whether the later proofs are possible, and it assumes
some `Std` API that Lean 4.36 does not have. Points 1 to 6 need a change to the
plan before work starts; 7 to 13 are smaller.

Evidence lives in `docs/process/port-algorithm/scratch/` (called `scratch/`
below). Lean probes run with `nix develop -c lake env lean <file>` from the
worktree root. Haskell line numbers are for
`hs-fix/src/Linear/Simplex/Solver/TwoPhase.hs` unless another file is named.

What I checked and found correct, so it needs no point: the `f new old`
argument order of `M.insertWith`/`M.fromListWith`; that `Data.Map`'s `Eq` and
`Ord` compare ascending lists; that the key order in `simplifySystem` is not
observable; that `pivotNumber` is log-only; the list of functions that reach
`simplexPivot`; that `TreeMap.ofList` is last-wins, `foldr` takes
`key value acc`, `filter`/`map` take the key, and `TreeSet` has `max?`, `∪`,
`ofList` (`scratch/ApiProbe2.lean`).

---

## 1. Rule 4 does not say where a throwing `where` binding runs, and one placement breaks every infeasible two-phase system

**Evidence.** `removeArtificialBasics phase1Dict` (line 181) sits lazily in a
record field and is only reached in the `row.constant == 0` branch (line 172).
It throws when an artificial basic has a nonzero constant (line 222). In the
other branch (`row.constant < 0`, lines 186 to 198) the system is infeasible,
which means some artificial basic *is* nonzero. An implementor who binds
`let cleaned ← removeArtificialBasics phase1Dict` before the `if`, which is
the natural shape for a strict `Except` translation of a `where` block, turns
every infeasible phase-one result into `.impossible "removeArtificialBasics:
..."` where the Haskell returns `Nothing`.

I walked the other throwing bindings in `runPhaseOne`, `simplexPivot` and
`pivot`. All are forced on every path that returns, so a strict throw is
equivalent there:

- `systemWithArtificialVars` (errors at 313 and 321): `null artificialVars`
  (136) walks `builtRows` to the first `Just`; the rest are forced by
  `M.fromList` when `simplexPivot` reads the dictionary, or by the `null`
  itself when there is no artificial.
- `row` (168 to 171) is forced by `row.constant == 0` on the next line.
- `objectiveRow` in `simplexPivot` (803 to 806) is forced by the first `case`.
- `dictEntertingRow` in `pivot` (884 to 887) is forced by the outer `case`.
- `foldl removeBasic` (216) is a lazy fold, but each step forces the previous
  dictionary, so `List.foldlM` throws on the same input and at the same step.

One difference remains and is harmless: with zero objectives the Haskell
returns a `SimplexResult` whose `dict` thunk is never forced, so an
"impossible" state would surface only when the caller reads it; Lean throws
up front. Both fail when the result is inspected.

**Change.** Add to rule 4: "A `where` binding that can throw is bound with
`←` inside the branch that uses it, never above a branch that does not.
`removeArtificialBasics` runs only in the `row.constant == 0` branch of
`runPhaseOne`." Also record the zero-objectives difference as an accepted
departure.

## 2. Haskell failures that are not `error` calls are not covered

**Evidence.**

- `Rational` division by zero throws in Haskell and returns `0` in Lean.
  `scratch/haskell-probe.out` sections 1 to 3: `1 / 0`,
  `pivot 1 2 d` with a zero entering coefficient, and
  `tableauInDictionaryForm` with a zero basic coefficient all give
  `Ratio has zero denominator`. `scratch/ApiProbe.lean` line 15:
  `(1 : Rat) / 0` evaluates to `0`. Rule 4 says "no silent fallback value",
  and this is one. Divisions are at 820 and 855, and `Util.hs` 169 and 171.
  None is reachable from `twoPhaseSimplex` with a zero divisor (slack and
  artificial coefficients are ±1; 224 filters `/= 0`; 824 requires
  `coeff < 0`), but `pivot` and `tableauInDictionaryForm` are exported.
- `maximum` (244, 250), `minimum` (817) and `Set.findMax` (531) are partial
  and guarded by a separate `null` test. Lean has `List.max?`/`TreeSet.max?`
  returning `Option`, so each implementor must invent something for the
  `none` case.

**Change.** Add a rule: "Guarded partial functions are fused with their guard:
`if null xs then d else maximum xs` becomes `xs.max?.getD d`, and
`case ratios of [] -> Nothing; _ -> Just (snd (minimum ratios))` becomes a
`match` on the `Option` from the minimum helper (point 3). No fallback is
needed and no throw is added." For division, pick one and write it down. My
recommendation: keep `/` as Lean's total division and keep the agreed pure
signature of `tableauInDictionaryForm`, list it under "known departures" (the
Haskell throws, Lean yields zeros, unreachable from `twoPhaseSimplex`), and
forbid test inputs on which the Haskell run throws. The proofs will carry
`coeff ≠ 0` as a hypothesis anyway.

## 3. `Std` in 4.36 lacks several things the plan assumes, and the signature list is short by five

**Evidence** (`scratch/ApiProbe.lean`, `scratch/ApiProbe2.lean`,
`scratch/OrdProbe.lean`):

| Assumed | Reality in 4.36 |
|---|---|
| `Ord Rat` | **Missing.** `LT`, `LE`, `Min`, `Max`, `DecidableEq` and decidable `<`/`≤` exist. |
| ordering on pairs | **Missing as instances**: no `Ord`, `LT` or `Min` on `α × β`. `lexOrd` exists as a plain `def`. So `minimum` on `(ratio, var)` (817) has no direct equivalent; `List.min?` needs `Min`. |
| `signum` on `Rat` (318) | **Missing**: no `Rat.sign`. |
| `List.mapAccumL` | **Missing** (the plan already makes it a helper). |
| `M.keysSet` (464, 545, 546), `Set.unions` (464, 544) | **Missing**, and not in the signature list. |
| `withoutKeys`, `restrictKeys`, `insertWith`, `unionWith` | Missing, already planned as helpers. |
| min entry, filter, map, folds, alter, erase, merge | Present: `minEntry?`/`minKey?`, `filter`, `map`, `foldl`/`foldr`, `alter`, `erase`, `mergeWith` (but see point 4). |

A second gap comes from rule 4 itself: `toTableauRow` contains two `error`
calls (313, 321), so it returns `Except`, and it is the function passed to
`mapAccumL` (304). The agreed pure
`mapAccumL (f : σ → α → σ × β)` cannot take it.

**Change.** Add to the pre-agreed signatures, all in `Util.lean`:

```lean
def mapAccumLM [Monad m] (f : σ → α → m (σ × β)) (s : σ) (xs : List α) : m (σ × List β)
def keysSet (m : Std.TreeMap Var β) : Std.TreeSet Var                  -- M.keysSet
def unions (ss : List (Std.TreeSet Var)) : Std.TreeSet Var             -- Set.unions
def signum (q : SimplexNum) : SimplexNum                               -- Prelude signum
def minimumBy (lt : α → α → Bool) (xs : List α) : Option α             -- minimum, none on []
```

`ratioTest` then calls `minimumBy` with an explicit
`fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)` (works:
`scratch/ExceptProbe.lean`, section d). Fix in the plan that ties resolve to
the *first* minimum, as Haskell's `minimum` does; here keys are distinct so
it cannot be observed, but the proofs will unfold it. Also make `insertWith`,
`withoutKeys` and `restrictKeys` generic in the key and comparator rather
than fixed to `Var`; A needs `insertWith` at the `simplifySystem` key type
for `fromListWith`.

## 4. Three `Std` functions the implementors would naturally pick have no lemmas

**Evidence.** Counting theorems in the toolchain's
`Std/Data/TreeMap/Lemmas.lean`:

- `mergeWith`: one theorem, the `Equiv` congruence. No `getElem?_mergeWith`,
  nothing about `toList`. A `combineVarLitMapSums` defined with `mergeWith`
  cannot be reasoned about without opening `Std`'s internal `Impl`. `pivot`
  calls it on every row (865).
- `eraseMany`: one theorem (`eraseMany_list`).
- `minEntry?`: four theorems, all `_eq` restatements. `minKey?` has about 140,
  including `minKey?_eq_some_iff_mem_and_forall`.

By contrast `filter`, `map`, `alter`, `insert`, `erase` and `foldl` are well
covered (`getElem?_filter`, `toList_filter`, `getElem?_map`,
`getElem?_alter`, `foldl_eq_foldl_toList`), and
`Equiv.of_forall_constGet?_eq` plus `Equiv.toList_eq` reduce everything to
lookups.

**Change.** Rule 6 says "check what `Std` provides before writing helpers",
which steers towards `mergeWith`. Replace with fixed definitions, none of
which costs fidelity:

- `insertWith f k new m := m.alter k (fun | none => some new | some old => some (f new old))`
- `combineVarLitMapSums a b := b.foldl (fun acc k v => acc.alter k (fun | none => some v | some old => some (old + v))) a`
- `foldVarLitMap ms := ms.foldl combineVarLitMapSums ∅`
- `withoutKeys m ks := m.filter (fun k _ => !ks.contains k)`,
  `restrictKeys m ks := m.filter (fun k _ => ks.contains k)`
- `M.lookupMin (M.filter p m)` becomes `(m.filter p).minKey?` at both call
  sites (224, 764); both discard the value.

## 5. `simplifySystem`: the key must be the list, and `Ord Rat` has to be written; with that, the plan's approach is cheap

**Evidence.**

- The plan says to compare keys "through `toList`" while keeping
  `(VarLitMapSum, SimplexNum)` as the key. That cannot be made lawful in the
  sense `TreeMap` lemmas need: `LawfulEqCmp` requires
  `cmp a b = .eq → a = b` (toolchain `Init/Data/Order/Ord.lean:329`), and two
  `TreeMap`s with equal `toList` are only `Equiv`, not equal (which is why
  `Std` ships a separate `ExtTreeMap`). There is also no `Ord` or
  `DecidableEq` on `TreeMap` (`scratch/ApiProbe.lean` lines 69 and 70).
- With the key type `List (Var × SimplexNum) × SimplexNum` and
  `constraintKey c = (c.lhs.toList, c.rhs)`, three instance lines are enough
  and lawfulness is found by instance search with no proof written
  (`scratch/OrdProbe.lean`: `TransCmp` and `LawfulEqCmp` both resolve, via
  `lawfulOrderOrd_compareOfLessAndEq` and `Lean.Grind.instIsLinearOrderRat`;
  a `TreeMap` lemma at that key type closes by `simp`):

  ```lean
  instance : Ord Rat := ⟨fun a b => compareOfLessAndEq a b⟩
  instance : Ord (Var × SimplexNum) := lexOrd
  instance : Ord ConstraintKey := lexOrd
  ```
- A simpler alternative also works: an association list keyed by decidable
  equality on the same list key, with no order at all.
  `scratch/SimplifyProbe.lean` is a complete port that way, same structure as
  the Haskell (`mapAccumL emitAtKey`, a `fromListWith` fold), and it passes
  the documented `[LEQ l r, GEQ l r, LEQ l r]` corner and three other cases.
  It is quadratic, and performance is out of scope.

**Change.** Fix `ConstraintKey := List (Var × SimplexNum) × SimplexNum` in the
plan. Then choose: the three instances above (closest to the Haskell; say
where the `Ord Rat` instance lives, since it is a global instance on a core
type), or the association list (no instances, proofs by list induction). I
would take the `TreeMap` version, because it keeps `Map.fromListWith` and
`Map.findWithDefault` recognisable and the lawfulness worry turned out to be
free. Drop the sentence asking A to report how lawfulness was established, or
replace it with "A includes the two `inferInstance` examples".

## 6. Rule 1's "private top-level definitions" cannot be named by the proof files

**Evidence.** `scratch/modprobe/ModProbe/Proofs.lean`: a `private def` in an
imported module is `Unknown identifier` from another file, while a `where`
helper is reachable as `outer.inner`. The plan wants helpers top-level
precisely so that proofs can refer to them, and the proofs will be in other
files.

**Change.** Rule 1: helpers are **public** top-level definitions in a
namespace named after the parent (`runPhaseOne.systemInStandardForm`,
`simplexPivot.ratioTest`, `pivot.substitute`), declared before the parent.
Variables the Haskell helper captures become explicit leading parameters, in
the order they are bound in the Haskell. Helpers that do not themselves
`error` stay pure; in `pivot`, for example, `pivotEnteringRow`, `substitute`
and `updatedRows` are pure functions of the row and coefficient, and `pivot`
itself is two lookups around them (`scratch/ExceptProbe.lean` section a, with
the inversion lemma a proof would start from).

## 7. `do` notation: say which forms are allowed

**Evidence.** `scratch/ExceptProbe.out`: the direct translation of line 187,
`unless c < 0 do throw ...` followed by more statements, elaborates to a
`have __do_jp := fun __r => ...` join point. The same function written as
`if c < 0 then pure none else throw ...` elaborates to exactly that. Proofs
unfold the former into terms nobody wrote. Rule 8 bans `for` and mutable
variables but not this.

**Change.** Extend rule 8: in `Except` code use `match`/`if ... then ... else`
with every branch ending in a value, and `let x ← e` for sequencing. No
`unless`/`when`, no `if` without `else` followed by further statements, no
early `return`, no `try`/`catch`. `List.foldlM` and `List.mapM` are the
monadic folds (`foldlM_cons`, `mapM_cons` exist; the fold of `pivot` unfolds
by `simp`, same probe section b).

## 8. Fuel: the behaviour at zero is ambiguous

**Evidence.** Rule 5: "decreases it on every pivot, and throws `.outOfFuel` at
zero." That reads two ways: throw on entry when fuel is 0 (n pivots need
fuel n + 1, and an already-optimal dictionary fails at fuel 0), or throw only
when a pivot is needed and fuel is 0 (n pivots need fuel n). There is no
Haskell to settle it, and the out-of-fuel test and the later termination
statement both depend on it.

**Change.** Fix it: `simplexPivot` matches on fuel first,
`| 0, _, _ => throw .outOfFuel | fuel + 1, objectiveVar, dictionary => ...`.
This is structural recursion with clean equations
(`scratch/ExceptProbe.lean` section c: both equations hold by `rfl`/`simp`),
and more fuel never changes an `ok` result. State the consequence in the
plan: n pivots need fuel n + 1. Make the test pin both sides: for one LP with
a known pivot count, fuel n fails with `.outOfFuel` and fuel n + 1 succeeds.

The rest of the fuel design (first argument, passed down unchanged, full
amount per `simplexPivot` call) is right.

## 9. "Same message" is not achievable for three of the errors

**Evidence.** The messages at 189 to 190, 313 to 316 and 321 embed `show` of a
`Dict`, a `Var` and a `PolyConstraint`. Lean's `Repr` output will not match
Haskell's `Show`, and nothing compares messages.

**Change.** Rule 4: the message is the static text of the Haskell message;
interpolated values are dropped. This also keeps the error value independent
of the data, which is easier to state lemmas about.

## 10. The A/B split has three collisions

**Evidence.**

- Both test files need `BEq` on the same types. Deriving it in each file, as
  "put test-only instances in the test files" suggests, fails as soon as
  `Test.lean` imports both: `scratch/modprobe/ModProbe/Both.lean` gives
  "environment already contains 'instBEqRow.beq.match_1'".
- B's `Test/TwoPhase.lean` and `TwoPhase.lean` import `Util.lean`, and B
  cannot build until `Types.lean` has `Var := Nat` and `SolverError` and
  `Util.lean` has the helpers. If A and B share this worktree, B's
  `lake build` also compiles A's half-written file.
- `Linear.lean` and `Test.lean` are A's, but must import B's modules.

**Change.** (a) One shared `Test/Support.lean`, owner A, holding the derived
instances and a map-literal helper; both test files import it. Deriving works
directly because `TreeMap` has an extensional `BEq`
(`deriving instance BEq for ...` over all the result types succeeds, and maps
built in different insertion orders compare equal: `scratch/ExceptProbe.lean`
section e, `scratch/ApiProbe2.lean`), so "compare maps through `toList`" is
not needed. The helper is needed because `TreeMap.ofList [(3, 1)]` against an
expected `TreeMap Nat Rat` elaborates the literals as `Nat` and fails
(`scratch/ApiProbe.lean` line 39). (b) Step 0, before B starts: the
`Types.lean` edit, the rule-6 helpers with the definitions of point 4,
`Test/Support.lean`, and the import lines for B's two modules. It is about
60 lines and the orchestrator or A can do it. (c) Say whether A and B work in
separate worktrees; if not, B builds only after step 0 and A keeps
`Util.lean` compiling.

The signatures themselves are right apart from the additions in point 3.
B's own public signatures are not stated; that is fine for a single owner,
but give the one that the proofs and `Spec.lean` meet:
`twoPhaseSimplex (fuel : Nat) (domainMap : VarDomainMap) (objFunctions : List ObjectiveFunction) (constraints : List PolyConstraint) : Except SolverError SimplexResult`
and `pivot : Var → Var → Dict → Except SolverError Dict`.

## 11. Tests: achievable, with a recipe; provenance and a few gaps to close

**Evidence that it is achievable.** `scratch/haskell-probe.ghci` run with
`nix develop -c cabal repl -v0 lib:simplex-method < haskell-probe.ghci` from
`hs-fix` prints whole `SimplexResult`s (`scratch/haskell-probe.out` sections 4
and 5). Two things an implementor will trip over: the repl has `Prelude.EQ`
in scope, so `EQ` is ambiguous and needs a qualified import; and the monadic
functions need `runNoLoggingT`. The existing Haskell specs are no shortcut:
the only whole-result equalities in `TwoPhaseSpec.hs` are four
`shouldBe SimplexResult Nothing []` (1041, 1062, 1374, 2868). Feasible cases
check the value map (`SpecSupport.hs` `expectOptimal`) or single fields of
the feasible system (164 to 177, 1022 to 1024, 1068 to 1070), so the expected
feasible systems must come from fresh runs.

**Sufficient?** Whole-result comparison is a strong check: slack order,
artificial ids, the objective id and every dictionary row are pinned. The
weak points:

- *Provenance.* "Pastes the output, translated" leaves no trace. A failing
  `#guard` can be made to pass by editing the expected value.
- *Helpers used only with `(+)`.* A swapped `f new old` in `insertWith`, or
  swapped arguments in the `unionWith` stand-in, is invisible through the
  solver because addition commutes.
- *Coverage list.* It names "the Bland cycling LP" but not the three
  `removeArtificialBasics` cases in the same `describe`
  (`TwoPhaseSpec.hs` 186, 212, 238), which are the only tests that exercise
  the delete-row branch (225), the pivot-out branch (226) and a negative
  pivot coefficient. It has no case with an explicit zero coefficient in a
  non-constant constraint (rule 7; the Haskell has one at
  `TwoPhaseSpec.hs:917`), none for `findFeasibleSolutionReserving` with a
  non-empty reserved set, and none for the "LEQ/GEQ reduction bug tests"
  group (619), which is where `simplifySystem` meets phase one.
- *Exported functions without a direct test.* The plan lists five; the Haskell
  exports 23.

**Change.**

1. Add the repl recipe above to the plan, and require the ghci scripts and
   their raw output to be kept under
   `docs/process/port-algorithm/haskell-expected/`, one block per `#guard`,
   so the orchestrator can rerun and diff.
2. A's coverage gains direct tests of every rule-6 helper against Haskell
   output, using a non-commutative function where one is taken
   (`M.insertWith (-)`, `M.unionWith (-)` if a generic `unionWith` is kept,
   `mapAccumL` with a non-trivial accumulator), plus `M.withoutKeys`,
   `M.restrictKeys`, `M.keysSet`, `signum` on negative, zero and positive.
3. B's coverage gains: the three artificial-basic cases; a zero coefficient
   in a non-constant constraint and in an objective; a reserved-set case;
   one LEQ/GEQ reduction case; a `preprocess` case with three unbounded
   variables, which pins the `foldr` direction of fresh ids (highest variable
   gets the lowest fresh ids: `scratch/haskell-probe.out` section 6); and one
   `#guard` for each exported function not otherwise named
   (`collectAllVars`, `generateTransform`, `computeObjective`,
   `shiftVarInMap`, `splitVarInMap`, `applyTransforms`,
   `unapplyTransformsToVarMap`, the four `apply*To*` functions).
4. The fuel test of point 8.

## 12. Pin the Haskell commit

**Evidence.** `hs-natural` (branch `refactor/var-natural`) and `hs-fix` are
both at `7e29aee` with identical `src` and `test` trees (`diff -rq` is empty)
and both still have `type Var = Int` (`Types.hs:14`). The `Natural` change has
not started, so "the two differ only in the type of `Var`" is a prediction.
With `Int`, nothing in the solver subtracts ids or depends on negative ones,
and no test uses a negative id, so porting from `hs-fix` to `Nat` is safe
today.

**Change.** State the source of truth as commit `7e29aee`. When the `Natural`
branch lands, the orchestrator diffs it against that commit and confirms the
diff is confined to the type of `Var` before anyone switches.

## 13. Say how the port meets `Spec.Solver`

**Evidence.** `Spec.lean:81` fixes
`Solver := VarDomainMap → List ObjectiveFunction → List PolyConstraint → Option SimplexResult`,
with `none` meaning "gave up". The port returns `Except SolverError`. The plan
does not mention the bridge. It matters for question 1 of the brief: because
`Sound` only speaks about `some result`, a thrown `.impossible` becomes `none`
and soundness never has to prove an "impossible" branch unreachable. A pure
fallback value would flow into an answer that `Sound` says must be true, and
every such branch would then need an unreachability proof first. This is the
main reason `throw` is the right choice, and it is worth writing into the
plan so nobody "simplifies" it later.

**Change.** Add to B's file, outside `Spec.lean`:

```lean
def solve (fuel : Nat) : Solver := fun domainMap objs constraints =>
  (twoPhaseSimplex fuel domainMap objs constraints).toOption
```

(`Except.toOption` exists in 4.36.) Add one sentence to rule 4 giving the
reason above.
