# Step 0 report (implementor A, branch `port/algorithm`)

Step 0 is done. Both builds pass with no errors and no warnings. `Spec.lean` is
untouched and still builds with `Var := Nat`. No git writes were made.

## What exists

| File | State | Contents |
|---|---|---|
| `Linear/Simplex/Types.lean` | edited | `abbrev Var := Nat`; new `SolverError` |
| `Linear/Simplex/Util.lean` | new | all of `Util`'s library code (below) |
| `Linear/Simplex/Solver/TwoPhase.lean` | new, placeholder for B | `import Linear.Simplex.Util` |
| `Linear.lean` | edited | imports `Types`, `Spec`, `Util`, `Solver.TwoPhase` |
| `Test/Support.lean` | new | `BEq` instances and literal helpers |
| `Test/Util.lean` | new | the two step 0 `#guard`s |
| `Test/TwoPhase.lean` | new, placeholder for B | `import Test.Support` |
| `Test.lean` | new | imports `Test.Support`, `Test.Util`, `Test.TwoPhase` |
| `lakefile.toml` | edited | adds `[[lean_lib]] name = "Test"`; `defaultTargets` is still `["Linear"]` |
| `docs/process/port-algorithm/haskell-expected/step0.ghci`, `step0.out` | new | provenance for the two `#guard`s |

B replaces the two placeholder files and touches nothing else.

## Exact signatures

Everything is in `namespace Linear.Simplex`.

### `Types.lean`

```lean
abbrev Var := Nat

inductive SolverError where
  | outOfFuel
  | impossible (message : String)
  deriving Repr
```

### `Util.lean`: stand-ins

Bodies the plan fixes are used verbatim (`insertWith`, `withoutKeys`,
`restrictKeys`, `minimumBy`, `combineVarLitMapSums`, `foldVarLitMap`).

```lean
def insertWith {α β} {cmp : α → α → Ordering} (f : β → β → β) (k : α) (new : β)
    (m : Std.TreeMap α β cmp) : Std.TreeMap α β cmp                       -- f new old
def withoutKeys  (m : Std.TreeMap α β cmp) (ks : Std.TreeSet α cmp)      -- : Std.TreeMap α β cmp
def restrictKeys (m : Std.TreeMap α β cmp) (ks : Std.TreeSet α cmp)      -- : Std.TreeMap α β cmp
def keysSet (m : Std.TreeMap Var β) : Std.TreeSet Var
def unions (ss : List (Std.TreeSet Var)) : Std.TreeSet Var
def signum (q : SimplexNum) : SimplexNum
def minimumBy (lt : α → α → Bool) : List α → Option α
def mapAccumL (f : σ → α → σ × β) (s : σ) (xs : List α) : σ × List β
def mapAccumLM [Monad m] (f : σ → α → m (σ × β)) (s : σ) (xs : List α) : m (σ × List β)
def combineVarLitMapSums (a b : VarLitMapSum) : VarLitMapSum
def foldVarLitMap (ms : List VarLitMap) : VarLitMap
```

Bodies I chose for the six the plan leaves open:

```lean
keysSet m      := Std.TreeSet.ofList m.keys
unions ss      := ss.foldl (fun acc s => acc ∪ s) ∅
signum q       := if q < 0 then -1 else if q = 0 then 0 else 1
mapAccumL f s xs := match xs with
  | [] => (s, [])
  | x :: xs => let (s', y) := f s x; let (s'', ys) := mapAccumL f s' xs; (s'', y :: ys)
mapAccumLM f s xs := match xs with
  | [] => pure (s, [])
  | x :: xs => do let (s', y) ← f s x; let (s'', ys) ← mapAccumLM f s' xs; pure (s'', y :: ys)
```

`mapAccumLM` stops at the first failing step. `TreeSet.ofList`, `TreeMap.keys`
and `∪` all have membership lemmas in 4.36 (`k ∈ keysSet m ↔ k ∈ m` closes by
`simp [keysSet]`), and both `mapAccumL` equations hold by `rfl`.

### `Util.lean`: the Haskell module

```lean
def isMax : ObjectiveFunction → Bool

inductive RelationKind where
  | relationLeq | relationGeq | relationEq
  deriving DecidableEq, Repr

structure RelationSummary where
  firstKind : RelationKind
  otherKindPresent : Bool
  firstKindCount : Nat
  deriving Repr

abbrev ConstraintKey := List (Var × SimplexNum) × SimplexNum

scoped instance : Ord Rat := ⟨fun a b => compareOfLessAndEq a b⟩
scoped instance : Ord (Var × SimplexNum) := lexOrd
scoped instance : Ord ConstraintKey := lexOrd
-- plus the two `inferInstance` examples (TransCmp, LawfulEqCmp)

def constraintKey (constraint : PolyConstraint) : ConstraintKey
def constraintKind : PolyConstraint → RelationKind
def singleRelationSummary (kind : RelationKind) : RelationSummary
def mergeRelationSummary (new older : RelationSummary) : RelationSummary

def simplifySystem.summaries (constraints : List PolyConstraint) :
    Std.TreeMap ConstraintKey RelationSummary
def simplifySystem.firstOccurrence (summary : RelationSummary) (constraint : PolyConstraint) : PolyConstraint
def simplifySystem.repeatsFirstKind (summary : RelationSummary) : Bool
def simplifySystem.emitted (summary : RelationSummary) (seenFirstKind : Nat)
    (constraint : PolyConstraint) : List PolyConstraint
def simplifySystem.emitAtKey (summaries : Std.TreeMap ConstraintKey RelationSummary)
    (seen : Std.TreeMap ConstraintKey Nat) (constraint : PolyConstraint) :
    Std.TreeMap ConstraintKey Nat × List PolyConstraint

def simplifySystem (constraints : List PolyConstraint) : List PolyConstraint
def tableauInDictionaryForm (t : Tableau) : Dict
```

### `Test/Support.lean`

```lean
-- in namespace Linear.Simplex
deriving instance BEq for
  PolyConstraint, ObjectiveFunction, TableauRow, DictValue, FeasibleSystem,
  OptimisationOutcome, ObjectiveResult, SimplexResult, VarDomain, VarDomainMap,
  VarTransform, SolverError, RelationSummary
-- at the root
deriving instance BEq for Except

-- in namespace Linear.Simplex.Test
def mapOf (entries : List (Var × β)) : Std.TreeMap Var β                 -- M.fromList, last wins
def varLitMap (entries : List (Var × SimplexNum)) : VarLitMap
def dict (entries : List (Var × DictValue)) : Dict
def tableau (entries : List (Var × TableauRow)) : Tableau
def varDomainMap (entries : List (Var × VarDomain)) : VarDomainMap
def varSet (vars : List Var) : Std.TreeSet Var                           -- Set.fromList
```

## Choices the plan did not fix

These are mine. None changes behaviour against the Haskell; say so if any
should be different before B builds on them.

1. **`SolverError` derives `Repr`.** The plan's definition has no `deriving`.
   Without it `#eval` cannot print an `Except SolverError _`, and B could not
   add it without the duplicate-instance problem.
2. **`RelationKind` constructors** are `relationLeq`, `relationGeq`,
   `relationEq`, following `leq`/`geq`/`eq` in `Types.lean`. It derives
   `DecidableEq` for the Haskell `deriving (Eq)`, so `==` on it is lawful.
3. **Counts are `Nat`.** `firstKindCount` and the `seen` accumulator are `Int`
   in the Haskell. They are only incremented and capped with `min 2`.
4. **`firstOccurrence` builds `.eq constraint.lhs constraint.rhs`.** The
   Haskell rebuilds the constraint from `constraintKey constraint`; in Lean
   the key holds the list, not the map, so the map is taken from the
   constraint directly. Same value.
5. **`emitAtKey` takes `summaries` as its leading parameter.** The Haskell
   helper captures the `where`-bound `summaries`; passing the map (rather
   than `constraints`) keeps it computed once. `summaries` itself takes
   `constraints`.
6. **Helper order.** Lean needs definitions before use, so the helpers are
   declared `summaries`, `firstOccurrence`, `repeatsFirstKind`, `emitted`,
   `emitAtKey`, not in the Haskell's `where` order.
7. **`summaries` is one fold.** The Haskell maps the constraints to pairs and
   then calls `fromListWith`; here it is a single
   `constraints.foldl (fun acc c => insertWith mergeRelationSummary ...) ∅`.
8. **More than one literal helper.** The plan asks for "a map-literal helper".
   B cannot edit `Test/Support.lean`, so I added one per map type B will write
   literals for, plus `varSet`.

## What B must know

- **Write library code inside `namespace Linear.Simplex`**, tests inside
  `namespace Linear.Simplex.Test` (or `open Linear.Simplex Linear.Simplex.Test`).
- **Do not derive `BEq` for any type listed above**, nor for `Except`. A second
  derivation breaks `Test.lean`. `Std.TreeSet` and `Std.TreeMap` already have
  an extensional `BEq`; I checked `varSet [3, 1, 2] == varSet [1, 2, 3]`.
- **The scoped `Ord` instances are visible inside the namespace.** B's code
  sees an `Ord Rat` and an `Ord (Nat × Rat)`. `ratioTest` must still call
  `minimumBy` with the explicit `lt` the plan gives, not `compare`.
- **Literals.** Use `varLitMap [(1, 1 / 2), (2, -3)]`,
  `dict [(1, ⟨varLitMap [(2, 1)], 3⟩)]`, `varDomainMap [(1, nonNegative)]`,
  `varSet [1, 2]`. A bare `Std.TreeMap.ofList [(3, 1)]` elaborates the
  literals as `Nat`. The empty map is `∅`.
- **`Except` results compare directly**:
  `#guard twoPhaseSimplex 1000 ... == .ok ⟨...⟩` and `== .error .outOfFuel`
  both work (checked on stub values).
- **One elaboration trap.** A `Std.TreeSet Var` (or `Std.TreeMap Var _`) binder
  fails with "could not synthesize default value for parameter 'cmp'" when the
  same signature applies `++` to it, for example
  `example (ss tt : List (Std.TreeSet Var)) : unions (ss ++ tt) = ...`.
  Definitions whose *body* uses `++` are fine, and so is `∪` anywhere. The
  `Types.lean` abbreviations (`VarLitMap`, `Dict`, ...) do not have the
  problem. If it comes up, write the comparator out:
  `Std.TreeSet Var compare`.
- **Haskell to Lean, as used in `Util.lean`:** `M.findWithDefault d k m` is
  `m.getD k d`; `M.lookup k m` is `m[k]?`; `M.delete` is `erase`;
  `M.mapWithKey` is `map` (it takes the key); `M.fromListWith f` is a `foldl`
  of `insertWith f`.
- **Division by zero** in `tableauInDictionaryForm` is Lean's total `/`, as the
  plan accepts. No test may use an input on which the Haskell throws.

## Verification

Run from the worktree root, after deleting `.lake/build` so nothing was cached:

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
✔ [8/14] Built Test.Util
✔ [10/14] Built Test.TwoPhase
✔ [12/14] Built Test
Build completed successfully (14 jobs).
```

No warnings in either. The only other output is nix's own "Git tree is dirty"
line.

**Banned words.** `grep -rnwF` for each of `sorry`, `partial`, `unsafe`,
`panic!`, `axiom`, `mergeWith`, `eraseMany`, `minEntry?`, `Id.run`, `unless`,
`try` over `Linear/`, `Linear.lean`, `Test/`, `Test.lean`: no hits at all.

**The two `#guard`s** (`Test/Util.lean`), expected values from
`haskell-expected/step0.ghci`, raw output in `step0.out`, run from `hs-fix` at
`4acd749` (its `src` diff against `7e29aee` is empty):

- `step0-1`: `simplifySystem [LEQ l 5, GEQ l 5, LEQ l 5]` is `[EQ l 5, LEQ l 5]`.
- `step0-2`: `tableauInDictionaryForm` on a tableau with a basic coefficient
  of 2 in one row and a second row that does not hold its basic variable.

I also checked that the first guard is not vacuous: the same call compares
unequal to `[.eq l 5]`.

**Scratch check of the rest, not yet a committed test.** Because B builds on
code whose full tests come in stage 2, I ran every other helper once against a
fresh Haskell run and compared the printed values by eye: `insertWith (-)`
on a present and an absent key, `combineVarLitMapSums` (including a sum that
lands on an explicit zero, which is kept), `foldVarLitMap` on three maps and
on `[]`, `withoutKeys`, `restrictKeys`, `keysSet`, `unions`, `signum` on
negative, zero and positive, `minimumBy` with a tie, `mapAccumL` with a
non-commutative step, `isMax`, and a ten-constraint `simplifySystem` input
mixing all three relations. All agreed. `mapAccumLM` has no Haskell
counterpart; in `Except` it agrees with `mapAccumL` on a step that never fails
and returns the error on one that does. These become `#guard`s with provenance
in stage 2.

Also confirmed: outside the namespace `#synth Ord Rat` fails, so the instance
does not leak.

## Open points

- The eight choices above are unreviewed.
- Stage 2 has not started: `Test/Util.lean` holds only the two step 0 guards.
