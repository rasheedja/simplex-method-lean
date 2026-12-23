# Where the expected values of `Test/TwoPhase.lean` come from

Every `#guard` in `Test/TwoPhase.lean` compares a Lean result with what the
Haskell library printed for the same call. Nothing is worked out by hand.

| File | What it is |
|---|---|
| `solver.ghci`, `functions.ghci`, `fuel.ghci`, `gaps.ghci`, `errors.ghci`, `further.ghci` | ghci scripts that call the Haskell library and print labelled blocks |
| `solver.out`, `functions.out`, `fuel.out`, `gaps.out`, `errors.out`, `further.out` | their raw output |
| `gen_tests.py` | rewrites the blocks of the six `.out` files as `#guard`s, giving `Test/TwoPhase.lean` |
| `random.ghci` | 600 random small systems for a differential check; its output is not kept (see below) |

A block looks like this, and becomes one `#guard` with the label in the comment
above it:

```
== get-transform-2 | a positive lower bound (spec 1946)
fn: getTransform
arg: 10
arg: 1
arg: Bounded {lowerBound = Just (5 % 1), upperBound = Nothing}
result: ([Shift {originalVar = 1, shiftedVar = 10, shiftBy = 5 % 1}],1)
```

```lean
-- get-transform-2 (`functions.ghci`): a positive lower bound (spec 1946)
#guard getTransform 10 1 ⟨some 5, none⟩ == ([.shift 1 10 5], 1)
```

The arguments are printed by the same helper that makes the call, so the Lean
arguments and the Haskell arguments cannot drift apart. "spec N" is the line of
`test/Linear/Simplex/Solver/TwoPhaseSpec.hs` a case is taken from, in that
file as it is after pull request rasheedja/simplex-method#53; a case without
one is not in that file.

The blocks of `fuel.out` also carry the Info lines the Haskell logged. The
largest pivot number among the `simplexPivot: pivot n:` lines is the fuel the
Lean call needs; each such block becomes a `#guard` with that fuel, one with one
less (expecting `.outOfFuel`), and one with 1000.

`gaps.ghci` has inputs chosen so that a particular wrong port fails: which
variable `removeArtificialBasics` lets enter, on which sign, and in which
order, and behaviours that show only in direct calls. In `errors.ghci` the
Haskell call reaches an `error`, and the block ends in the exception's text:

```
== error-pivot-1 | the leaving variable has no row
fn: pivot
arg: 7
arg: 1
arg: fromList [(4,DictValue {...}),(5,DictValue {...}),(9,DictValue {...})]
error: "pivot: Basic variable not found in Dict"
```

```lean
#guard pivot 7 1 (dict [...]) == .error (.impossible "pivot: Basic variable not found in Dict")
```

These are the only blocks whose input makes the Haskell throw. No block
divides by zero: there the Haskell throws and Lean returns a value, so there
is nothing to compare.

`further.ghci` has the calls of `optimizeFurther`. A case prints its call of
`twoPhaseSimplex` first, under the label `<name>-first`, and then one block
per further objective, whose first argument is the result that the first
block printed. So the guards run the Lean `optimizeFurther` on the Haskell's
result, and the `-first` guard checks that the Lean `twoPhaseSimplex` returns
that result. The Haskell's `Left` and `Right` become `.error` and `.ok`:

```
== further-reject-1 | the id of the shifted variable (spec 3243)
fn: optimizeFurther
arg: SimplexResult {feasibleSystem = Just (FeasibleSystem {...}), objectiveResults = [...], transforms = [...], originalVars = fromList [1]}
arg: Max {objective = fromList [(1,1 % 1),(2,1 % 1)]}
result: Left (NotOriginalVars (fromList [2]))
```

```lean
#guard optimizeFurther 1000 { ... } (.max (varLitMap [(1, 1), (2, 1)]))
    == .ok (.error (.notOriginalVars (varSet [2])))
```

## Rerun and compare

From a checkout of the Haskell library as it is after pull request
rasheedja/simplex-method#53, with `$D` this directory:

```
for s in solver functions fuel gaps errors further; do
  nix develop -c cabal repl -v0 lib:simplex-method < $D/$s.ghci | diff - $D/$s.out
done
```

No output means the Haskell still prints what is recorded here. Then, from the
Lean worktree:

```
python3 Test/haskell-expected/two-phase/gen_tests.py --check
```

confirms that `Test/TwoPhase.lean` is exactly what the recorded output gives.

## Changing the solver, or adding a case

Change the Haskell library first, or add a case to one of the `.ghci` scripts.
Then record again, from the Haskell checkout:

```
for s in solver functions fuel gaps errors further; do
  nix develop -c cabal repl -v0 lib:simplex-method < $D/$s.ghci > $D/$s.out
done
```

The diff of the `.out` files shows which answers changed. From the Lean worktree,
write the guards and run them:

```
python3 Test/haskell-expected/two-phase/gen_tests.py
python3 Test/gen_total_tests.py
nix develop -c lake build Test
```

A guard that fails is a case where the Lean does not give the new answer.

To check that every guard can fail, write the same guards with one number of
each expected value changed. Lean must report one error per guard:

```
python3 Test/haskell-expected/two-phase/gen_tests.py --mutate F.lean
nix develop -c lake build Linear.Simplex.Solver.TwoPhase Test.Support
nix develop -c lake env lean -DmaxErrors=100000 F.lean
```

## Random systems

`random.ghci` solves 600 small systems drawn from a fixed generator (one to four
variables with gaps in their ids, up to four constraints, up to two objectives,
every kind of domain, halves and explicit zeros among the coefficients). They
are not part of `Test/TwoPhase.lean`: the output is about 470 kB. To run the
check, with `$S` any scratch directory:

```
# from the Haskell checkout
nix develop -c cabal repl -v0 lib:simplex-method < $D/random.ghci > $S/random.out
# from the Lean worktree
python3 Test/haskell-expected/two-phase/gen_tests.py --from $S/random.out $S/Random.lean
nix develop -c lake build Linear.Simplex.Solver.TwoPhase Test.Support
nix develop -c lake env lean -DmaxErrors=100000 $S/Random.lean
```

No output from the last command means the Lean port gives the whole
`SimplexResult` the Haskell gave on all 600.

## Notes on the scripts

- They load the module as `*Linear.Simplex.Solver.TwoPhase`, which puts its
  unexported top-level functions (`simplexPivot`, `runPhaseOne`,
  `isConstantConstraint` and so on) in scope and makes `EQ` the constraint
  constructor rather than `Prelude.EQ`.
- Apart from the eight blocks of `errors.ghci`, no call in them makes the
  Haskell throw.
