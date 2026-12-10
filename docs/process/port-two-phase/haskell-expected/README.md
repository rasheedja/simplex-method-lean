# Where the expected values of `Test/TwoPhase.lean` come from

Every `#guard` in `Test/TwoPhase.lean` compares a Lean result with what the
Haskell library printed for the same call. Nothing is worked out by hand.

| File | What it is |
|---|---|
| `solver.ghci`, `functions.ghci`, `fuel.ghci` | ghci scripts that call the Haskell library and print labelled blocks |
| `solver.out`, `functions.out`, `fuel.out` | their raw output |
| `gen_tests.py` | rewrites the blocks of the three `.out` files as `#guard`s, giving `Test/TwoPhase.lean` |
| `random.ghci` | 600 random small systems for a differential check; its output is not kept (see below) |

A block looks like this, and becomes one `#guard` with the label in the comment
above it:

```
== get-transform-2 | a positive lower bound (spec 1892)
fn: getTransform
arg: 10
arg: 1
arg: Bounded {lowerBound = Just (5 % 1), upperBound = Nothing}
result: ([Shift {originalVar = 1, shiftedVar = 10, shiftBy = 5 % 1}],1)
```

```lean
-- get-transform-2 (`functions.ghci`): a positive lower bound (spec 1892)
#guard getTransform 10 1 ⟨some 5, none⟩ == ([.shift 1 10 5], 1)
```

The arguments are printed by the same helper that makes the call, so the Lean
arguments and the Haskell arguments cannot drift apart. "spec N" is the line of
`test/Linear/Simplex/Solver/TwoPhaseSpec.hs` a case is taken from; a case
without one is new.

The blocks of `fuel.out` also carry the Info lines the Haskell logged. The
largest pivot number among the `simplexPivot: pivot n:` lines is the fuel the
Lean call needs; each such block becomes a `#guard` with that fuel, one with one
less (expecting `.outOfFuel`), and one with 1000.

## Rerun and compare

From the Haskell checkout (`hs-fix`, `src` at commit `7e29aee`), with `$D` this
directory:

```
for s in solver functions fuel; do
  nix develop -c cabal repl -v0 lib:simplex-method < $D/$s.ghci | diff - $D/$s.out
done
```

No output means the Haskell still prints what is recorded here. Then, from the
Lean worktree:

```
python3 docs/process/port-two-phase/haskell-expected/gen_tests.py --check
```

confirms that `Test/TwoPhase.lean` is exactly what the recorded output gives.

`python3 gen_tests.py --mutate F.lean` writes the same guards with one number of
each expected value changed. `nix develop -c lake env lean -DmaxErrors=100000 F.lean`
must then report one error per guard; this is how the guards were checked not
to be vacuous.

## Random systems

`random.ghci` solves 600 small systems drawn from a fixed generator (one to four
variables with gaps in their ids, up to four constraints, up to two objectives,
every kind of domain, halves and explicit zeros among the coefficients). They
are not part of `Test/TwoPhase.lean`: the output is about 470 kB. To run the
check, with `$S` any scratch directory:

```
# from hs-fix
nix develop -c cabal repl -v0 lib:simplex-method < $D/random.ghci > $S/random.out
# from the Lean worktree
python3 docs/process/port-two-phase/haskell-expected/gen_tests.py --from $S/random.out $S/Random.lean
nix develop -c lake env lean -DmaxErrors=100000 $S/Random.lean
```

No output from the last command means the Lean port gives the whole
`SimplexResult` the Haskell gave on all 600.

## Notes on the scripts

- They load the module as `*Linear.Simplex.Solver.TwoPhase`, which puts its
  unexported top-level functions (`simplexPivot`, `runPhaseOne`,
  `isConstantConstraint` and so on) in scope and makes `EQ` the constraint
  constructor rather than `Prelude.EQ`.
- No call in them makes the Haskell throw.
