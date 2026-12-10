# Haskell evidence for review round 1

Two programs that run the Haskell solver. Neither is part of a build in either
repository; they were compiled against a throwaway copy of the solver sources.

- `Fuzz.hs`: random problems, the solver's answer checked against the meaning
  of `Sound` in `Linear/Simplex/Spec.lean`. The reference answer comes from
  Fourier-Motzkin elimination over the rationals, which shares no code with the
  solver. Results: `fuzz-results.txt`.
- `Cases.hs`: the hand-written inputs quoted in `review-round1.md`.
  Output on the fixed solver: `cases-output.txt`.

## What the fuzzer generates

The repository's own property test (`test/Linear/Simplex/Solver/PropertySpec.hs`)
only generates domains `boundedRange lo hi` with `lo <= hi`, nonzero
coefficients, non-empty left-hand sides and the ids 1..3. The fuzzer generates
what that leaves out:

- zero coefficients, empty left-hand sides, constraints whose coefficients are
  all zero;
- every domain shape: absent, unbounded, non-negative, one-sided, bounded,
  coincident bounds, and empty (lower bound above upper bound);
- domain entries for variables the problem never mentions;
- 0 to 3 objectives, 0 to 7 constraints, up to 4 variables;
- ids from small pools (some dense, some sparse, some containing 0), so that
  the ids the solver invents often land next to ids the problem uses.

## What it checks

For each answer, every field of `Sound`: "infeasible" only if the reference
finds no feasible point; "feasible" only if it finds one; one result per
objective, in order; an "optimal" map is a feasible point (absent variable = 0,
domains enforced for mentioned variables only) whose objective value equals the
reference optimum; "unbounded" only if the reference finds no bound. It also
checks the `keys` condition proposed in finding 1, and reports crashes
(`error` calls) and answers that take longer than 5 seconds.

## Results

| Solver | Profile | Cases | Failures |
| --- | --- | --- | --- |
| fixed (`fix/objective-var-id-collision`) | default, seeds 1 to 7 | 8,000,000 | 0 |
| fixed | negative ids | 500,000 | 0 |
| fixed | large (up to 6 variables, 10 constraints) | 4,000 | 0 (3 undecided: the reference timed out) |
| unfixed (`master`, 03b1e35) | default, seed 1 | 1,000,000 | 26, all the known id collision |
| fixed, key filter in `postprocess` removed | default, seed 1 | 200,000 | 139,481 `keys-not-mentioned`, nothing else |

The second-to-last row shows the fuzzer can see a real bug. Its first version
could not (0 failures on `master`), so the generator was strengthened until it
did; only then were the runs on the fixed solver taken as evidence.

Seeds 2 to 6 were run with a build from before the `profile` argument was
added. The generator for the default profile did not change: seed 1 gives the
same answer counts with both builds.

## Building

```sh
fix=/path/to/simplex-worktrees/hs-fix          # or any checkout of the solver
work=$(mktemp -d)
cp -R $fix/src $fix/simplex-method.cabal $fix/LICENSE $fix/README.md $fix/ChangeLog.md $work/
mkdir $work/fuzz && cp Fuzz.hs Cases.hs $work/fuzz/
```

In `$work/simplex-method.cabal`, delete the `test-suite` stanza and append:

```cabal
executable fuzz
  main-is: Fuzz.hs
  hs-source-dirs: fuzz
  ghc-options: -O1 -Wall
  build-depends: base >=4.14 && <5, simplex-method, containers, monad-logger
  default-language: Haskell2010

executable cases
  main-is: Cases.hs
  hs-source-dirs: fuzz
  ghc-options: -Wall
  build-depends: base >=4.14 && <5, simplex-method, containers, monad-logger
  default-language: Haskell2010
```

Then:

```sh
cd $work && nix develop $fix -c cabal build exe:fuzz exe:cases
$(nix develop $fix -c cabal list-bin exe:cases)
$(nix develop $fix -c cabal list-bin exe:fuzz) 1 1000000              # seed, count
$(nix develop $fix -c cabal list-bin exe:fuzz) 1 4000 0 large         # seed, count, start, profile
```

The fuzzer exits non-zero and prints the first three inputs per kind of failure
if anything disagrees. The `negative` profile only compiles while `Var` is
`Int`; delete it when `Var` becomes `Natural`.
