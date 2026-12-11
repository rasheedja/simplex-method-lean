# simplex-method, in Lean 4

A two-phase simplex solver for linear programs over exact rationals, with a
machine-checked proof that every answer it gives is true and that it always
gives one.

The solver is a port of the Haskell library `simplex-method`. It ports the
modules `Linear.Simplex.Types`, `Linear.Simplex.Util` and
`Linear.Simplex.Solver.TwoPhase`, function for function, without the logging.
The proofs are about the Lean code. That the Lean code behaves like the
Haskell is tested, not proved; see "Agreement with the Haskell library".

## Using it

The function to call is `twoPhaseSimplexTotal`, in namespace `Linear.Simplex`
(`import Linear`). It takes the domains of the variables, a list of
objectives and a list of constraints, and returns a `SimplexResult`.

This is one of the tests of `Test/Total.lean`: maximise `x1` subject to
`x1 ≤ 15`, with `x1 ≥ 0`.

```lean
#guard
  twoPhaseSimplexTotal
      (varDomainMap [(1, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1)]) 15]
    ==
         { feasibleSystem := some
             { dict := dict [(2, ⟨varLitMap [(1, -1)], 15⟩)]
               slackVars := [2]
               artificialVars := []
               objectiveVar := 3 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 15)]) } ] }
```

How to read it:

- Variables are natural numbers, and numbers are `Rat`. A linear expression
  is a map from variables to coefficients, so `varLitMap [(1, 1)]` is `1·x1`.
- `⟨some 0, none⟩` is a domain: lower bound 0, no upper bound. A variable
  that is not in the domain map has no bounds.
- `objectiveResults` has one result per objective, in order. Each is
  `.optimal` with a point, here `x1 = 15`, or `.unbounded`. A variable absent
  from the point is 0.
- `feasibleSystem` is `none` when the problem is infeasible. When it is
  `some`, its contents describe the solver's internal problem, not yours.
- `varDomainMap`, `varLitMap` and `dict` are helpers of `Test/Support.lean`
  that build a `Std.TreeMap` from a list. That file also derives the `BEq`
  instances that `==` uses. They are not part of the library.

`twoPhaseSimplex`, the direct port of the Haskell function, is also there. It
takes a fuel argument first, which bounds the pivots of each run of the
pivoting loop, and returns an error when the fuel runs out.
`twoPhaseSimplexTotal` runs it with fuel 1, 2, 4, … and returns the first
answer.

## What is proved

The specification is two short files, `Linear/Simplex/Spec.lean` and
`Linear/Simplex/SpecTermination.lean`. They contain definitions only, no
algorithm and no proofs.

The end result, in `Linear/Simplex/Solver/Total.lean`:

```lean
theorem twoPhaseSimplexTotal_sound : Sound twoPhaseSimplexTotal.toSolver
```

`Sound` is defined in `Spec.lean`. It says that every answer is true:

- "infeasible" means that no point satisfies every constraint and the domain
  of every variable the problem mentions;
- "feasible" means that such a point exists, and the answer has one result
  per objective, in the order of the objectives;
- "optimal" comes with a point that is feasible and that no feasible point
  beats, and the reported point assigns values only to variables the problem
  mentions;
- "unbounded" means that feasible points reach arbitrarily good values of the
  objective.

`twoPhaseSimplexTotal` returns a `SimplexResult` and nothing else, so it
always answers, and the theorem says the answer is true. The exact meaning of
"feasible" is the definition `Feasible` in `Spec.lean`. In particular, the
domain of a variable that no objective and no constraint mentions is ignored.

The steps towards it. None rests on an assumption that is left unproved.

| Theorem | File | What it says |
| --- | --- | --- |
| `solve_sound (fuel : Nat) : Sound (solve fuel)` | `Proofs/Sound.lean` | With any fuel, every answer of the fueled solver is true. |
| `twoPhaseSimplex_error` | `Proofs/Termination.lean` | The only error of `twoPhaseSimplex` is running out of fuel. |
| `simplexPivot_terminates` | `Proofs/SimplexPivotTermination.lean` | The pivoting loop stops on every feasible dictionary that has its objective row. |
| `solve_terminates : Terminates solve` | `Proofs/Termination.lean` | Every problem gets an answer with some amount of fuel. |
| `solve_correct : Correct solve` | `Proofs/Termination.lean` | The three together: answers are true, some fuel is enough, and more fuel never changes an answer. |
| `twoPhaseSimplexTotal_agrees` | `Solver/Total.lean` | Whenever the fueled solver answers, the total solver returns that answer. |
| `exists_fuel_twoPhaseSimplex_eq_ok` | `Solver/Total.lean` | For every problem, from some amount of fuel on, `twoPhaseSimplex` returns the total solver's answer. |

`solve` is `twoPhaseSimplex` with an error read as "no answer".

Termination is proved for the pivoting rule this solver uses, Bland's rule:
the least variable that improves the objective enters, and among the rows
that limit it the most, the least basic variable leaves. The proof is
specific to that rule (`Proofs/Bland.lean`).

No theorem named above depends on an axiom other than `propext`,
`Classical.choice` and `Quot.sound`. `docs/process/proof-total/Axioms.lean`
asks Lean for the axioms of each, and `docs/process/proof-total/axioms.out`
is its output.

## What is not proved

- **Running time.** No bound is proved on the fuel a problem needs or on the
  time the solver takes. The only bound in the proofs is `2 ^ N` pivots for
  one run of the pivoting loop on a dictionary whose variables are below `N`
  (`simplexPivot_terminates_of_varsBelow`). It is enough to prove
  termination and says nothing about running time.
- **Which optimal point.** When several points are optimal, nothing says
  which one is reported.
- **The contents of `feasibleSystem`.** Nothing is claimed about it beyond
  whether it is `none` or `some`.
- **Agreement with the Haskell library.** It is tested; see the next section.

## Agreement with the Haskell library

This is tested, not proved.

- The test files hold 404 recorded cases (327 in `Test/TwoPhase.lean`, 77 in
  `Test/Util.lean`). Each is a `#guard` made from a recorded run of the
  Haskell library: it calls a Lean function on the arguments of that run and
  compares the result with what the run printed. Fuel is the exception,
  since the Haskell has none. For 8 runs the fuel is taken from the pivots
  the Haskell logged, and further guards check that one unit less gives no
  answer and that more fuel changes nothing. The scripts and their output
  are in `docs/process/port-algorithm/haskell-expected/` and
  `docs/process/port-two-phase/haskell-expected/`.
- The reviewers of the port ran the two libraries side by side on generated
  and enumerated inputs and compared the output. Their reviews report byte-identical output
  on 105,253 inputs for `Util.lean`
  (`docs/process/port-algorithm/review-round1.md`) and on 1,411,956 cases for
  `Solver/TwoPhase.lean` (`docs/process/port-two-phase/review-round1.md`).
  These runs are not part of the build.

The same two reviews list the known differences. Among them: variable ids
are `Nat` where the Haskell has `Int`. Division by zero gives 0 where the Haskell
throws; the inputs on which the Haskell throws were left out of the
comparison. Where the Haskell does not terminate or calls `error`, the Lean
returns an error value.

`Test/Total.lean` has 20 more guards. They run `twoPhaseSimplexTotal` on
cases copied from `Test/TwoPhase.lean`.

## What you have to trust

To believe the end result you have to read and agree with:

- `Linear/Simplex/Spec.lean` and `Linear/Simplex/SpecTermination.lean`, which
  say what the theorems mean;
- `Linear/Simplex/Types.lean`, the types the specification is written with.
  They are built on `Rat` and `Std.TreeMap` of Lean's standard library.

And you have to trust:

- Lean's kernel, which checks the proofs;
- the three axioms `propext`, `Classical.choice` and `Quot.sound`;
- when you run the solver, Lean's compiler and runtime. The theorems are
  about the definitions as the kernel reads them. Nothing here verifies that
  compiled code computes the same thing.

You do not have to trust the solver or the proofs: Lean checks them against
the specification. `SpecSanity.lean` and `SpecTerminationSanity.lean` are
there to help with reading the specification. They hold checked facts about
its definitions, for example that it rejects particular wrong solvers.

## Building and testing

The Lean version is pinned in `lean-toolchain` (4.36.0). The library depends
on Lean's core and `Std` only. `flake.nix` provides a shell with `elan`,
which installs the pinned toolchain.

```
nix develop -c lake build        # the library and every proof
nix develop -c lake build Test   # the tests
```

The tests are `#guard` commands. Lean evaluates each one while it compiles
the file, and a guard that is false fails the build.

## Layout

```
Linear/Simplex/
  Spec.lean                    what a true answer is (Sound)
  SpecSanity.lean              checked facts about Spec.lean
  SpecTermination.lean         what it means to always answer (Terminates, Correct, TotalSolver)
  SpecTerminationSanity.lean   checked facts about SpecTermination.lean; totalByDoubling
  Types.lean                   the types, mirroring the Haskell
  Util.lean                    the helpers, mirroring the Haskell, and stand-ins for Data.Map, Data.Set and Prelude functions
  Solver/TwoPhase.lean         the solver, mirroring the Haskell, with a fuel argument
  Solver/Total.lean            twoPhaseSimplexTotal and the theorems about it
  Proofs/                      the proofs
Test/                          the tests
docs/process/                  plans, reports and reviews of each step of the work
```

In `Proofs/`, start with the module comments of `Sound.lean`,
`Termination.lean` and `Bland.lean`. Each says what its file proves, what it
does not, and how the proof is organised.
