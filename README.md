# simplex-method, in Lean 4

A two-phase simplex solver for linear programs over exact rationals, with a
machine-checked proof that every answer it gives is true and that it always
gives one.

The solver mirrors the Haskell library `simplex-method` as it is after pull
requests #46 to #53 of https://github.com/rasheedja/simplex-method.
That is commit `5bb8967` of the Haskell repository. It ports the modules
`Linear.Simplex.Types`, `Linear.Simplex.Util` and
`Linear.Simplex.Solver.TwoPhase`, function for function, without the logging.
The fourth module, the pretty-printer `Linear.Simplex.Prettify`, is not
ported.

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
                                   outcome := .optimal (varLitMap [(1, 15)]) } ]
           transforms := []
           originalVars := varSet [1] }
```

How to read it:

- Variables are natural numbers, and numbers are `Rat`. A linear expression
  is a map from variables to coefficients, so `varLitMap [(1, 1)]` is `1·x1`.
- `⟨some 0, none⟩` is a domain: lower bound 0, no upper bound. A variable
  that is not in the domain map has no bounds.
- When the problem is feasible, `objectiveResults` has one result per
  objective, in order; when it is infeasible, the list is empty. Each result
  is `.optimal` with a point, here `x1 = 15`, or `.unbounded`. A variable
  absent from the point is 0.
- `feasibleSystem` is `none` when the problem is infeasible. When it is
  `some`, its contents describe the solver's internal problem, not yours.
- `transforms` and `originalVars` relate that internal problem to yours: the
  changes of variables the solver made (none here), and the variables your
  problem mentions. Both are there for an infeasible problem too. See "A
  further objective" below for their use.
- `varDomainMap`, `varLitMap`, `dict` and `varSet` are helpers of
  `Test/Support.lean` that build the maps and the set from lists. That file
  also derives the `BEq` instances that `==` uses. They are not part of the
  library: to run this guard in a file of your own, add `import Test.Support`
  and `open Linear.Simplex Linear.Simplex.Test`.

With `import Linear` alone, write the maps with `Std.TreeMap.ofList` and give
the type of the entries (a bare `[(1, 1)]` is read as pairs of `Nat`), and
print the result:

```lean
import Linear
open Linear.Simplex

def x1 : VarLitMapSum := .ofList [(1, (1 : SimplexNum))]
def domains : VarDomainMap := ⟨.ofList [(1, nonNegative)]⟩

#eval twoPhaseSimplexTotal domains [.max x1] [.leq x1 15]
```

To optimise one more objective over the same constraints without solving
again, keep the result and call `optimizeFurtherTotal`:

```lean
def result : SimplexResult := twoPhaseSimplexTotal domains [.max x1] [.leq x1 15]

#eval optimizeFurtherTotal result rfl (.min x1)
```

The `rfl` is the proof that `result` is what `twoPhaseSimplexTotal` returned
for a problem; the function is defined for such results only. It prints
`Except.ok (some (.optimal _))` with an empty point: the minimum is at
`x1 = 0`, and a variable absent from the point is 0. The answer is `.ok none`
for an infeasible problem, and `.error (.notOriginalVars vars)` for an
objective that mentions variables the problem does not have; see "A further
objective".

`Test/Readme.lean` holds exactly the lines of these two blocks, so the build
checks that they compile.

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
A variable is mentioned when it is a key of an objective or of a constraint,
even with coefficient 0.

The steps towards it. None rests on an assumption that is left unproved.

| Theorem | File | What it says |
| --- | --- | --- |
| `solve_sound (fuel : Nat) : Sound (solve fuel)` | `Proofs/Sound.lean` | With any fuel, every answer of the fueled solver is true. |
| `twoPhaseSimplex_error` | `Proofs/Termination.lean` | The only error of `twoPhaseSimplex` is running out of fuel. |
| `simplexPivot_terminates` | `Proofs/SimplexPivotTermination.lean` | The pivoting loop stops on every feasible dictionary that has its objective row. |
| `solve_terminates : Terminates solve` | `Proofs/Termination.lean` | Every problem gets an answer with some amount of fuel. |
| `solve_correct : Correct solve` | `Proofs/Termination.lean` | Total correctness of the fueled solver: answers are true (`solve_sound`), some fuel is enough (`solve_terminates`), and more fuel never changes an answer (`solve_fuelMonotone`, `Proofs/Fuel.lean`). |
| `twoPhaseSimplexTotal_agrees` | `Solver/Total.lean` | Whenever the fueled solver answers, the total solver returns that answer. |
| `exists_fuel_twoPhaseSimplex_eq_ok` | `Solver/Total.lean` | For every problem, from some amount of fuel on, `twoPhaseSimplex` returns the total solver's answer. |

`solve` is `twoPhaseSimplex` with an error read as "no answer".

Termination is proved for the pivoting rule this solver uses, Bland's rule:
the least variable that improves the objective enters, and among the rows
that limit it the most, the least basic variable leaves. The proof is
specific to that rule (`Proofs/Bland.lean`).

No theorem named above depends on an axiom other than `propext`,
`Classical.choice` and `Quot.sound`. `Test/Axioms.lean` asks Lean for the
axioms of the end result and of the seven theorems of the table, and the
build of the tests fails if one of them depends on any other axiom.

### A further objective

A result holds the feasible system that phase one found, and with
`transforms` and `originalVars` what is needed to optimise an objective that
was not passed to the solver. `optimizeFurther` does that. It checks that
every variable of the objective is one of `originalVars`. Then it applies the
transforms to the objective, runs `optimizeFeasibleSystem` on it over the
feasible system, and maps the outcome back with `postprocess`. It takes a
fuel argument first, as `twoPhaseSimplex` does, and answers inside the
`Except` of the fuel:

- `.ok (some outcome)`, with the outcome for the objective;
- `.ok none`, when the problem is infeasible;
- `.error (.notOriginalVars vars)`, when the objective fails the check. Then
  nothing is optimised, and `vars` holds the variables of the objective that
  are not in `originalVars`.

`Proofs/OptimizeFurther.lean` proves that each of these answers is true of
the problem that was solved, for every objective, and that an answer is
always given:

```lean
theorem optimizeFurther_optimal (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {m : VarLitMap} (hrun : optimizeFurther fuel' result obj = .ok (.ok (some (.optimal m)))) :
    IsOptimal dm objs cs obj (assignmentOf m)
```

| Theorem | What it says, for a result of `twoPhaseSimplex` and any objective |
| --- | --- |
| `optimizeFurther_optimal` | "Optimal" comes with a point that is feasible and that no feasible point beats. |
| `optimizeFurther_keys` | That point assigns values only to variables the problem mentions. |
| `optimizeFurther_unbounded` | "Unbounded" means that feasible points reach arbitrarily good values of the objective. |
| `optimizeFurther_infeasible` | `.ok none` means that the problem has no feasible point. |
| `optimizeFurther_notOriginalVars` | A rejection reports a set that is not empty and that holds exactly the variables of the objective that the problem does not mention. |
| `optimizeFurther_rejects_iff` | An objective is rejected exactly when it mentions a variable that the problem does not mention. |
| `optimizeFurther_no_outcome_iff` | An objective that is not rejected gets `.ok none` exactly when the problem has no feasible point. |
| `optimizeFurther_error` | The only error is running out of fuel. |
| `optimizeFurther_terminates` | Some amount of fuel gives an answer. |

`IsOptimal`, `IsUnbounded`, `Feasible` and `Mentions` are the definitions of
`Spec.lean`, for the problem that was solved. The fuel of the further run,
`fuel'`, need not be the fuel of the first, and more fuel keeps an answer
(`optimizeFurther_eq_ok_of_le`). The result of `twoPhaseSimplexTotal` is such
a `result`, for some fuel (`exists_fuel_twoPhaseSimplex_eq_ok`). These nine
theorems depend on the same three axioms, and `Test/Axioms.lean` checks that
too, as it does for `optimizeFurther_of_mem_objectiveResults` below.

The theorems have no hypothesis on the objective, because the check is inside
the function. `Proofs/FurtherObjective.lean` has the theorems about the three
steps without the check: `twoPhaseSimplex_further_optimal`,
`twoPhaseSimplex_further_keys` and `twoPhaseSimplex_further_unbounded`. They
take the check as a hypothesis,
`∀ var, var ∈ obj.objective → var ∈ result.originalVars`, and are there for a
caller who puts the steps together in another way. The hypothesis is needed:
a variable the problem never had has no transform, and its id may be one the
solver gave to a variable of its own. `twoPhaseSimplex_transforms_originalVars`
says what the two stored values are: the transforms `preprocess` generated
and `collectAllVars` of the problem.

`optimizeFurtherTotal`, in `Solver/Total.lean`, is `optimizeFurther` with no
fuel argument, for a result of `twoPhaseSimplexTotal`. It runs
`optimizeFurther` with fuel 1, 2, 4, … and returns the first answer, which
`optimizeFurther_terminates` says exists. That answer is the one
`optimizeFurther` gives (`optimizeFurtherTotal_agrees`), so it is true:
`optimizeFurtherTotal_optimal`, `_keys`, `_unbounded`, `_infeasible`,
`_notOriginalVars`, `_rejects_iff` and `_no_outcome_iff` are the first seven
theorems of the table for this function. `optimizeFurtherTotal_outcome_iff`
adds that an outcome is given exactly for an objective over the variables of
a problem that has a feasible point. `Test/Axioms.lean` checks their axioms as
well.

## What is not proved

- **Running time.** No bound is proved on the fuel a problem needs or on the
  time the solver takes. The only bound in the proofs is `2 ^ N` pivots for
  one run of the pivoting loop on a dictionary whose variables are below `N`
  (`simplexPivot_terminates_of_varsBelow`). It is enough to prove
  termination and says nothing about running time.
- **Which optimal point.** When several points are optimal, nothing says
  which one is reported.
- **The contents of `feasibleSystem`.** `Sound` claims nothing about it beyond
  whether it is `none` or `some`, and nothing about `transforms` and
  `originalVars`. What is proved of the three is in "A further objective".
- **Which outcome a new objective gets.** The theorems of "A further
  objective" say that the answer of `optimizeFurther` is true and that one is
  given. For an objective that the first call already had, the outcome is the
  one the result holds (`optimizeFurther_of_mem_objectiveResults`). For a new
  objective nothing says that the outcome is the one a call with every
  objective reports: when several points are optimal, it could be another of
  them. That it is the same is tested, in the Haskell tests, and not proved.
- **Agreement with the Haskell library.** It is tested; see the next section.

## Agreement with the Haskell library

This is tested, not proved.

The test files hold 468 guards (391 in `Test/TwoPhase.lean`, 77 in
`Test/Util.lean`), made from 438 recorded runs of the Haskell library. A
guard calls a Lean function on the arguments of a run and compares the
result with what the run printed. Fuel is the exception, since the Haskell
has none. For 10 runs the fuel is taken from the pivots the Haskell logged,
and 30 further guards check that one unit less gives no answer and that more
fuel changes nothing.

The GHCi scripts and their recorded output are in `Test/haskell-expected/`,
next to `gen_tests.py`, the script that writes `Test/TwoPhase.lean` from the
output. `Test/haskell-expected/two-phase/README.md` says how to run the
scripts again and compare. The runs were recorded with the Haskell library at
the code of the commit named at the top.

These are the known differences. Variable ids are `Nat`; the Haskell has
`Natural`. Division by zero gives 0 where the Haskell throws, so no guard has
such an input: there is no Haskell value to compare with. The Lean functions
that pivot take a fuel argument, which the Haskell does not have, and return
`.outOfFuel` when it is too small. Where the Haskell calls `error`, the Lean
returns `.impossible` with the fixed text of the message; `twoPhaseSimplex`
itself never does (`twoPhaseSimplex_error`), and nor does `optimizeFurther`
on a result of it (`optimizeFurther_error`). A direct call of
`optimizeFeasibleSystem` does, as the Haskell does, for an objective that has
a nonzero coefficient on a slack, artificial or objective variable id of the
feasible system. `optimizeFurther` returns the Haskell's `Either` as an
`Except` inside the `Except` of the fuel: `.ok (.error _)` is a `Left`, and
`.ok (.ok _)` a `Right`.

`Test/Total.lean` has 25 more guards. They run `twoPhaseSimplexTotal`, and
`optimizeFurtherTotal` on its result, on cases that `Test/gen_total_tests.py`
copies from `Test/TwoPhase.lean`.

## What you have to trust

To believe the end result you have to read and agree with:

- `Linear/Simplex/Spec.lean` and `Linear/Simplex/SpecTermination.lean`, which
  say what the theorems mean;
- `Linear/Simplex/Types.lean`, the types the specification is written with.
  They are built on `Rat`, `Std.TreeMap` and `Std.TreeSet` of Lean's standard
  library.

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
the file, and a guard that is false fails the build. `Test/Axioms.lean` is
built with them: it fails the build when one of the theorems named under
"What is proved" depends on an axiom other than the three.

With `elan` installed, `lake build` and `lake build Test` do the same without
nix.

`.github/workflows/ci.yml` runs both builds on every pull request and on
every push to `master`. It installs `elan`, which installs the pinned
toolchain, and runs `lake build --wfail` and `lake build Test --wfail`. With
`--wfail` a warning fails the build. A proof with `sorry` in it gives only a
warning, so without the flag it would pass.

To have Lean's kernel check the compiled declarations once more, without the
elaborator, run `leanchecker` on each module after a build. It comes with the
toolchain.

```
for m in $(find Linear -name '*.lean' | sed 's/\.lean$//' | tr / .); do
  nix develop -c lake env leanchecker "$m" || echo "FAILED $m"
done
```

The loop gives it one module per call. Given the root module `Linear`, or
several proof modules in one call, the `leanchecker` of this toolchain
crashes.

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
  Solver/Total.lean            twoPhaseSimplexTotal, optimizeFurtherTotal and the theorems about them
  Proofs/                      the proofs
Test/                          the tests
Test/haskell-expected/         the recorded runs of the Haskell library the tests are made from
.github/workflows/ci.yml       the build and the tests, run for every pull request
```

In `Proofs/`, start with the module comments of `Sound.lean`,
`Termination.lean` and `Bland.lean`. Each says what its file proves, what it
does not, and how the proof is organised.

## Licence

BSD-3-Clause, the same as the Haskell library. See `LICENSE`.
