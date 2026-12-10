Reviewed commit: 9093a20 plus uncommitted SpecTermination.lean

Verdict: changes needed

`Terminates`, `FuelMonotone` and `Correct` are right as they stand. Nothing in
the three definitions should change. They are true of the algorithm as far as
I can tell, and one of the three fields of `Correct` is already proved for the
real port (`Port.lean`, `solve_fuelMonotone`).

The changes are additions. State the end result on a total solver, with
`Correct` as the stepping stone (finding 1), and put a file of checked facts
beside the spec as before (finding 2). Findings 3 and 4 are doc comments.

Evidence is under `docs/process/termination-spec/scratch/` (`README.md` there
says how to build each file). Every Lean file compiles with no errors, no
warnings, no `sorry`, and only the standard axioms.

| File | What it shows |
| --- | --- |
| `Facts.lean` | What `Correct` implies and rejects, as definitions: one answer per problem, wrong solvers rejected, no fuel bound implied, a sound total solver for free |
| `Port.lean` | About the real port (cb16cfc): it satisfies `FuelMonotone`; "never an impossible state, at any fuel" follows from `Terminates`; fuel needed grows with the problem; Chvátal's cycling example terminates |
| `Compose.lean` | The two together: what is left to prove for a sound total port |
| `PortFuzz.lean`, `portfuzz-results.txt` | 430,000 random problems through the port: every one answered, none out of fuel, none "impossible" |

## Findings

### 1. should-fix. Make the final theorem about a total solver; keep `Correct` as the step towards it

Definition: `Correct` (its role, not its content).

`Correct` is the right statement about the fueled port. It is not the smallest
statement of the result a user wants. A solver with no fuel argument and no
`none` in its type, proved `Sound`, says the same thing and needs no new
concept: "an answer is always given" is the type, "it is true" is `Sound`. The
reader then has nothing about fuel to agree with. No quantifier order, no
monotonicity, no two kinds of `none`.

It costs nothing beyond `Correct`:

- `Facts.lean`, `totalByDoubling`: from any fueled solver with `Terminates` and
  `FuelMonotone`, a total solver that tries fuel 1, 2, 4, ... and returns the
  first answer. It is an ordinary computable function; the `#eval`s at the end
  of the file run it. The termination proof is only what convinces Lean that
  the search stops. `totalOf` is the same with fuel 0, 1, 2, ...
- `sound_totalByDoubling`: `Correct solve` implies the total solver is `Sound`.
- `totalOf_agrees`, `totalByDoubling_eq_totalOf`: it returns exactly the answer
  the fueled solver gives, whatever fuel that one was run with.
- `correct_of_sound_total`: conversely, a sound total solver is a `Correct`
  fueled solver that ignores its fuel. So the two formulations have the same
  content.
- `Compose.lean`, `port_total_sound`: for the real port, the total solver is
  sound given exactly two hypotheses, `∀ fuel, Sound (solve fuel)` and
  `Terminates solve`. The third field is already proved.

Any caller of a fueled solver ends up writing this retry loop. `totalByDoubling`
is that loop with the proof that it stops attached. It restarts from scratch at
each fuel. There are about log₂(fuel needed) restarts, and none costs more than
the run that answers, since each is that run cut short. In the fuzz runs fuel
32 was always enough.

Proposed change: add two definitions to `SpecTermination.lean`, after `Correct`.

```lean
/-- A solver that answers every problem: no fuel and no `none`. -/
abbrev TotalSolver :=
  VarDomainMap → List ObjectiveFunction → List PolyConstraint → SimplexResult

/-- A total solver, seen as a `Solver` that always answers. `Sound` of this is
total correctness: an answer is always given, and it is true. -/
def TotalSolver.toSolver (solve : TotalSolver) : Solver :=
  fun domainMap objs constraints => some (solve domainMap objs constraints)
```

And plan the last two theorems of the project as these (the definition lives
with the proofs, not in the spec; `firstFrom` and `totalByDoubling` can be
lifted from `Facts.lean`):

```lean
def twoPhaseSimplexTotal : TotalSolver :=
  totalByDoubling solve solve_terminates solve_fuelMonotone

theorem twoPhaseSimplexTotal_sound : Sound twoPhaseSimplexTotal.toSolver

theorem twoPhaseSimplexTotal_agrees :
    solve fuel domainMap objs constraints = some result →
    twoPhaseSimplexTotal domainMap objs constraints = result
```

Add a sentence to the header of `SpecTermination.lean` saying which statement
is the end result and which is the step.

### 2. should-fix. A file of checked facts beside this spec too

Definition: all of them.

Same reasoning as for `SpecSanity.lean`. `Facts.lean` is that file. Besides
the total solver of finding 1 it contains:

- `answer_unique`, `correct_exactly_one_answer`,
  `correct_eventually_constant`: a correct solver has exactly one answer per
  problem and gives it from some fuel on.
- `not_terminates_never`: a solver that ignores its fuel and never answers is
  sound and monotone (`sound_and_monotone_never`) and is rejected by
  `Terminates`.
- `not_correct_alwaysInfeasible`: a solver that answers "infeasible" at once
  terminates and is monotone (`terminates_and_monotone_alwaysInfeasible`) and
  is rejected by `sound`.
- `evenOnly_sound_terminates_not_monotone`: a correct solver made to answer
  only on even fuel is still sound and still terminates, and is rejected by
  `monotone`. So each of the three fields rejects something the other two
  accept.
- `correct_delay`: see finding 3.
- `terminates_iff_exists_bound`: see "Too weak" below.

Proposed change: add it as `Linear/Simplex/SpecTerminationSanity.lean`, with
the header and namespace style of `SpecSanity.lean`. Lift
`simplexPivot_refines`, `twoPhaseSimplex_refines`, `solve_fuelMonotone` and
`only_error_is_outOfFuel` from `Port.lean` into the proof development on the
port's branch; they are not facts about the spec.

### 3. nit. `Correct` should say that it gives no bound on the fuel

Definition: `Correct` (doc comment).

`Facts.lean`, `correct_delay`: take any correct solver and any function `wait`
of the problem, computable or not, growing as fast as one likes. The solver
that refuses to answer below fuel `wait problem` is still `Correct`. So
`Correct` says an answer comes, and nothing about when. That is the right
strength (see "Too weak"), but a reader should not have to work it out.

Proposed change:

```lean
/-- Total correctness: with enough fuel the solver answers every problem, more
fuel never changes an answer, and every answer is true.

Not claimed: how much fuel is enough. The amount may depend on the problem and
no bound on it is given, so this says nothing about running time. -/
```

### 4. nit. The header should say which run "rules out an impossible state" is about

Definition: header comment.

The header's last sentence is true of the run that answers. With less fuel,
`none` could in these terms be either kind of failure, which is the doubt the
brief raises. For the port the doubt has an answer: `Port.lean`,
`only_error_is_outOfFuel`, proves that if `solve` satisfies `Terminates`, then
at every amount of fuel the only error `twoPhaseSimplex` reports is
`outOfFuel`. A run with less fuel is the same run cut short
(`twoPhaseSimplex_refines`).

Proposed change: replace the last sentence of the header with

```
So "some amount of fuel yields an answer" rules out both an endless run and an
impossible state in the run that answers. A solver built like the port reaches
no impossible state with less fuel either, because a run with less fuel is the
same run cut short; that is a theorem about the port, not part of this
specification.
```

## The questions in the brief

### Too weak

**Is `∃ fuel` enough?** Yes. I considered demanding a bound and advise
against it, for three reasons.

- A caller does not need one. Finding 1 gives a total function without it.
- It cannot be demanded inside the proposition. `Facts.lean`,
  `terminates_iff_exists_bound`: "there is a function giving enough fuel for
  each problem" is equivalent to `Terminates`, because a Lean function need not
  be computable. A bound a caller can compute has to be a named definition
  that the theorem mentions.
- Naming one makes the proof harder for no gain in trust. The proof of
  `∃ fuel` can use "the number of candidate bases of the dictionary at hand".
  A closed formula in terms of the caller's problem means also counting
  columns through the transforms, the slack variables and the artificial
  variables.

If the owner later wants a statement about cost, it can be a separate theorem
that leaves `Correct` alone, with the bound as a parameter so that the spec
names no algorithm:

```lean
/-- The solver answers every problem when given the fuel `bound` computes. -/
def TerminatesWithin
    (bound : VarDomainMap → List ObjectiveFunction → List PolyConstraint → Nat)
    (solve : FueledSolver) : Prop :=
  ∀ domainMap objs constraints, ∃ result,
    solve (bound domainMap objs constraints) domainMap objs constraints = some result
```

**Can a solver a user would not call terminating satisfy `Correct`?** Not in
the sense of stopping: any solver that can be run and satisfies `Correct`
yields a total function (finding 1). In the sense of time, yes
(`correct_delay`), and no statement short of a complexity bound would change
that. The simplex method is exponential in the worst case anyway.

**Does `Correct` pin down a unique answer?** Yes, proved: `answer_unique`.
`FuelMonotone` alone does it, by comparing both runs with the larger fuel.
"Unique" means this solver gives one answer per problem. It does not mean all
correct solvers agree; two may report different optimal points.

**Should "impossible states are never reached" be its own statement?** No.
In terms of `Solver` it cannot be stated, and nothing a caller of `solve` can
observe depends on it. For the function that does distinguish the two
failures, it is a corollary of `Terminates` (finding 4). I would prove that
corollary on the port's branch, because it is word for word what the owner
asked for, but it does not belong in the spec.

### Too strong

**Non-termination.** None found, and I see no structural reason for any.
`simplexPivot` is the textbook dictionary method with Bland's rule: least
index among positive objective coefficients enters, least index among the
minimum-ratio rows leaves, the objective row is kept out of the ratio test,
ties are decided by exact rational equality. Every dictionary it is given is
feasible: the phase-one start by construction, the phase-two start because
`removeArtificialBasics` only pivots on rows with constant 0. Evidence:

- `Port.lean`: Chvátal's example, on which the largest-coefficient rule cycles
  forever, is solved by the port with fuel 8, at the right optimum.
- `portfuzz-results.txt`: 400,000 random problems with up to 4 variables and 7
  constraints, and 30,000 with up to 8 and 14. Every one answered. Fuel 16 was
  always enough for the first set and fuel 32 for the second.
- Round 1 of the spec review: 8.5 million problems through the Haskell, none
  taking more than 5 seconds.

**`error` calls.** None reachable that I can find. The port has nine
`throw (.impossible ..)` sites. Seven cannot be reached because of the shape
of the data, two because of an inequality:

| Site | Why it cannot be reached |
| --- | --- |
| `pivot`, leaving variable not in the dictionary; entering variable not in its row | Both callers take the leaving variable from the dictionary's own rows and the entering variable from that row's keys (`ratioTest`, `removeBasic`) |
| `simplexPivot`, objective row missing | Both callers insert it. A pivot keeps it: the objective variable never leaves (the ratio test skips it) and never enters (it is in no row, being a fresh id) |
| `runPhaseOne`, objective row missing after phase one | Same |
| `toTableauRow`, basic variable not in its own row | `withSlackVar` has just inserted it |
| `toTableauRow`, not an equation (two sites) | `toStandardEquation` produces only equations |
| `runPhaseOne`, objective constant positive | The phase-one objective is minus the sum of the artificial variables, so its constant is minus the sum of the basic artificials' constants, each at least 0 in a feasible dictionary |
| `removeBasic`, artificial basic variable nonzero | Reached only when that constant is 0. A sum of non-negative numbers that is 0 has every term 0. The pivots `removeBasic` makes in between are on rows with constant 0 and change no constant |

The fuzz runs agree: no `.impossible` in 430,000 problems through the port,
no `error` in 8.5 million through the Haskell.

**Is `FuelMonotone` true of the port?** Yes, proved: `Port.lean`,
`solve_fuelMonotone`. The proof is `simplexPivot_refines` (induction on the
fuel: with more fuel the outcome is the same unless the first run was out of
fuel), carried through `runPhaseOne`, `optimizeFeasibleSystem`, the `mapM`
over objectives and `twoPhaseSimplex`. It works because fuel is consulted only
at the entry of `simplexPivot` and no error is ever caught.

What I did not prove: `Terminates` for the port. That is the project.

### Says something other than intended

No. `Terminates` reads `∀ problem, ∃ fuel result`, so the fuel may depend on
the problem, and it has to. `Port.lean` evaluates the least sufficient fuel on
`box n` (maximise `x₁ + ... + xₙ`, each `xᵢ ≤ 1`) for `n` from 0 to 8: it is
`n + 1`. With the quantifiers the other way round the statement would be false
for the port.

`FuelMonotone` and `sound` have the quantifiers their comments describe.
`sound` holds at every fuel including too little, where it is vacuous. There
is no coercion and no arithmetic in the file.

### Design

**Is `Correct` the right top-level statement?** For the fueled port, yes. As
the end result, finding 1.

**Should `sound` live in `Correct`?** Yes. Without it the other two fields
accept a solver that answers "infeasible" to everything
(`terminates_and_monotone_alwaysInfeasible`), so a structure called `Correct`
has to include it. It also makes the step to the total solver one line.

**Should `monotone` be there?** Yes. It is not implied by the other two
(`evenOnly_sound_terminates_not_monotone`), it is what makes "give it more
fuel" safe advice, and it is what gives one answer per problem.

### Provability

Nothing in the statement makes the proof harder than the mathematics
requires. `∃ fuel` is the weakest useful form: any bound will do. What the
proof of `Terminates solve` needs:

1. **`simplexPivot` stops on every dictionary it is handed.** Three parts.
   - The invariants from the soundness proof: a pivot keeps the dictionary
     well formed, feasible and with the same solutions.
   - Bland's argument that no basis occurs twice in a run. This is the hard
     part, likely the largest single argument in the project. It evaluates the
     equations at a point that is not feasible (the entering variable set to
     an arbitrary `y`, with some basic variables then negative). So **the
     lemma "a pivot preserves the solutions" must be stated for all
     assignments, with no sign condition**. If the soundness proof states it
     only for non-negative points it will have to be redone.
   - Finiteness. Every basis of a run is a set of variables of the starting
     dictionary, and the run's bases are distinct, so the run is no longer
     than the list of candidate bases. Core has the counting step
     (`List.Nodup.length_le_of_subset`). It has no `List.sublists`, so the
     list of candidates has to be written by hand, about ten lines. Mathlib is
     not needed for this, though `linarith` and `ring` would shorten the
     algebra in Bland's argument.
2. **The nine `.impossible` sites are unreachable.** The table above. Seven
   are lookups after inserts. The two with content use facts the soundness
   proof of "infeasible" needs anyway: phase-one dictionaries stay feasible,
   and the objective row equals minus the sum of the artificial variables on
   every solution.
3. **Assembly.** Phase one makes one call of `simplexPivot` and phase two one
   per objective, all with the same fuel. Take the largest fuel any of them
   needs; `simplexPivot_refines` in `Port.lean` is the lemma that lifts each
   call to it.

One thing outside the Lean: the proof will be specific to Bland's rule. The
Haskell repository has an unmerged branch `perf/dantzig-entering` ("use the
Dantzig entering rule with a Bland fallback"). If that lands and is mirrored,
part 1 changes, and whether it still holds depends on when the fallback takes
over. Chvátal's example in `Port.lean` is the test to run against it.
