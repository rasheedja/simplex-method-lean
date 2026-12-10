# Implementation report: termination spec, round 1 changes

All three steps of `impl-brief.md` are done. The build passes with `Var := Int`
and with `Var := Nat`, with no errors, no warnings, no `sorry` and no new
`axiom`. No git writes were made.

Files touched:

| File | Change |
| --- | --- |
| `Linear/Simplex/SpecTermination.lean` | findings 1, 3, 4 |
| `Linear/Simplex/SpecTerminationSanity.lean` | new, from `scratch/Facts.lean` (finding 2) |
| `Linear.lean` | one import line added |

`Types.lean` was switched to `abbrev Var := Nat` for the check and switched
back; it has no diff. `Spec.lean` and `SpecSanity.lean` were not touched.

## Things to check

Three places where I chose something the brief did not spell out.

1. **Where the new header sentence went.** It is a paragraph of its own at the
   end of the header, after the finding 4 text: "The end result of the project
   is `Sound` of a total solver (`TotalSolver`, at the end of this file), and
   `Correct` of the fueled solver is the step towards it."
2. **Finding 4 text is rewrapped.** The words are exactly the reviewer's; the
   line breaks differ because the sentence starts mid-line in the header.
3. **`#eval` became `#guard` in the sanity file.** `Facts.lean` ended with
   three `#eval`s that print 0, 0 and 8. In a library module those would print
   on every build, and nothing would fail if the numbers changed. `#guard` runs
   the same compiled functions, is silent, and fails the build on a wrong
   result. I confirmed it does fail: the same guard with `== 7` in place of
   `== 8` gives "did not evaluate to `true`".

## Final text of `SpecTermination.lean`

`Terminates`, `FuelMonotone` and the fields of `Correct` are unchanged.

```lean
import Linear.Simplex.Spec

/-!
# Specification: termination

`Spec.lean` says every answer is true. This file says an answer is always
given. Like `Spec.lean` it contains no algorithm and no proofs, and is meant
to be read and agreed with by a human.

The solver takes a fuel budget (a bound on the number of pivots in each
descent) and returns `none` when it gives no answer. It gives no answer when
the fuel runs out, or when it reaches a state the Haskell treats as impossible
(an `error` call). So "some amount of fuel yields an answer" rules out both an
endless run and an impossible state in the run that answers. A solver built
like the port reaches no impossible state with less fuel either, because a run
with less fuel is the same run cut short; that is a theorem about the port, not
part of this specification.

The end result of the project is `Sound` of a total solver (`TotalSolver`, at
the end of this file), and `Correct` of the fueled solver is the step towards
it.
-/

namespace Linear.Simplex

/-- A solver that takes a fuel budget first. -/
abbrev FueledSolver := Nat → Solver

/-- For every problem there is an amount of fuel with which the solver answers. -/
def Terminates (solve : FueledSolver) : Prop :=
  ∀ domainMap objs constraints, ∃ fuel result,
    solve fuel domainMap objs constraints = some result

/-- An answer does not change when more fuel is given. -/
def FuelMonotone (solve : FueledSolver) : Prop :=
  ∀ domainMap objs constraints fuel fuel' result,
    solve fuel domainMap objs constraints = some result →
    fuel ≤ fuel' →
    solve fuel' domainMap objs constraints = some result

/-- Total correctness: with enough fuel the solver answers every problem, more
fuel never changes an answer, and every answer is true.

Not claimed: how much fuel is enough. The amount may depend on the problem and
no bound on it is given, so this says nothing about running time. -/
structure Correct (solve : FueledSolver) : Prop where
  /-- Every answer is true, whatever the fuel. -/
  sound : ∀ fuel, Sound (solve fuel)
  /-- Every problem gets an answer for some amount of fuel. -/
  terminates : Terminates solve
  /-- More fuel never changes an answer. -/
  monotone : FuelMonotone solve

/-- A solver that answers every problem: no fuel and no `none`. -/
abbrev TotalSolver :=
  VarDomainMap → List ObjectiveFunction → List PolyConstraint → SimplexResult

/-- A total solver, seen as a `Solver` that always answers. `Sound` of this is
total correctness: an answer is always given, and it is true. -/
def TotalSolver.toSolver (solve : TotalSolver) : Solver :=
  fun domainMap objs constraints => some (solve domainMap objs constraints)

end Linear.Simplex
```

## Declarations in `SpecTerminationSanity.lean`

Namespace `Linear.Simplex.SpecTerminationSanity`. It imports
`SpecTermination` and `SpecSanity` (for `sound_none` and
`not_sound_alwaysInfeasible`). Statements and proofs are those of `Facts.lean`,
unchanged. The header follows `SpecSanity.lean`: what the file is, how to read
it, contents.

| Section | Declarations |
| --- | --- |
| One answer per problem | `answer_unique`, `correct_exactly_one_answer`, `correct_eventually_constant` |
| Wrong solvers are rejected | `not_terminates_never`, `sound_and_monotone_never`, `terminates_and_monotone_alwaysInfeasible`, `not_correct_alwaysInfeasible` |
| What a correct solver can be turned into | `sound_of_answers_subset`, `delay` (def), `correct_delay`, `evenOnly` (def), `evenOnly_sound_terminates_not_monotone` |
| "There is a bound" says nothing more than `Terminates` | `terminates_iff_exists_bound` |
| From a correct fueled solver to a total one | `sound_of_answers_from`, `firstFrom` (def), `totalOf` (def), `totalOf_is_an_answer`, `sound_totalOf`, `totalOf_agrees`, `totalByDoubling` (def), `totalByDoubling_is_an_answer`, `sound_totalByDoubling`, `totalByDoubling_eq_totalOf`, `correct_of_sound_total` |
| The searches run | `toy` (def), `toy_terminates`, `toy_monotone`, three `#guard`s |

That is 21 theorems and 6 definitions, every one that `Facts.lean` has about
the spec.

## Left out or changed from `Facts.lean`

- **`TotalSolver` and `TotalSolver.toSolver`**: left out, because they now live
  in `SpecTermination.lean`. The sanity file uses those.
- **Anything about the port**: `Facts.lean` has none (no import, no mention),
  so nothing was removed on that account. The sanity file does not import or
  name the port.
- **The nine `#print axioms` lines at the end**: left out, as `SpecSanity.lean`
  has none and they would print on every build. Results are below.
- **`#eval` to `#guard`**: see "Things to check", item 3.
- **Comments only**: "Asked in the brief: ..." openers reworded to plain
  statements, the build instruction dropped, and one-line doc comments added to
  five theorems and one definition that had none (`sound_and_monotone_never`,
  `not_correct_alwaysInfeasible`, `terminates_iff_exists_bound`,
  `totalByDoubling_is_an_answer`, `sound_totalByDoubling`, `toy`).

## Build results

`nix develop -c lake build` from the worktree root.

| `abbrev Var` | Result |
| --- | --- |
| `Int` (this branch) | `Build completed successfully (14 jobs).` No warnings. |
| `Nat` (temporary) | `Build completed successfully (14 jobs).` All six modules rebuilt, no warnings. |
| `Int` (restored) | `Build completed successfully (14 jobs).` No warnings. |

The only other output was nix's own "Git tree is dirty" notice.

## `#print axioms`

Run from a file outside the project that imports `Linear`. Same output under
both `Var` types.

```
'Linear.Simplex.SpecTerminationSanity.answer_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Linear.Simplex.SpecTerminationSanity.sound_totalByDoubling' depends on axioms: [propext, Classical.choice, Quot.sound]
'Linear.Simplex.SpecTerminationSanity.correct_of_sound_total' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Four more, same three standard axioms each: `correct_delay`,
`evenOnly_sound_terminates_not_monotone`, `terminates_iff_exists_bound`,
`totalOf_agrees`.
