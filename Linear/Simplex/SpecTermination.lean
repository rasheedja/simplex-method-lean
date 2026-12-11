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
