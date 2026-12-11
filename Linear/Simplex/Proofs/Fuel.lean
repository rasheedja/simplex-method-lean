import Linear.Simplex.SpecTermination
import Linear.Simplex.Solver.TwoPhase
import Linear.Simplex.Proofs.ExceptLemmas

/-!
# More fuel never changes an answer

`simplexPivot` recurses on a fuel budget and reports `.outOfFuel` when it is
used up; every function that reaches it takes the fuel as its first argument.
This file proves that the fuel only decides whether a run is cut short: a run
with more fuel has the same outcome, unless the run with less fuel ran out.

The results for the specification (`SpecTermination.lean`):

* `solve_fuelMonotone : FuelMonotone solve`, the `monotone` field of `Correct`.
* `only_error_is_outOfFuel`: if `solve` terminates, then with every amount of
  fuel the only error `twoPhaseSimplex` reports is `.outOfFuel`. No run, long
  or short, reaches a state the Haskell treats as impossible.

## The design

`Refines a b` says that `b` is the outcome `a` given more fuel: `a = b`, or `a`
is `.error .outOfFuel`. It covers answers and "impossible" errors in one
statement, and it goes through a `do` block with no case analysis on the error:
`Refines.bind` for `>>=`, `Refines.refl` for a step that takes no fuel,
`mapM_refines` for `List.mapM`. Each fueled function `f` has a theorem
`f_refines`, proved by following the shape of its `do` block with those three.
A new fueled function should get its `f_refines` the same way.

Later proofs mostly want the plain consequences and not `Refines` itself:

* `f_eq_ok_of_le`: an answer with `fuel` is the answer with any `fuel' ≥ fuel`.
  A termination proof uses these to bring runs that each answer with their own
  fuel to one common amount.
* `Refines.eq_ok`, `Refines.eq_impossible`, `Refines.eq_outOfFuel`: the general
  forms, for an outcome the list above does not cover; for example
  `(runPhaseOne_refines hle reservedVars system).eq_impossible h`.

## Contents

* `Refines` and its general lemmas.
* The fuel equations of `simplexPivot`: fuel 0, the unfolding of `fuel + 1`,
  and the four cases of that unfolding as conditional equations.
* `f_refines` for the eight fueled functions, `simplexPivot` to
  `twoPhaseSimplex`.
* `f_eq_ok_of_le` for the same eight, and `impossible_persists`.
* `solve`: `solve_eq_some_iff`, `solve_fuelMonotone`,
  `twoPhaseSimplex_ok_unique`, `only_error_is_outOfFuel`.

## Conventions

* In `f_refines` and `f_eq_ok_of_le` the two amounts of fuel are implicit and
  `hle : fuel ≤ fuel'` is the first explicit argument. `f_refines` then takes
  the arguments of `f` explicitly, since nothing else fixes them;
  `f_eq_ok_of_le` takes them from its hypothesis.
* Nothing here is `@[simp]`: every lemma has a hypothesis or unfolds a solver
  function, and is meant to be named.
* `Terminates solve` itself is not proved here, and nothing in this file says
  what an answer means.
-/

namespace Linear.Simplex

set_option autoImplicit false

universe u

open Std

/-! ## `Refines` -/

section Refines

/-- `b` is `a` given more fuel: the same outcome, unless `a` ran out of fuel.

The relation is not symmetric: the run with less fuel goes on the left. It says
nothing about `b` when `a` ran out of fuel, so `Refines (.error .outOfFuel) b`
holds for every `b`. What it does say is in `Refines.eq_ok`,
`Refines.eq_impossible` and `Refines.eq_outOfFuel`. -/
def Refines {α : Type} (a b : Except SolverError α) : Prop := a = b ∨ a = .error .outOfFuel

/-- A run that ran out of fuel is refined by any outcome at all. -/
example : Refines (.error .outOfFuel : Except SolverError Nat) (.ok 0) := Or.inr rfl

/-- The relation is not symmetric: an answer is not refined by running out. -/
example : ¬ Refines (.ok 0 : Except SolverError Nat) (.error .outOfFuel) := by
  rintro (h | h) <;> cases h

/-- An outcome refines itself. This is the rule for a step that takes no fuel. -/
theorem Refines.refl {α : Type} (a : Except SolverError α) : Refines a a := Or.inl rfl

/-- `Refines` goes through a bind: if the first steps are related, and the rest
is related for every value the first step can give, the whole is related. This
is the rule for a `do` block; a proof of `f_refines` applies it once per `←`. -/
theorem Refines.bind {α β : Type} {a b : Except SolverError α}
    {k k' : α → Except SolverError β} (hab : Refines a b) (hk : ∀ x, Refines (k x) (k' x)) :
    Refines (a >>= k) (b >>= k') := by
  rcases hab with rfl | rfl
  · cases a with
    | error e =>
      rw [error_bind, error_bind]
      exact Refines.refl _
    | ok x =>
      rw [ok_bind, ok_bind]
      exact hk x
  · rw [error_bind]
    exact Or.inr rfl

/-- `Refines` goes through `List.mapM`: if the step with less fuel is refined by
the step with more on every input, so is the whole run. This is the rule for
`optimizeAllObjectives`. -/
theorem mapM_refines {α : Type u} {β : Type} {g g' : α → Except SolverError β}
    (h : ∀ x, Refines (g x) (g' x)) (l : List α) : Refines (l.mapM g) (l.mapM g') := by
  induction l with
  | nil =>
    rw [List.mapM_nil, List.mapM_nil]
    exact Refines.refl _
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons]
    exact Refines.bind (h x) (fun _ => Refines.bind ih (fun _ => Refines.refl _))

/-- An answer is kept: if the run with less fuel answered, the run with more
fuel gives the same answer. The consequence of `Refines` that is used most. -/
theorem Refines.eq_ok {α : Type} {a b : Except SolverError α} (h : Refines a b) {r : α}
    (ha : a = .ok r) : b = .ok r := by
  rcases h with rfl | h
  · exact ha
  · rw [ha] at h
    cases h

/-- An "impossible" error is kept: more fuel does not make it go away. -/
theorem Refines.eq_impossible {α : Type} {a b : Except SolverError α} (h : Refines a b)
    {m : String} (ha : a = .error (.impossible m)) : b = .error (.impossible m) := by
  rcases h with rfl | h
  · exact ha
  · rw [ha] at h
    cases h

/-- The other direction: if the run with more fuel ran out, so did the run with
less. -/
theorem Refines.eq_outOfFuel {α : Type} {a b : Except SolverError α} (h : Refines a b)
    (hb : b = .error .outOfFuel) : a = .error .outOfFuel := by
  rcases h with rfl | h
  · exact hb
  · exact h

/-- `Refines` is transitive: fuel can be raised in two steps. -/
theorem Refines.trans {α : Type} {a b c : Except SolverError α} (hab : Refines a b)
    (hbc : Refines b c) : Refines a c := by
  rcases hab with rfl | h
  · exact hbc
  · exact Or.inr h

end Refines

/-! ## The fuel equations of `simplexPivot`

`simplexPivot` is the one function that consumes fuel. These are its two
defining equations in a form a proof can rewrite with, and the four cases of
the second as conditional equations. A proof about a pivot step should use
them and not unfold `simplexPivot`. -/

section SimplexPivot

/-- With no fuel `simplexPivot` reports that it ran out, whatever the
dictionary. The base case of an induction on the fuel. -/
theorem simplexPivot_zero (v : Var) (d : Dict) : simplexPivot 0 v d = .error .outOfFuel := rfl

/-- One step of `simplexPivot`: the objective row is looked up, the entering
variable is chosen, the ratio test chooses the leaving variable, and the rest
of the run is a bind after the pivot, with one unit of fuel less. The
right-hand side ends in `>>=` so that `bind_eq_ok` takes the last case apart.
To rewrite forwards in a known case, use one of the four lemmas below. -/
theorem simplexPivot_succ (fuel : Nat) (v : Var) (d : Dict) :
    simplexPivot (fuel + 1) v d =
      match d[v]? with
      | none => .error (.impossible "simplexPivot: objective row missing from the dictionary")
      | some objectiveRow =>
        match (objectiveRow.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? with
        | none => .ok (some d)
        | some pivotNonBasicVar =>
          match simplexPivot.ratioTest v d pivotNonBasicVar with
          | none => .ok none
          | some pivotBasicVar =>
            pivot pivotBasicVar pivotNonBasicVar d >>= simplexPivot fuel v := by
  rw [simplexPivot]
  cases d[v]? with
  | none => rfl
  | some objectiveRow =>
    dsimp only
    cases (objectiveRow.varMapSum.filter (fun _ coeff => decide (coeff > 0))).minKey? with
    | none => rfl
    | some pivotNonBasicVar =>
      dsimp only
      cases simplexPivot.ratioTest v d pivotNonBasicVar <;> rfl

/-- A step of `simplexPivot` on a dictionary without the objective row: the
"impossible" error. -/
theorem simplexPivot_succ_of_missing {fuel : Nat} {v : Var} {d : Dict} (h : d[v]? = none) :
    simplexPivot (fuel + 1) v d
      = .error (.impossible "simplexPivot: objective row missing from the dictionary") := by
  rw [simplexPivot_succ, h]

/-- A step of `simplexPivot` when no coefficient of the objective row is
positive: the dictionary is optimal and is returned unchanged. -/
theorem simplexPivot_succ_of_optimal {fuel : Nat} {v : Var} {d : Dict} {row : DictValue}
    (h : d[v]? = some row)
    (hopt : (row.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? = none) :
    simplexPivot (fuel + 1) v d = .ok (some d) := by
  rw [simplexPivot_succ, h]
  dsimp only
  rw [hopt]

/-- A step of `simplexPivot` when `e` enters and the ratio test finds no row
that limits it: the objective is unbounded. -/
theorem simplexPivot_succ_of_unbounded {fuel : Nat} {v : Var} {d : Dict} {row : DictValue}
    {e : Var} (h : d[v]? = some row)
    (he : (row.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? = some e)
    (hr : simplexPivot.ratioTest v d e = none) :
    simplexPivot (fuel + 1) v d = .ok none := by
  rw [simplexPivot_succ, h]
  dsimp only
  rw [he]
  dsimp only
  rw [hr]

/-- A step of `simplexPivot` when `e` enters and `l` leaves: pivot, then go on
with one unit of fuel less. The step of an induction on the fuel. -/
theorem simplexPivot_succ_of_pivot {fuel : Nat} {v : Var} {d : Dict} {row : DictValue}
    {e l : Var} (h : d[v]? = some row)
    (he : (row.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? = some e)
    (hr : simplexPivot.ratioTest v d e = some l) :
    simplexPivot (fuel + 1) v d = pivot l e d >>= simplexPivot fuel v := by
  rw [simplexPivot_succ, h]
  dsimp only
  rw [he]
  dsimp only
  rw [hr]

end SimplexPivot

/-! ## More fuel refines every fueled function

One theorem per function that takes fuel, in the order of `TwoPhase.lean`. Only
the first is an induction; the others follow the `do` block of their function
with `Refines.bind`, `Refines.refl` and `mapM_refines`. -/

section FueledFunctions

variable {fuel fuel' : Nat}

/-- `simplexPivot` with more fuel refines `simplexPivot` with less. By induction
on the smaller amount: a step either ends the run, the same way for both, or
pivots and goes on with one unit less on both sides. -/
theorem simplexPivot_refines (hle : fuel ≤ fuel') (objectiveVar : Var) (dictionary : Dict) :
    Refines (simplexPivot fuel objectiveVar dictionary)
      (simplexPivot fuel' objectiveVar dictionary) := by
  induction fuel generalizing fuel' dictionary with
  | zero =>
    rw [simplexPivot_zero]
    exact Or.inr rfl
  | succ fuel ih =>
    cases fuel' with
    | zero => exact absurd hle (Nat.not_succ_le_zero fuel)
    | succ fuel' =>
      rw [simplexPivot_succ, simplexPivot_succ]
      split
      · exact Refines.refl _
      · split
        · exact Refines.refl _
        · split
          · exact Refines.refl _
          · exact Refines.bind (Refines.refl _)
              (fun pivoted => ih (Nat.le_of_succ_le_succ hle) pivoted)

/-- `runPhaseOne` with more fuel refines `runPhaseOne` with less. Its only use
of the fuel is the one call of `simplexPivot` on the phase-one dictionary. -/
theorem runPhaseOne_refines (hle : fuel ≤ fuel') (reservedVars : TreeSet Var)
    (system : List PolyConstraint) :
    Refines (runPhaseOne fuel reservedVars system) (runPhaseOne fuel' reservedVars system) := by
  unfold runPhaseOne
  dsimp only
  refine Refines.bind (Refines.refl _) (fun _ => ?_)
  split
  · exact Refines.refl _
  · exact Refines.bind (simplexPivot_refines hle _ _) (fun _ => Refines.refl _)

/-- `findFeasibleSolutionReserving` with more fuel refines it with less: it
either answers "infeasible" without fuel or is `runPhaseOne`. -/
theorem findFeasibleSolutionReserving_refines (hle : fuel ≤ fuel') (reservedVars : TreeSet Var)
    (system : List PolyConstraint) :
    Refines (findFeasibleSolutionReserving fuel reservedVars system)
      (findFeasibleSolutionReserving fuel' reservedVars system) := by
  unfold findFeasibleSolutionReserving
  split
  · exact Refines.refl _
  · exact runPhaseOne_refines hle reservedVars system

/-- `findFeasibleSolution` with more fuel refines it with less. -/
theorem findFeasibleSolution_refines (hle : fuel ≤ fuel') (system : List PolyConstraint) :
    Refines (findFeasibleSolution fuel system) (findFeasibleSolution fuel' system) :=
  findFeasibleSolutionReserving_refines hle ∅ system

/-- `optimizeFeasibleSystem` with more fuel refines it with less. The check of
the objective takes no fuel; its only use of the fuel is the one call of
`simplexPivot` on the phase-two dictionary. -/
theorem optimizeFeasibleSystem_refines (hle : fuel ≤ fuel') (objFunction : ObjectiveFunction)
    (feasibleSystem : FeasibleSystem) :
    Refines (optimizeFeasibleSystem fuel objFunction feasibleSystem)
      (optimizeFeasibleSystem fuel' objFunction feasibleSystem) := by
  unfold optimizeFeasibleSystem
  split
  · exact Refines.refl _
  · exact Refines.bind (simplexPivot_refines hle _ _) (fun _ => Refines.refl _)

/-- `optimizeAllObjectives.optimizeOne` with more fuel refines it with less.
This is the form a termination proof needs for phase two: each objective
answers with its own fuel, and the amounts are raised to a common one objective
by objective. -/
theorem optimizeOne_refines (hle : fuel ≤ fuel') (originalVars : TreeSet Var)
    (transforms : List VarTransform) (feasibleSystem : FeasibleSystem)
    (pair : ObjectiveFunction × ObjectiveFunction) :
    Refines (optimizeAllObjectives.optimizeOne fuel originalVars transforms feasibleSystem pair)
      (optimizeAllObjectives.optimizeOne fuel' originalVars transforms feasibleSystem pair) := by
  obtain ⟨origObj, transformedObj⟩ := pair
  unfold optimizeAllObjectives.optimizeOne
  exact Refines.bind (optimizeFeasibleSystem_refines hle _ _) (fun _ => Refines.refl _)

/-- `optimizeAllObjectives` with more fuel refines it with less: it is a `mapM`
of `optimizeOne`, and every objective is given the same fuel. -/
theorem optimizeAllObjectives_refines (hle : fuel ≤ fuel') (originalVars : TreeSet Var)
    (transforms : List VarTransform) (feasibleSystem : FeasibleSystem)
    (objPairs : List (ObjectiveFunction × ObjectiveFunction)) :
    Refines (optimizeAllObjectives fuel originalVars transforms feasibleSystem objPairs)
      (optimizeAllObjectives fuel' originalVars transforms feasibleSystem objPairs) := by
  unfold optimizeAllObjectives
  exact mapM_refines (fun pair => optimizeOne_refines hle _ _ _ pair) _

/-- The whole solver: with more fuel the outcome is the same, unless the run
with less fuel ran out. This covers answers and "impossible" errors alike, and
everything about `solve` below follows from it. -/
theorem twoPhaseSimplex_refines (hle : fuel ≤ fuel') (domainMap : VarDomainMap)
    (objs : List ObjectiveFunction) (constraints : List PolyConstraint) :
    Refines (twoPhaseSimplex fuel domainMap objs constraints)
      (twoPhaseSimplex fuel' domainMap objs constraints) := by
  unfold twoPhaseSimplex
  dsimp only
  refine Refines.bind (findFeasibleSolutionReserving_refines hle _ _) (fun _ => ?_)
  split
  · exact Refines.refl _
  · exact Refines.bind (optimizeAllObjectives_refines hle _ _ _ _) (fun _ => Refines.refl _)

end FueledFunctions

/-! ## An answer is kept when fuel is added

The same eight functions, in the form later proofs use: an answer with `fuel`
is the answer with every `fuel' ≥ fuel`. Each is `Refines.eq_ok` applied to
the function's `f_refines`. The "impossible" form is stated for
`twoPhaseSimplex` only; for another function it is
`(f_refines hle ..).eq_impossible h`. -/

section EqOkOfLe

variable {fuel fuel' : Nat}

/-- An answer of `simplexPivot` is kept when fuel is added. -/
theorem simplexPivot_eq_ok_of_le (hle : fuel ≤ fuel') {objectiveVar : Var} {dictionary : Dict}
    {result : Option Dict} (h : simplexPivot fuel objectiveVar dictionary = .ok result) :
    simplexPivot fuel' objectiveVar dictionary = .ok result :=
  (simplexPivot_refines hle objectiveVar dictionary).eq_ok h

/-- An answer of `runPhaseOne` is kept when fuel is added. -/
theorem runPhaseOne_eq_ok_of_le (hle : fuel ≤ fuel') {reservedVars : TreeSet Var}
    {system : List PolyConstraint} {result : Option FeasibleSystem}
    (h : runPhaseOne fuel reservedVars system = .ok result) :
    runPhaseOne fuel' reservedVars system = .ok result :=
  (runPhaseOne_refines hle reservedVars system).eq_ok h

/-- An answer of `findFeasibleSolutionReserving` is kept when fuel is added. -/
theorem findFeasibleSolutionReserving_eq_ok_of_le (hle : fuel ≤ fuel')
    {reservedVars : TreeSet Var} {system : List PolyConstraint} {result : Option FeasibleSystem}
    (h : findFeasibleSolutionReserving fuel reservedVars system = .ok result) :
    findFeasibleSolutionReserving fuel' reservedVars system = .ok result :=
  (findFeasibleSolutionReserving_refines hle reservedVars system).eq_ok h

/-- An answer of `findFeasibleSolution` is kept when fuel is added. -/
theorem findFeasibleSolution_eq_ok_of_le (hle : fuel ≤ fuel') {system : List PolyConstraint}
    {result : Option FeasibleSystem} (h : findFeasibleSolution fuel system = .ok result) :
    findFeasibleSolution fuel' system = .ok result :=
  (findFeasibleSolution_refines hle system).eq_ok h

/-- An answer of `optimizeFeasibleSystem` is kept when fuel is added. -/
theorem optimizeFeasibleSystem_eq_ok_of_le (hle : fuel ≤ fuel') {objFunction : ObjectiveFunction}
    {feasibleSystem : FeasibleSystem} {result : OptimisationOutcome}
    (h : optimizeFeasibleSystem fuel objFunction feasibleSystem = .ok result) :
    optimizeFeasibleSystem fuel' objFunction feasibleSystem = .ok result :=
  (optimizeFeasibleSystem_refines hle objFunction feasibleSystem).eq_ok h

/-- An answer of `optimizeAllObjectives.optimizeOne` is kept when fuel is
added. With `mapM_eq_ok_of_forall` this is how objectives that each answer with
their own fuel are shown to answer together: raise each to the largest. -/
theorem optimizeOne_eq_ok_of_le (hle : fuel ≤ fuel') {originalVars : TreeSet Var}
    {transforms : List VarTransform} {feasibleSystem : FeasibleSystem}
    {pair : ObjectiveFunction × ObjectiveFunction} {result : ObjectiveResult}
    (h : optimizeAllObjectives.optimizeOne fuel originalVars transforms feasibleSystem pair
      = .ok result) :
    optimizeAllObjectives.optimizeOne fuel' originalVars transforms feasibleSystem pair
      = .ok result :=
  (optimizeOne_refines hle originalVars transforms feasibleSystem pair).eq_ok h

/-- An answer of `optimizeAllObjectives` is kept when fuel is added. -/
theorem optimizeAllObjectives_eq_ok_of_le (hle : fuel ≤ fuel') {originalVars : TreeSet Var}
    {transforms : List VarTransform} {feasibleSystem : FeasibleSystem}
    {objPairs : List (ObjectiveFunction × ObjectiveFunction)} {result : List ObjectiveResult}
    (h : optimizeAllObjectives fuel originalVars transforms feasibleSystem objPairs = .ok result) :
    optimizeAllObjectives fuel' originalVars transforms feasibleSystem objPairs = .ok result :=
  (optimizeAllObjectives_refines hle originalVars transforms feasibleSystem objPairs).eq_ok h

/-- An answer of `twoPhaseSimplex` is kept when fuel is added. -/
theorem twoPhaseSimplex_eq_ok_of_le (hle : fuel ≤ fuel') {domainMap : VarDomainMap}
    {objs : List ObjectiveFunction} {constraints : List PolyConstraint} {result : SimplexResult}
    (h : twoPhaseSimplex fuel domainMap objs constraints = .ok result) :
    twoPhaseSimplex fuel' domainMap objs constraints = .ok result :=
  (twoPhaseSimplex_refines hle domainMap objs constraints).eq_ok h

/-- An "impossible" error of `twoPhaseSimplex` does not go away with more fuel.
Read backwards: if the solver answers with some amount of fuel, no smaller
amount reports an "impossible" error. `only_error_is_outOfFuel` says this for
every amount. -/
theorem impossible_persists (hle : fuel ≤ fuel') {domainMap : VarDomainMap}
    {objs : List ObjectiveFunction} {constraints : List PolyConstraint} {message : String}
    (h : twoPhaseSimplex fuel domainMap objs constraints = .error (.impossible message)) :
    twoPhaseSimplex fuel' domainMap objs constraints = .error (.impossible message) :=
  (twoPhaseSimplex_refines hle domainMap objs constraints).eq_impossible h

end EqOkOfLe

/-! ## `solve`

`solve` is `twoPhaseSimplex` with the error forgotten. These are the statements
about it that the specification asks for or that follow at once. -/

section Solve

variable {fuel fuel' : Nat} {domainMap : VarDomainMap} {objs : List ObjectiveFunction}
  {constraints : List PolyConstraint}

/-- `solve` answers exactly when `twoPhaseSimplex` does, with the same result.
The bridge from a statement of the specification, which is about `solve`, to
the solver. -/
theorem solve_eq_some_iff {result : SimplexResult} :
    solve fuel domainMap objs constraints = some result ↔
      twoPhaseSimplex fuel domainMap objs constraints = .ok result := by
  show (twoPhaseSimplex fuel domainMap objs constraints).toOption = some result ↔ _
  exact toOption_eq_some

/-- More fuel never changes an answer of the solver: the `monotone` field of
`Correct solve`. -/
theorem solve_fuelMonotone : FuelMonotone solve := by
  intro domainMap objs constraints fuel fuel' result hr hle
  rw [solve_eq_some_iff] at hr ⊢
  exact twoPhaseSimplex_eq_ok_of_le hle hr

/-- The answer does not depend on the fuel: two runs that both answer give the
same result, whichever has more fuel. For a proof that picks some fuel that is
enough and must not depend on which. -/
theorem twoPhaseSimplex_ok_unique {r r' : SimplexResult}
    (h : twoPhaseSimplex fuel domainMap objs constraints = .ok r)
    (h' : twoPhaseSimplex fuel' domainMap objs constraints = .ok r') : r = r' := by
  rcases Nat.le_total fuel fuel' with hle | hle
  · have h'' := twoPhaseSimplex_eq_ok_of_le hle h
    rw [h'] at h''
    exact (Except.ok.inj h'').symm
  · have h'' := twoPhaseSimplex_eq_ok_of_le hle h'
    rw [h] at h''
    exact Except.ok.inj h''

/-- If the solver terminates in the sense of the specification, then with every
amount of fuel, for every problem, the only error it reports is `.outOfFuel`.
No run, long or short, reaches a state the Haskell treats as impossible. So
"impossible states are never reached" follows from `Terminates solve` and does
not have to be proved on its own. -/
theorem only_error_is_outOfFuel (h : Terminates solve) {e : SolverError}
    (he : twoPhaseSimplex fuel domainMap objs constraints = .error e) : e = .outOfFuel := by
  obtain ⟨enough, result, hr⟩ := h domainMap objs constraints
  rw [solve_eq_some_iff] at hr
  rcases Nat.le_total fuel enough with hle | hle
  · -- Less fuel than enough: the same outcome as the answer, which an error is
    -- not, or out of fuel.
    rcases twoPhaseSimplex_refines hle domainMap objs constraints with heq | hout
    · rw [he, hr] at heq
      cases heq
    · rw [he] at hout
      exact Except.error.inj hout
  · -- More fuel than enough: the answer is kept, so there is no error.
    have hok := twoPhaseSimplex_eq_ok_of_le hle hr
    rw [he] at hok
    cases hok

end Solve

end Linear.Simplex
