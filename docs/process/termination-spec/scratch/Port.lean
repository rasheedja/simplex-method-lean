import Linear.Simplex.Solver.TwoPhase

/-!
# Termination spec, review round 1: facts about the port, checked by Lean

These theorems are about the real `simplexPivot`, `twoPhaseSimplex` and `solve`
of branch `port/two-phase` (commit cb16cfc).

* `solve_fuelMonotone`: the port satisfies `FuelMonotone`. One of the three
  fields of `Correct` is therefore already proved.
* `only_error_is_outOfFuel`: if the port satisfies `Terminates`, then at no
  amount of fuel does it report an "impossible" state. So "impossible states
  are never reached" follows from `Terminates` and does not need to be a
  statement of its own.
* Evaluations showing that the fuel needed grows with the problem.

`FuelMonotone` and `Terminates` are copied below, word for word, from
`Linear/Simplex/SpecTermination.lean`, because that file is not on the port's
branch yet. Once it is, delete the copies and import it.

Build, from the root of a worktree that has the port (after `lake build`):
`nix develop -c lake env lean <path to this file>`
-/

open Linear.Simplex

namespace TerminationReview

/-! ## The two definitions, copied from `SpecTermination.lean` -/

abbrev FueledSolver := Nat → Solver

def Terminates (solve : FueledSolver) : Prop :=
  ∀ domainMap objs constraints, ∃ fuel result,
    solve fuel domainMap objs constraints = some result

def FuelMonotone (solve : FueledSolver) : Prop :=
  ∀ domainMap objs constraints fuel fuel' result,
    solve fuel domainMap objs constraints = some result →
    fuel ≤ fuel' →
    solve fuel' domainMap objs constraints = some result

/-! ## More fuel changes an outcome only if the outcome was "out of fuel"

`Refines a b` relates the outcome `a` of a run to the outcome `b` of the same
run with at least as much fuel: they are the same, or the first ran out. -/

def Refines {α : Type} (a b : Except SolverError α) : Prop := a = b ∨ a = .error .outOfFuel

theorem Refines.refl {α : Type} (a : Except SolverError α) : Refines a a := Or.inl rfl

theorem Refines.bind {α β : Type} {a b : Except SolverError α} {k k' : α → Except SolverError β}
    (hab : Refines a b) (hk : ∀ x, Refines (k x) (k' x)) : Refines (a >>= k) (b >>= k') := by
  rcases hab with rfl | rfl
  · cases a with
    | error e => exact Or.inl rfl
    | ok x => exact hk x
  · exact Or.inr rfl

theorem mapM_refines {α β : Type} {g g' : α → Except SolverError β} (h : ∀ x, Refines (g x) (g' x))
    (l : List α) : Refines (l.mapM g) (l.mapM g') := by
  induction l with
  | nil => exact Refines.refl _
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons]
    exact Refines.bind (h x) (fun _ => Refines.bind ih (fun _ => Refines.refl _))

theorem simplexPivot_refines (objectiveVar : Var) :
    ∀ (fuel fuel' : Nat) (dictionary : Dict), fuel ≤ fuel' →
      Refines (simplexPivot fuel objectiveVar dictionary)
        (simplexPivot fuel' objectiveVar dictionary) := by
  intro fuel
  induction fuel with
  | zero => intro fuel' dictionary _; exact Or.inr rfl
  | succ fuel ih =>
    intro fuel' dictionary hle
    obtain ⟨fuel', rfl⟩ : ∃ n, fuel' = n + 1 := ⟨fuel' - 1, by omega⟩
    simp only [simplexPivot]
    split
    · exact Refines.refl _
    · split
      · exact Refines.refl _
      · split
        · exact Refines.refl _
        · exact Refines.bind (Refines.refl _) (fun pivoted => ih fuel' pivoted (by omega))

theorem runPhaseOne_refines (fuel fuel' : Nat) (hle : fuel ≤ fuel')
    (reservedVars : Std.TreeSet Var) (system : List PolyConstraint) :
    Refines (runPhaseOne fuel reservedVars system) (runPhaseOne fuel' reservedVars system) := by
  unfold runPhaseOne
  dsimp only
  refine Refines.bind (Refines.refl _) (fun _ => ?_)
  split
  · exact Refines.refl _
  · exact Refines.bind (simplexPivot_refines _ _ _ _ hle) (fun _ => Refines.refl _)

theorem findFeasibleSolutionReserving_refines (fuel fuel' : Nat) (hle : fuel ≤ fuel')
    (reservedVars : Std.TreeSet Var) (system : List PolyConstraint) :
    Refines (findFeasibleSolutionReserving fuel reservedVars system)
      (findFeasibleSolutionReserving fuel' reservedVars system) := by
  unfold findFeasibleSolutionReserving
  split
  · exact Refines.refl _
  · exact runPhaseOne_refines fuel fuel' hle reservedVars system

theorem optimizeFeasibleSystem_refines (fuel fuel' : Nat) (hle : fuel ≤ fuel')
    (objFunction : ObjectiveFunction) (feasibleSystem : FeasibleSystem) :
    Refines (optimizeFeasibleSystem fuel objFunction feasibleSystem)
      (optimizeFeasibleSystem fuel' objFunction feasibleSystem) := by
  unfold optimizeFeasibleSystem
  exact Refines.bind (simplexPivot_refines _ _ _ _ hle) (fun _ => Refines.refl _)

theorem optimizeOne_refines (fuel fuel' : Nat) (hle : fuel ≤ fuel')
    (originalVars : Std.TreeSet Var) (transforms : List VarTransform)
    (feasibleSystem : FeasibleSystem) (pair : ObjectiveFunction × ObjectiveFunction) :
    Refines (optimizeAllObjectives.optimizeOne fuel originalVars transforms feasibleSystem pair)
      (optimizeAllObjectives.optimizeOne fuel' originalVars transforms feasibleSystem pair) := by
  obtain ⟨origObj, transformedObj⟩ := pair
  unfold optimizeAllObjectives.optimizeOne
  exact Refines.bind (optimizeFeasibleSystem_refines fuel fuel' hle _ _) (fun _ => Refines.refl _)

/-- The whole solver: with more fuel the outcome is the same, unless the run
with less fuel ran out. This covers answers and "impossible" errors alike. -/
theorem twoPhaseSimplex_refines (fuel fuel' : Nat) (hle : fuel ≤ fuel') (domainMap : VarDomainMap)
    (objs : List ObjectiveFunction) (constraints : List PolyConstraint) :
    Refines (twoPhaseSimplex fuel domainMap objs constraints)
      (twoPhaseSimplex fuel' domainMap objs constraints) := by
  unfold twoPhaseSimplex
  dsimp only
  refine Refines.bind (findFeasibleSolutionReserving_refines fuel fuel' hle _ _) (fun _ => ?_)
  split
  · exact Refines.refl _
  · refine Refines.bind ?_ (fun _ => Refines.refl _)
    unfold optimizeAllObjectives
    exact mapM_refines (fun pair => optimizeOne_refines fuel fuel' hle _ _ _ pair) _

/-! ## The port satisfies `FuelMonotone` -/

theorem solve_eq_some_iff (fuel : Nat) (domainMap : VarDomainMap) (objs : List ObjectiveFunction)
    (constraints : List PolyConstraint) (result : SimplexResult) :
    solve fuel domainMap objs constraints = some result ↔
      twoPhaseSimplex fuel domainMap objs constraints = .ok result := by
  unfold solve
  cases twoPhaseSimplex fuel domainMap objs constraints with
  | error e => simp [Except.toOption]
  | ok r => simp [Except.toOption]

/-- More fuel never changes an answer of the port. -/
theorem solve_fuelMonotone : FuelMonotone solve := by
  intro domainMap objs constraints fuel fuel' result hr hle
  rw [solve_eq_some_iff] at hr ⊢
  rcases twoPhaseSimplex_refines fuel fuel' hle domainMap objs constraints with heq | hout
  · rw [← heq]; exact hr
  · rw [hr] at hout; cases hout

/-! ## "Impossible states are never reached" follows from `Terminates` -/

/-- An "impossible" error does not go away with more fuel. -/
theorem impossible_persists (fuel fuel' : Nat) (hle : fuel ≤ fuel') (domainMap : VarDomainMap)
    (objs : List ObjectiveFunction) (constraints : List PolyConstraint) (message : String)
    (h : twoPhaseSimplex fuel domainMap objs constraints = .error (.impossible message)) :
    twoPhaseSimplex fuel' domainMap objs constraints = .error (.impossible message) := by
  rcases twoPhaseSimplex_refines fuel fuel' hle domainMap objs constraints with heq | hout
  · rw [← heq]; exact h
  · rw [h] at hout; cases hout

/-- If the port terminates in the sense of the spec, then at every amount of
fuel, for every problem, the only error it reports is `outOfFuel`. No run, long
or short, reaches a state the Haskell treats as impossible. -/
theorem only_error_is_outOfFuel (h : Terminates solve) (fuel : Nat) (domainMap : VarDomainMap)
    (objs : List ObjectiveFunction) (constraints : List PolyConstraint) (e : SolverError)
    (he : twoPhaseSimplex fuel domainMap objs constraints = .error e) : e = .outOfFuel := by
  obtain ⟨enough, result, hr⟩ := h domainMap objs constraints
  rw [solve_eq_some_iff] at hr
  rcases Nat.le_total fuel enough with hle | hle
  · rcases twoPhaseSimplex_refines fuel enough hle domainMap objs constraints with heq | hout
    · rw [he, hr] at heq; cases heq
    · rw [he] at hout; injection hout
  · rcases twoPhaseSimplex_refines enough fuel hle domainMap objs constraints with heq | hout
    · rw [hr, he] at heq; cases heq
    · rw [hr] at hout; cases hout

/-! ## How much fuel is enough depends on the problem

`box n` is: maximise `x₁ + ... + xₙ` with each `0 ≤ xᵢ ≤ 1`, the upper bounds
given as constraints. The least fuel that yields an answer is `n + 1`, so no
single amount of fuel is enough for every problem. `Terminates` has to let the
fuel depend on the problem, and it does. -/

def box (n : Nat) : VarDomainMap × List ObjectiveFunction × List PolyConstraint :=
  let vars := (List.range n).map (· + 1)
  ( ⟨Std.TreeMap.ofList (vars.map (fun v => (v, nonNegative)))⟩
  , [.max (Std.TreeMap.ofList (vars.map (fun v => (v, (1 : SimplexNum)))))]
  , vars.map (fun v => .leq ((∅ : VarLitMapSum).insert v 1) 1) )

/-- The least fuel up to `limit` with which the port answers. -/
def leastFuel (limit : Nat) (problem : VarDomainMap × List ObjectiveFunction × List PolyConstraint) :
    Option Nat :=
  (List.range (limit + 1)).find? (fun fuel => (solve fuel problem.1 problem.2.1 problem.2.2).isSome)

-- Least fuel for `box 0`, ..., `box 8`. Prints [some 1, some 2, ..., some 9].
#eval (List.range 9).map (fun n => leastFuel 40 (box n))

-- With no pivoting to do, fuel 0 is enough: no objectives and no constraints. Prints true.
#eval (solve 0 ⟨∅⟩ [] []).isSome

/-! ## A problem on which other pivoting rules never stop

Chvátal's example (Linear Programming, 1983, chapter 3): with the
largest-coefficient entering rule the simplex method returns to its starting
dictionary after six pivots and so runs forever. Bland's rule, which the port
uses, gets through it. The optimum is `x₁ = 1, x₃ = 1`, with value 1. -/

def chvatal : VarDomainMap × List ObjectiveFunction × List PolyConstraint :=
  let expr (terms : List (Var × SimplexNum)) : VarLitMapSum := Std.TreeMap.ofList terms
  ( ⟨Std.TreeMap.ofList [(1, nonNegative), (2, nonNegative), (3, nonNegative), (4, nonNegative)]⟩
  , [.max (expr [(1, 10), (2, -57), (3, -9), (4, -24)])]
  , [ .leq (expr [(1, 1/2), (2, -11/2), (3, -5/2), (4, 9)]) 0
    , .leq (expr [(1, 1/2), (2, -3/2), (3, -1/2), (4, 1)]) 0
    , .leq (expr [(1, 1)]) 1 ] )

-- The least fuel that is enough. Prints some 8.
#eval leastFuel 100 chvatal

-- The optimal point found. Prints some [[(1, 1), (3, 1)]].
#eval (solve 100 chvatal.1 chvatal.2.1 chvatal.2.2).map (fun result =>
  result.objectiveResults.map (fun r =>
    match r.outcome with
    | .optimal varValMap => varValMap.toList
    | .unbounded => []))

end TerminationReview

#print axioms TerminationReview.twoPhaseSimplex_refines
#print axioms TerminationReview.solve_fuelMonotone
#print axioms TerminationReview.only_error_is_outOfFuel
