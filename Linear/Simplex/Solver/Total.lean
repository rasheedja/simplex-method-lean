import Linear.Simplex.SpecTerminationSanity
import Linear.Simplex.Proofs.Termination

/-!
# The solver without fuel

```
def twoPhaseSimplexTotal : TotalSolver
```

`twoPhaseSimplexTotal domainMap objs constraints` is the two-phase simplex
method as a function that always answers. It takes the variable domains, the
objectives and the constraints, and returns a `SimplexResult`: no fuel
argument, no `Option`, no error. This is the function to call.

`twoPhaseSimplex` of `Solver/TwoPhase.lean` is the port of the Haskell
function. It takes a fuel argument first, which bounds the pivots of each run
of the pivoting loop, and reports `.outOfFuel` when that is not enough.
`twoPhaseSimplexTotal` runs it with fuel 1, 2, 4, … and returns the first
answer. It does so through `solve`, which is `twoPhaseSimplex` with an error
read as "no answer".

## What is proved about it

* **Every answer is true** (`twoPhaseSimplexTotal_sound`). "Infeasible" means
  that the problem has no feasible point. "Feasible" means that it has one,
  and comes with one result per objective, in the order of the objectives.
  "Optimal" comes with a point that is feasible and that no feasible point
  beats, and the reported map assigns values only to variables the problem
  mentions. "Unbounded" means that feasible points reach arbitrarily good
  values of the objective. These are the six fields of `Sound` in
  `Spec.lean`. The function has no way to give no answer, so this is the end
  result `SpecTermination.lean` names: an answer is always given, and it is
  true.
* **Its answer is the fueled solver's answer** (`twoPhaseSimplexTotal_agrees`).
  Whenever `solve fuel`, with any fuel, answers a problem, that answer is the
  one this function returns.
* **`twoPhaseSimplex` returns that answer from some fuel on**
  (`exists_fuel_twoPhaseSimplex_eq_ok`). For every problem there is an amount
  of fuel such that `twoPhaseSimplex`, with that much fuel or more, returns
  `.ok` of the answer of this function.

## What is not proved

`Sound` says what it does not claim, and the same holds here: which optimal
point is reported when there are several, anything about the contents of
`feasibleSystem` beyond `none`/`some`, and anything about `transforms` and
`originalVars`. Nothing is proved about the number of
attempts. The only bound on pivots is `2 ^ N` for one run of the pivoting
loop on a dictionary whose variables are below `N`
(`simplexPivot_terminates_of_varsBelow`), and it is a bound for the proof,
not a cost. So nothing is proved about running time.

## Where the specifications are

* `Spec.lean`: `Sound`, what it means for an answer to be true.
* `SpecTermination.lean`: `TotalSolver`, the type of this function;
  `TotalSolver.toSolver`, with which `Sound` is stated of it; `Correct`, the
  total correctness of a solver with fuel.

The proofs are in `Proofs/`. The facts about the fueled solver are
`solve_terminates` and `solve_correct` of `Proofs/Termination.lean` and
`solve_fuelMonotone` of `Proofs/Fuel.lean`. The theorems here follow from
them and from the theorems about `totalByDoubling`, the search this function is
defined by.
-/

namespace Linear.Simplex

set_option autoImplicit false

/-! ## From a correct fueled solver to a total one

`totalByDoubling` tries fuel 1, 2, 4, … and returns the first answer. It is an
ordinary computable function: the proof of `Terminates` is only what convinces
Lean that the search stops. -/

/-- The first `n ≥ k` with `p n`, given that nothing below `k` satisfies `p`. -/
def firstFrom (p : Nat → Bool) (h : ∃ n, p n = true) (k : Nat)
    (hk : ∀ j, j < k → p j = false) : { n : Nat // p n = true } :=
  if hpk : p k = true then ⟨k, hpk⟩
  else
    firstFrom p h (k + 1) (by
      intro j hj
      by_cases hjk : j = k
      · subst hjk; simpa using hpk
      · exact hk j (by omega))
termination_by Classical.choose h - k
decreasing_by
  have hspec := Classical.choose_spec h
  have hle : k ≤ Classical.choose h := by
    apply Nat.le_of_not_lt
    intro hlt
    have := hk _ hlt
    rw [hspec] at this
    cases this
  have hne : k ≠ Classical.choose h := by
    intro heq
    rw [← heq] at hspec
    exact hpk hspec
  omega

/-- The total solver that runs a fueled one with fuel 1, 2, 4, … and returns the
first answer. `FuelMonotone` is what makes skipping amounts of fuel safe. -/
def totalByDoubling (solve : FueledSolver) (ht : Terminates solve) (hm : FuelMonotone solve) :
    TotalSolver :=
  fun domainMap objs constraints =>
    let found :=
      firstFrom (fun k => (solve (2 ^ k) domainMap objs constraints).isSome)
        (by
          obtain ⟨fuel, result, hr⟩ := ht domainMap objs constraints
          have := hm domainMap objs constraints fuel (2 ^ fuel) result hr
            (Nat.le_of_lt Nat.lt_two_pow_self)
          exact ⟨fuel, by simp [this]⟩)
        0 (fun _ hj => absurd hj (Nat.not_lt_zero _))
    (solve (2 ^ found.val) domainMap objs constraints).get found.property

/-- Every answer of the doubling solver is an answer of the fueled one. -/
theorem totalByDoubling_is_an_answer (solve : FueledSolver) (ht : Terminates solve)
    (hm : FuelMonotone solve) (domainMap : VarDomainMap) (objs : List ObjectiveFunction)
    (constraints : List PolyConstraint) :
    ∃ fuel, solve fuel domainMap objs constraints =
      some (totalByDoubling solve ht hm domainMap objs constraints) :=
  ⟨_, (Option.some_get _).symm⟩

/-- If every answer of a total solver is an answer of a fueled solver that is
sound at every fuel, the total solver is sound. -/
theorem sound_of_answers_from {solve : FueledSolver} {total : TotalSolver}
    (hfrom : ∀ domainMap objs constraints,
      ∃ fuel, solve fuel domainMap objs constraints = some (total domainMap objs constraints))
    (hsound : ∀ fuel, Sound (solve fuel)) : Sound total.toSolver where
  infeasible := by
    intro d o c r hr
    obtain ⟨fuel, hf⟩ := hfrom d o c
    cases Option.some.inj hr
    exact (hsound fuel).infeasible d o c _ hf
  feasible := by
    intro d o c r hr
    obtain ⟨fuel, hf⟩ := hfrom d o c
    cases Option.some.inj hr
    exact (hsound fuel).feasible d o c _ hf
  objectives := by
    intro d o c r hr
    obtain ⟨fuel, hf⟩ := hfrom d o c
    cases Option.some.inj hr
    exact (hsound fuel).objectives d o c _ hf
  optimal := by
    intro d o c r hr
    obtain ⟨fuel, hf⟩ := hfrom d o c
    cases Option.some.inj hr
    exact (hsound fuel).optimal d o c _ hf
  keys := by
    intro d o c r hr
    obtain ⟨fuel, hf⟩ := hfrom d o c
    cases Option.some.inj hr
    exact (hsound fuel).keys d o c _ hf
  unbounded := by
    intro d o c r hr
    obtain ⟨fuel, hf⟩ := hfrom d o c
    cases Option.some.inj hr
    exact (hsound fuel).unbounded d o c _ hf

/-- The doubling solver made from a correct fueled solver is sound. -/
theorem sound_totalByDoubling {solve : FueledSolver} (h : Correct solve) :
    Sound (totalByDoubling solve h.terminates h.monotone).toSolver :=
  sound_of_answers_from (totalByDoubling_is_an_answer solve h.terminates h.monotone) h.sound

/-! ## The solver -/

/-- The two-phase simplex method with no fuel argument: it always answers.

It runs the fueled solver `solve` with fuel 1, 2, 4, … and returns the first
answer. The run that answers is made twice, once by the test of the search
and once to return its result. That is a cost and not a correctness matter.

The search stops because of `solve_terminates`, and skipping amounts of fuel
is safe because of `solve_fuelMonotone`. The definition is an ordinary
computable function; the two proofs are only what convinces Lean that the
search stops. They are part of the term all the same, so `#print axioms` of
this definition lists the three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`). -/
def twoPhaseSimplexTotal : TotalSolver :=
  totalByDoubling solve solve_terminates solve_fuelMonotone

/-- **The total solver is sound**: every answer is true, and an answer is
always given. This is the end result that `SpecTermination.lean` names. -/
theorem twoPhaseSimplexTotal_sound : Sound twoPhaseSimplexTotal.toSolver :=
  sound_totalByDoubling solve_correct

/-- **The total solver gives the answer of the fueled solver**, whatever fuel
that one was run with. -/
theorem twoPhaseSimplexTotal_agrees {fuel : Nat} {domainMap : VarDomainMap}
    {objs : List ObjectiveFunction} {constraints : List PolyConstraint} {result : SimplexResult}
    (h : solve fuel domainMap objs constraints = some result) :
    twoPhaseSimplexTotal domainMap objs constraints = result := by
  obtain ⟨fuel', hf⟩ := totalByDoubling_is_an_answer solve
    solve_terminates solve_fuelMonotone domainMap objs constraints
  exact SpecTerminationSanity.answer_unique solve_fuelMonotone hf h

/-- **From some fuel on, `twoPhaseSimplex` returns the answer of the total
solver**, for every problem. Not claimed: how much fuel that is. -/
theorem exists_fuel_twoPhaseSimplex_eq_ok (domainMap : VarDomainMap)
    (objs : List ObjectiveFunction) (constraints : List PolyConstraint) :
    ∃ fuel, ∀ fuel', fuel ≤ fuel' →
      twoPhaseSimplex fuel' domainMap objs constraints =
        .ok (twoPhaseSimplexTotal domainMap objs constraints) := by
  obtain ⟨fuel, hf⟩ := totalByDoubling_is_an_answer solve
    solve_terminates solve_fuelMonotone domainMap objs constraints
  exact ⟨fuel, fun fuel' hle =>
    twoPhaseSimplex_eq_ok_of_le hle (solve_eq_some_iff.mp hf)⟩

end Linear.Simplex
