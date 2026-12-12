import Linear.Simplex.SpecTerminationSanity
import Linear.Simplex.Proofs.Termination
import Linear.Simplex.Proofs.OptimizeFurther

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

## A further objective

```
def optimizeFurtherTotal (result : SimplexResult)
    (h : twoPhaseSimplexTotal domainMap objs constraints = result)
    (objFunction : ObjectiveFunction) :
    Except FurtherObjectiveError (Option OptimisationOutcome)
```

`optimizeFurtherTotal result h obj` is `optimizeFurther` of
`Solver/TwoPhase.lean` without the fuel: it optimises one more objective over
the feasible system of a result of `twoPhaseSimplexTotal`, and always
answers. `h` says which problem `result` is the answer to, and is `rfl` for
the call itself. Its answer is the answer of `optimizeFurther`
(`optimizeFurtherTotal_agrees`), and it is true: `optimizeFurtherTotal_optimal`
and the four theorems after it are those of `Proofs/OptimizeFurther.lean` for
this function. The last three say which answer is given: a rejection, "no
outcome" or an outcome (`optimizeFurtherTotal_rejects_iff`,
`optimizeFurtherTotal_no_outcome_iff`, `optimizeFurtherTotal_outcome_iff`).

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

/-! ## A further objective, without fuel -/

section Further

variable {domainMap : VarDomainMap} {objs : List ObjectiveFunction}
  {constraints : List PolyConstraint} {result : SimplexResult} {objFunction : ObjectiveFunction}

/-- An answer of the total solver is an answer of `twoPhaseSimplex`, with some
fuel. This is how the theorems about `optimizeFurther`, which are stated for a
result of `twoPhaseSimplex`, apply to a result of `twoPhaseSimplexTotal`. -/
theorem exists_fuel_twoPhaseSimplex_eq_ok_of_total
    (h : twoPhaseSimplexTotal domainMap objs constraints = result) :
    ∃ fuel, twoPhaseSimplex fuel domainMap objs constraints = .ok result := by
  obtain ⟨fuel, hf⟩ := exists_fuel_twoPhaseSimplex_eq_ok domainMap objs constraints
  exact ⟨fuel, h ▸ hf fuel (Nat.le_refl fuel)⟩

/-- On a result of the total solver, `optimizeFurther` answers with fuel
`2 ^ k` for some `k`: what the search of `optimizeFurtherTotal` needs. -/
theorem exists_pow_optimizeFurther_isSome
    (h : twoPhaseSimplexTotal domainMap objs constraints = result)
    (objFunction : ObjectiveFunction) :
    ∃ k, (optimizeFurther (2 ^ k) result objFunction).toOption.isSome = true := by
  obtain ⟨fuel, hf⟩ := exists_fuel_twoPhaseSimplex_eq_ok_of_total h
  obtain ⟨fuel', answer, ha⟩ := optimizeFurther_terminates hf objFunction
  refine ⟨fuel', ?_⟩
  rw [optimizeFurther_eq_ok_of_le (Nat.le_of_lt Nat.lt_two_pow_self) ha]
  rfl

/-- `optimizeFurther` with no fuel argument: it always answers.

`h` is a proof that `result` is the answer of `twoPhaseSimplexTotal` to some
problem; Lean reads the problem off it. When `result` is the call itself, or a
`def` or a `let` bound to it, the proof is `rfl`, "equal by definition":

```
let result := twoPhaseSimplexTotal domainMap objs constraints
optimizeFurtherTotal result rfl objFunction
```

When Lean cannot see the call, as for a `have`, a `let result ← …` or an
argument of a function, `rfl` is a type error. A function that is handed a
result has to be handed the proof with it, as this one is. `optimizeFurther`
asks for fuel instead of the proof, and takes any result.

The answer is the inner `Except` of `optimizeFurther`: a rejection of the
objective, "no outcome" for an infeasible problem, or an outcome.

It runs `optimizeFurther` with fuel 1, 2, 4, … and returns the first answer,
as `twoPhaseSimplexTotal` does with `solve`. The search stops because of
`optimizeFurther_terminates`, and that theorem is about results of the solver,
which is why `h` is asked for: for an arbitrary `SimplexResult` nothing says
that `optimizeFurther` answers. -/
def optimizeFurtherTotal (result : SimplexResult)
    (h : twoPhaseSimplexTotal domainMap objs constraints = result)
    (objFunction : ObjectiveFunction) :
    Except FurtherObjectiveError (Option OptimisationOutcome) :=
  let found :=
    firstFrom
      (fun k => (optimizeFurther (2 ^ k) result objFunction).toOption.isSome)
      (exists_pow_optimizeFurther_isSome h objFunction) 0
      (fun _ hj => absurd hj (Nat.not_lt_zero _))
  (optimizeFurther (2 ^ found.val) result objFunction).toOption.get found.property

/-- Every answer of `optimizeFurtherTotal` is an answer of `optimizeFurther`,
with some fuel. -/
theorem optimizeFurtherTotal_is_an_answer
    (h : twoPhaseSimplexTotal domainMap objs constraints = result)
    (objFunction : ObjectiveFunction) :
    ∃ fuel, optimizeFurther fuel result objFunction
      = .ok (optimizeFurtherTotal result h objFunction) :=
  ⟨_, toOption_eq_some.mp (Option.some_get _).symm⟩

/-- **`optimizeFurtherTotal` gives the answer of `optimizeFurther`**, whatever
fuel that one was run with. -/
theorem optimizeFurtherTotal_agrees
    (h : twoPhaseSimplexTotal domainMap objs constraints = result) {fuel : Nat}
    {answer : Except FurtherObjectiveError (Option OptimisationOutcome)}
    (hrun : optimizeFurther fuel result objFunction = .ok answer) :
    optimizeFurtherTotal result h objFunction = answer := by
  obtain ⟨fuel', hf⟩ := optimizeFurtherTotal_is_an_answer h objFunction
  exact optimizeFurther_ok_unique hf hrun

/-- **"Optimal" is true**: the reported point is feasible for the problem, and
no feasible point is better for the objective. -/
theorem optimizeFurtherTotal_optimal
    (h : twoPhaseSimplexTotal domainMap objs constraints = result) {m : VarLitMap}
    (hrun : optimizeFurtherTotal result h objFunction = .ok (some (.optimal m))) :
    IsOptimal domainMap objs constraints objFunction (assignmentOf m) := by
  obtain ⟨fuel, hf⟩ := exists_fuel_twoPhaseSimplex_eq_ok_of_total h
  obtain ⟨fuel', ha⟩ := optimizeFurtherTotal_is_an_answer h objFunction
  exact optimizeFurther_optimal hf (hrun ▸ ha)

/-- **The keys**: the reported point assigns values only to variables the
problem mentions. -/
theorem optimizeFurtherTotal_keys
    (h : twoPhaseSimplexTotal domainMap objs constraints = result) {m : VarLitMap}
    (hrun : optimizeFurtherTotal result h objFunction = .ok (some (.optimal m))) :
    ∀ var ∈ m, Mentions objs constraints var := by
  obtain ⟨fuel, hf⟩ := exists_fuel_twoPhaseSimplex_eq_ok_of_total h
  obtain ⟨fuel', ha⟩ := optimizeFurtherTotal_is_an_answer h objFunction
  exact optimizeFurther_keys hf (hrun ▸ ha)

/-- **"Unbounded" is true**: feasible points of the problem reach arbitrarily
good values of the objective. -/
theorem optimizeFurtherTotal_unbounded
    (h : twoPhaseSimplexTotal domainMap objs constraints = result)
    (hrun : optimizeFurtherTotal result h objFunction = .ok (some .unbounded)) :
    IsUnbounded domainMap objs constraints objFunction := by
  obtain ⟨fuel, hf⟩ := exists_fuel_twoPhaseSimplex_eq_ok_of_total h
  obtain ⟨fuel', ha⟩ := optimizeFurtherTotal_is_an_answer h objFunction
  exact optimizeFurther_unbounded hf (hrun ▸ ha)

/-- **"No outcome" is true**: the problem has no feasible point. -/
theorem optimizeFurtherTotal_infeasible
    (h : twoPhaseSimplexTotal domainMap objs constraints = result)
    (hrun : optimizeFurtherTotal result h objFunction = .ok none) (x : Assignment) :
    ¬ Feasible domainMap objs constraints x := by
  obtain ⟨fuel, hf⟩ := exists_fuel_twoPhaseSimplex_eq_ok_of_total h
  obtain ⟨fuel', ha⟩ := optimizeFurtherTotal_is_an_answer h objFunction
  exact optimizeFurther_infeasible hf (hrun ▸ ha) x

/-- **A rejection is true**: the reported set is not empty, and it holds
exactly the variables of the objective that the problem does not mention. -/
theorem optimizeFurtherTotal_notOriginalVars
    (h : twoPhaseSimplexTotal domainMap objs constraints = result) {vars : Std.TreeSet Var}
    (hrun : optimizeFurtherTotal result h objFunction = .error (.notOriginalVars vars)) :
    (∃ var, var ∈ vars) ∧
      ∀ var, var ∈ vars ↔ var ∈ objFunction.objective ∧ ¬ Mentions objs constraints var := by
  obtain ⟨fuel, hf⟩ := exists_fuel_twoPhaseSimplex_eq_ok_of_total h
  obtain ⟨fuel', ha⟩ := optimizeFurtherTotal_is_an_answer h objFunction
  exact optimizeFurther_notOriginalVars hf (hrun ▸ ha)

/-- **When an objective is rejected**: exactly when it mentions a variable that
the problem does not mention. -/
theorem optimizeFurtherTotal_rejects_iff
    (h : twoPhaseSimplexTotal domainMap objs constraints = result) :
    (∃ e, optimizeFurtherTotal result h objFunction = .error e) ↔
      ∃ var, var ∈ objFunction.objective ∧ ¬ Mentions objs constraints var := by
  obtain ⟨fuel, hf⟩ := exists_fuel_twoPhaseSimplex_eq_ok_of_total h
  obtain ⟨fuel', ha⟩ := optimizeFurtherTotal_is_an_answer h objFunction
  rw [← optimizeFurther_rejects_iff (fuel' := fuel') hf]
  exact ⟨fun ⟨e, he⟩ => ⟨e, he ▸ ha⟩, fun ⟨e, he⟩ => ⟨e, optimizeFurtherTotal_agrees h he⟩⟩

/-- **When there is no outcome**: exactly when every variable of the objective
is mentioned by the problem and the problem has no feasible point. -/
theorem optimizeFurtherTotal_no_outcome_iff
    (h : twoPhaseSimplexTotal domainMap objs constraints = result) :
    optimizeFurtherTotal result h objFunction = .ok none ↔
      (∀ var, var ∈ objFunction.objective → Mentions objs constraints var) ∧
        ∀ x, ¬ Feasible domainMap objs constraints x := by
  obtain ⟨fuel, hf⟩ := exists_fuel_twoPhaseSimplex_eq_ok_of_total h
  obtain ⟨fuel', ha⟩ := optimizeFurtherTotal_is_an_answer h objFunction
  rw [← optimizeFurther_no_outcome_iff (fuel' := fuel') hf]
  exact ⟨fun he => he ▸ ha, fun he => optimizeFurtherTotal_agrees h he⟩

/-- **When there is an outcome**: exactly when every variable of the objective
is mentioned by the problem and the problem has a feasible point. With the two
theorems before it, this says which of the three answers is given. -/
theorem optimizeFurtherTotal_outcome_iff
    (h : twoPhaseSimplexTotal domainMap objs constraints = result) :
    (∃ o, optimizeFurtherTotal result h objFunction = .ok (some o)) ↔
      (∀ var, var ∈ objFunction.objective → Mentions objs constraints var) ∧
        ∃ x, Feasible domainMap objs constraints x := by
  obtain ⟨fuel, hf⟩ := exists_fuel_twoPhaseSimplex_eq_ok_of_total h
  obtain ⟨fuel', ha⟩ := optimizeFurtherTotal_is_an_answer h objFunction
  constructor
  · rintro ⟨o, ho⟩
    rw [ho] at ha
    refine ⟨fun var hvar => Classical.byContradiction fun hn => ?_, optimizeFurther_feasible hf ha⟩
    obtain ⟨e, he⟩ := (optimizeFurther_rejects_iff (fuel' := fuel') hf).mpr ⟨var, hvar, hn⟩
    rw [ha] at he
    cases he
  · rintro ⟨hobj, x, hx⟩
    cases hanswer : optimizeFurtherTotal result h objFunction with
    | error e =>
      rw [hanswer] at ha
      obtain ⟨var, hvar, hn⟩ := (optimizeFurther_rejects_iff hf).mp ⟨e, ha⟩
      exact absurd (hobj var hvar) hn
    | ok answer =>
      cases answer with
      | none =>
        rw [hanswer] at ha
        exact absurd hx (optimizeFurther_infeasible hf ha x)
      | some o => exact ⟨o, rfl⟩

end Further

end Linear.Simplex
