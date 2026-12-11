import Linear.Simplex.SpecTermination
import Linear.Simplex.SpecSanity

/-!
# Checked facts about the termination specification

`SpecTermination.lean`, like `Spec.lean`, has to be read and agreed with by a
human. This file helps with that reading. It adds nothing to the
specification. One construction of it is used by a solver: the port's total
solver is `totalByDoubling` applied to `solve` (`Solver/Total.lean`). Every
statement below is a fact *about* the definitions in `SpecTermination.lean`,
and Lean has checked each one, so the reader need not take it on trust.
Nothing here is about a particular solver.

How to read it: look only at the statements (the text between `theorem` and
`:=`), not at the proofs after `:=`. If the file compiles, the statements are
true. A statement `¬ Correct s` says the solver `s` is rejected by the
specification.

Contents:

* A correct solver has exactly one answer per problem, and gives it from some
  amount of fuel on.
* Wrong solvers are rejected, so the specification is not vacuous. Each of the
  three fields of `Correct` rejects a solver that the other two accept.
* `Correct` puts no limit on how much fuel is needed (`correct_delay`).
* "There is a bound on the fuel" says nothing more than `Terminates`.
* From a correct fueled solver, a total solver that is `Sound`, and the
  converse. So `Correct` of a fueled solver and `Sound` of a total solver have
  the same content.
-/

namespace Linear.Simplex.SpecTerminationSanity

/-! ## One answer per problem

`Correct` pins down a unique answer for each problem, and `FuelMonotone` alone
is what does it. -/

/-- Two answers to the same problem, at any two amounts of fuel, are equal. -/
theorem answer_unique {solve : FueledSolver} (h : FuelMonotone solve)
    {domainMap : VarDomainMap} {objs : List ObjectiveFunction} {constraints : List PolyConstraint}
    {fuel₁ fuel₂ : Nat} {result₁ result₂ : SimplexResult}
    (h₁ : solve fuel₁ domainMap objs constraints = some result₁)
    (h₂ : solve fuel₂ domainMap objs constraints = some result₂) : result₁ = result₂ := by
  have a := h domainMap objs constraints fuel₁ (max fuel₁ fuel₂) result₁ h₁ (Nat.le_max_left ..)
  have b := h domainMap objs constraints fuel₂ (max fuel₁ fuel₂) result₂ h₂ (Nat.le_max_right ..)
  rw [a] at b
  exact Option.some.inj b

/-- A correct solver has exactly one answer per problem: some fuel gives it, and
no fuel gives a different one. -/
theorem correct_exactly_one_answer {solve : FueledSolver} (h : Correct solve)
    (domainMap : VarDomainMap) (objs : List ObjectiveFunction) (constraints : List PolyConstraint) :
    ∃ result, (∃ fuel, solve fuel domainMap objs constraints = some result) ∧
      ∀ fuel' result', solve fuel' domainMap objs constraints = some result' → result' = result := by
  obtain ⟨fuel, result, hr⟩ := h.terminates domainMap objs constraints
  exact ⟨result, ⟨fuel, hr⟩, fun _ _ hr' => answer_unique h.monotone hr' hr⟩

/-- From some amount of fuel on, a correct solver always gives that answer. -/
theorem correct_eventually_constant {solve : FueledSolver} (h : Correct solve)
    (domainMap : VarDomainMap) (objs : List ObjectiveFunction) (constraints : List PolyConstraint) :
    ∃ fuel result, ∀ fuel', fuel ≤ fuel' → solve fuel' domainMap objs constraints = some result := by
  obtain ⟨fuel, result, hr⟩ := h.terminates domainMap objs constraints
  exact ⟨fuel, result, fun fuel' hle => h.monotone domainMap objs constraints fuel fuel' result hr hle⟩

/-! ## The specification is not vacuous: wrong solvers are rejected

Together with `evenOnly_sound_terminates_not_monotone` further down, these show
that each of the three fields of `Correct` rejects a solver the other two
accept. -/

/-- A solver that ignores its fuel and never answers is sound and monotone, and
is rejected by `Terminates`. -/
theorem not_terminates_never : ¬ Terminates (fun _ _ _ _ => none) := by
  intro h
  obtain ⟨_, _, hr⟩ := h ⟨∅⟩ [] []
  cases hr

/-- The solver that never answers passes the other two fields of `Correct`. -/
theorem sound_and_monotone_never :
    (∀ fuel : Nat, Sound ((fun _ _ _ _ => none : FueledSolver) fuel)) ∧
      FuelMonotone (fun _ _ _ _ => none) :=
  ⟨fun _ => SpecSanity.sound_none, fun _ _ _ _ _ _ h => by cases h⟩

/-- A solver that always answers "infeasible" at once terminates and is
monotone. Only `sound` rejects it. -/
theorem terminates_and_monotone_alwaysInfeasible :
    Terminates (fun _ _ _ _ => some ⟨none, [], [], ∅⟩) ∧
      FuelMonotone (fun _ _ _ _ => some ⟨none, [], [], ∅⟩) :=
  ⟨fun _ _ _ => ⟨0, _, rfl⟩, fun _ _ _ _ _ _ h _ => h⟩

/-- So the solver that always answers "infeasible" is not `Correct`. -/
theorem not_correct_alwaysInfeasible :
    ¬ Correct (fun _ _ _ _ => some ⟨none, [], [], ∅⟩) :=
  fun h => SpecSanity.not_sound_alwaysInfeasible (h.sound 0)

/-! ## What a correct solver can be turned into without losing correctness

Each construction below takes a solver `solve` that is `Correct` and builds
another one. They show what `Correct` does and does not rule out. -/

/-- A solver that answers less often, and otherwise the same, is still sound. -/
theorem sound_of_answers_subset {s s' : Solver}
    (hsub : ∀ domainMap objs constraints result,
      s' domainMap objs constraints = some result → s domainMap objs constraints = some result)
    (h : Sound s) : Sound s' where
  infeasible := fun d o c r hr => h.infeasible d o c r (hsub d o c r hr)
  feasible := fun d o c r hr => h.feasible d o c r (hsub d o c r hr)
  objectives := fun d o c r hr => h.objectives d o c r (hsub d o c r hr)
  optimal := fun d o c r hr => h.optimal d o c r (hsub d o c r hr)
  keys := fun d o c r hr => h.keys d o c r (hsub d o c r hr)
  unbounded := fun d o c r hr => h.unbounded d o c r (hsub d o c r hr)

/-- Refuses to answer until the fuel reaches `wait problem`. -/
def delay (wait : VarDomainMap → List ObjectiveFunction → List PolyConstraint → Nat)
    (solve : FueledSolver) : FueledSolver :=
  fun fuel domainMap objs constraints =>
    if fuel < wait domainMap objs constraints then none else solve fuel domainMap objs constraints

/-- `Correct` puts no limit on how much fuel is needed. Whatever function of the
problem `wait` is (it need not be computable, and can grow as fast as one
likes), a correct solver made to refuse all fuel below `wait problem` is still
correct. -/
theorem correct_delay (wait : VarDomainMap → List ObjectiveFunction → List PolyConstraint → Nat)
    {solve : FueledSolver} (h : Correct solve) : Correct (delay wait solve) where
  sound := fun fuel => sound_of_answers_subset (s := solve fuel)
    (by
      intro d o c r hr
      unfold delay at hr
      split at hr
      · cases hr
      · exact hr)
    (h.sound fuel)
  terminates := by
    intro d o c
    obtain ⟨fuel, result, hr⟩ := h.terminates d o c
    refine ⟨max fuel (wait d o c), result, ?_⟩
    have hge : ¬ max fuel (wait d o c) < wait d o c := Nat.not_lt.mpr (Nat.le_max_right ..)
    simp only [delay, hge, ite_false]
    exact h.monotone d o c fuel _ result hr (Nat.le_max_left ..)
  monotone := by
    intro d o c fuel fuel' result hr hle
    unfold delay at hr ⊢
    split at hr
    · cases hr
    · rename_i hge
      have hge' : ¬ fuel' < wait d o c := fun hlt => hge (Nat.lt_of_le_of_lt hle hlt)
      simp only [hge', ite_false]
      exact h.monotone d o c fuel fuel' result hr hle

/-- Answers only when the fuel is even. -/
def evenOnly (solve : FueledSolver) : FueledSolver :=
  fun fuel domainMap objs constraints =>
    if fuel % 2 = 0 then solve fuel domainMap objs constraints else none

/-- `FuelMonotone` does not follow from the other two fields. A correct solver
made to answer only on even fuel still terminates and is sound at every fuel,
but giving it one more unit of fuel can take the answer away. -/
theorem evenOnly_sound_terminates_not_monotone {solve : FueledSolver} (h : Correct solve) :
    (∀ fuel, Sound (evenOnly solve fuel)) ∧ Terminates (evenOnly solve) ∧
      ¬ FuelMonotone (evenOnly solve) := by
  refine ⟨fun fuel => sound_of_answers_subset (s := solve fuel) ?_ (h.sound fuel), ?_, ?_⟩
  · intro d o c r hr
    unfold evenOnly at hr
    split at hr
    · exact hr
    · cases hr
  · intro d o c
    obtain ⟨fuel, result, hr⟩ := h.terminates d o c
    refine ⟨2 * fuel, result, ?_⟩
    have heven : 2 * fuel % 2 = 0 := by omega
    simp only [evenOnly, heven, ite_true]
    exact h.monotone d o c fuel _ result hr (by omega)
  · intro hmono
    obtain ⟨fuel, result, hr⟩ := h.terminates ⟨∅⟩ [] []
    have heven : 2 * fuel % 2 = 0 := by omega
    have hodd : ¬ (2 * fuel + 1) % 2 = 0 := by omega
    have h0 : evenOnly solve (2 * fuel) ⟨∅⟩ [] [] = some result := by
      simp only [evenOnly, heven, ite_true]
      exact h.monotone ⟨∅⟩ [] [] fuel _ result hr (by omega)
    have h1 := hmono ⟨∅⟩ [] [] (2 * fuel) (2 * fuel + 1) result h0 (by omega)
    simp only [evenOnly, hodd, ite_false] at h1
    cases h1

/-! ## "There is a bound" says nothing more than `Terminates`

The specification does not demand a bound on the fuel that a caller can
compute. Inside a proposition it cannot. In Lean a function need not be
computable, so "there is a function giving enough fuel for each problem" is the
same statement as `Terminates`. A bound a caller can compute has to be a named
definition. -/

/-- "Some function of the problem gives enough fuel" is equivalent to
`Terminates`. -/
theorem terminates_iff_exists_bound (solve : FueledSolver) :
    Terminates solve ↔
      ∃ bound : VarDomainMap → List ObjectiveFunction → List PolyConstraint → Nat,
        ∀ domainMap objs constraints, ∃ result,
          solve (bound domainMap objs constraints) domainMap objs constraints = some result := by
  constructor
  · intro h
    exact ⟨fun d o c => (h d o c).choose, fun d o c => (h d o c).choose_spec⟩
  · rintro ⟨bound, hb⟩ d o c
    exact ⟨bound d o c, hb d o c⟩

/-! ## From a correct fueled solver to a total one

The end result of the project is `Sound` of a total solver (`TotalSolver` in
`SpecTermination.lean`). It can be had from `Correct` for free. `totalOf` tries
fuel 0, 1, 2, ... and returns the first answer. `totalByDoubling` tries fuel
1, 2, 4, ... instead, so it restarts about log₂(fuel needed) times, and no
restart costs more than the run that answers. Both are ordinary computable
functions (see the `#guard`s at the end): the proof of `Terminates` is only
what convinces Lean that the search stops. So a caller never has to know how
much fuel is enough. -/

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

/-- The total solver obtained from a fueled one by trying fuel 0, 1, 2, ... -/
def totalOf (solve : FueledSolver) (h : Terminates solve) : TotalSolver :=
  fun domainMap objs constraints =>
    let found :=
      firstFrom (fun fuel => (solve fuel domainMap objs constraints).isSome)
        (by
          obtain ⟨fuel, result, hr⟩ := h domainMap objs constraints
          exact ⟨fuel, by simp [hr]⟩)
        0 (fun _ hj => absurd hj (Nat.not_lt_zero _))
    (solve found.val domainMap objs constraints).get found.property

/-- Every answer of the total solver is an answer of the fueled one. -/
theorem totalOf_is_an_answer (solve : FueledSolver) (h : Terminates solve)
    (domainMap : VarDomainMap) (objs : List ObjectiveFunction) (constraints : List PolyConstraint) :
    ∃ fuel, solve fuel domainMap objs constraints = some (totalOf solve h domainMap objs constraints) :=
  ⟨_, (Option.some_get _).symm⟩

/-- The total solver made from a correct fueled solver is sound, and it always
answers because its type leaves it no other choice. -/
theorem sound_totalOf {solve : FueledSolver} (h : Correct solve) :
    Sound (totalOf solve h.terminates).toSolver :=
  sound_of_answers_from (totalOf_is_an_answer solve h.terminates) h.sound

/-- The total solver gives the answer the fueled solver gives, whatever fuel
that one was run with. -/
theorem totalOf_agrees {solve : FueledSolver} (h : Correct solve)
    {fuel : Nat} {domainMap : VarDomainMap} {objs : List ObjectiveFunction}
    {constraints : List PolyConstraint} {result : SimplexResult}
    (hr : solve fuel domainMap objs constraints = some result) :
    totalOf solve h.terminates domainMap objs constraints = result := by
  obtain ⟨fuel', hf⟩ := totalOf_is_an_answer solve h.terminates domainMap objs constraints
  exact answer_unique h.monotone hf hr

/-- The same, trying fuel 1, 2, 4, ... This is where `FuelMonotone` earns its
place: it is what makes skipping amounts of fuel safe. -/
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

/-- The doubling solver made from a correct fueled solver is sound. -/
theorem sound_totalByDoubling {solve : FueledSolver} (h : Correct solve) :
    Sound (totalByDoubling solve h.terminates h.monotone).toSolver :=
  sound_of_answers_from (totalByDoubling_is_an_answer solve h.terminates h.monotone) h.sound

/-- Both searches return the same answer. -/
theorem totalByDoubling_eq_totalOf {solve : FueledSolver} (h : Correct solve) :
    totalByDoubling solve h.terminates h.monotone = totalOf solve h.terminates := by
  funext d o c
  obtain ⟨fuel, hf⟩ := totalByDoubling_is_an_answer solve h.terminates h.monotone d o c
  exact (totalOf_agrees h hf).symm

/-- Conversely, a sound total solver is a correct fueled solver that ignores its
fuel. So "some fueled solver is `Correct`" and "some total solver is `Sound`"
say the same thing, and the second needs only `Sound` to state. -/
theorem correct_of_sound_total {total : TotalSolver} (h : Sound total.toSolver) :
    Correct (fun _ => total.toSolver) where
  sound := fun _ => h
  terminates := fun _ _ _ => ⟨0, _, rfl⟩
  monotone := fun _ _ _ _ _ _ hr _ => hr

/-! ### The searches run

A toy fueled solver that needs fuel 3 and then answers "infeasible" (it is not
sound; the point is only that the searches compute). -/

/-- Needs fuel 3, then answers "infeasible". -/
def toy : FueledSolver :=
  fun fuel _ _ _ => if fuel < 3 then none else some ⟨none, [], [], ∅⟩

theorem toy_terminates : Terminates toy := fun _ _ _ => ⟨3, ⟨none, [], [], ∅⟩, rfl⟩

theorem toy_monotone : FuelMonotone toy := by
  intro d o c fuel fuel' result hr hle
  unfold toy at hr ⊢
  split at hr
  · cases hr
  · rename_i hge
    have : ¬ fuel' < 3 := by omega
    simp only [this, ite_false]
    exact hr

-- `#guard` runs the compiled function and fails the build if the result is not
-- `true`. Both searches answer, and the toy's answer has no objective results.
#guard (totalOf toy toy_terminates ⟨∅⟩ [] []).objectiveResults.length == 0
#guard (totalByDoubling toy toy_terminates toy_monotone ⟨∅⟩ [] []).objectiveResults.length == 0
-- The first `n` with `n * n > 50` is 8.
#guard (firstFrom (fun n => n * n > 50) ⟨8, by decide⟩ 0
  (fun _ hj => absurd hj (Nat.not_lt_zero _))).val == 8

end Linear.Simplex.SpecTerminationSanity
