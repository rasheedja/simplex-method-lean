import Linear

/-!
The lemmas of `Proofs/ExceptLemmas.lean` and `Proofs/Fuel.lean`, and
`mapAccumLM_eq_ok_of_forall`, applied in the shapes later proofs will meet.
Nothing here is part of the development; it checks that the statements fit
their uses.

    nix develop -c lake env lean docs/process/proof-fuel/impl-check/Usage.lean

The expected result is exit 0 and no output.
-/

set_option autoImplicit false

open Linear.Simplex Std

namespace FuelUsage

/-! ## Termination shape: raise each run's fuel to a common amount

The plan reviewer's `optimizeAllObjectives_terminates`, with the names of the
library: `optimizeOne_eq_ok_of_le` and `mapM_eq_ok_of_forall`. -/

theorem optimizeAllObjectives_terminates (originalVars : TreeSet Var)
    (transforms : List VarTransform) (feasibleSystem : FeasibleSystem)
    (objPairs : List (ObjectiveFunction × ObjectiveFunction))
    (h : ∀ pair ∈ objPairs, ∃ fuel r,
      optimizeAllObjectives.optimizeOne fuel originalVars transforms feasibleSystem pair = .ok r) :
    ∃ fuel rs,
      optimizeAllObjectives fuel originalVars transforms feasibleSystem objPairs = .ok rs := by
  have key : ∃ fuel, ∀ pair ∈ objPairs, ∃ r,
      optimizeAllObjectives.optimizeOne fuel originalVars transforms feasibleSystem pair
        = .ok r := by
    induction objPairs with
    | nil => exact ⟨0, fun _ hp => nomatch hp⟩
    | cons p ps ih =>
      obtain ⟨n, r, hr⟩ := h p List.mem_cons_self
      obtain ⟨m, hm⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      refine ⟨max n m, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨r, optimizeOne_eq_ok_of_le (Nat.le_max_left ..) hr⟩
      · obtain ⟨r', hr'⟩ := hm q hq
        exact ⟨r', optimizeOne_eq_ok_of_le (Nat.le_max_right ..) hr'⟩
  obtain ⟨fuel, hfuel⟩ := key
  exact ⟨fuel, mapM_eq_ok_of_forall hfuel⟩

/-! ## Soundness shapes: a successful run taken apart -/

/-- `Sound.objectives`, for `optimizeAllObjectives`: `map_of_mapM_eq_ok`, with
`bind_eq_ok` and `pure_eq_ok` through `optimizeOne`. -/
example {fuel : Nat} {originalVars : TreeSet Var} {transforms : List VarTransform}
    {feasibleSystem : FeasibleSystem} {objPairs : List (ObjectiveFunction × ObjectiveFunction)}
    {rs : List ObjectiveResult}
    (h : optimizeAllObjectives fuel originalVars transforms feasibleSystem objPairs = .ok rs) :
    rs.map (·.objectiveFunction) = objPairs.map (·.1) := by
  unfold optimizeAllObjectives at h
  refine map_of_mapM_eq_ok (fun pair r hr => ?_) h
  obtain ⟨origObj, transformedObj⟩ := pair
  unfold optimizeAllObjectives.optimizeOne at hr
  obtain ⟨outcome, -, hr⟩ := bind_eq_ok.mp hr
  obtain rfl := pure_eq_ok.mp hr
  rfl

/-- `∀ r ∈ result.objectiveResults`: `exists_of_mem_of_mapM_eq_ok`. -/
example {fuel : Nat} {originalVars : TreeSet Var} {transforms : List VarTransform}
    {feasibleSystem : FeasibleSystem} {objPairs : List (ObjectiveFunction × ObjectiveFunction)}
    {rs : List ObjectiveResult} {r : ObjectiveResult}
    (h : optimizeAllObjectives fuel originalVars transforms feasibleSystem objPairs = .ok rs)
    (hr : r ∈ rs) :
    ∃ pair ∈ objPairs,
      optimizeAllObjectives.optimizeOne fuel originalVars transforms feasibleSystem pair = .ok r :=
  exists_of_mem_of_mapM_eq_ok h hr

/-- By position, with the length. -/
example {fuel : Nat} {originalVars : TreeSet Var} {transforms : List VarTransform}
    {feasibleSystem : FeasibleSystem} {objPairs : List (ObjectiveFunction × ObjectiveFunction)}
    {rs : List ObjectiveResult}
    (h : optimizeAllObjectives fuel originalVars transforms feasibleSystem objPairs = .ok rs)
    (i : Nat) (hi : i < objPairs.length) :
    optimizeAllObjectives.optimizeOne fuel originalVars transforms feasibleSystem objPairs[i]
      = .ok (rs[i]'(by rw [length_of_mapM_eq_ok h]; exact hi)) :=
  getElem_of_mapM_eq_ok h i hi _

/-- An error of `optimizeAllObjectives` is the error of one objective. -/
example {fuel : Nat} {originalVars : TreeSet Var} {transforms : List VarTransform}
    {feasibleSystem : FeasibleSystem} {objPairs : List (ObjectiveFunction × ObjectiveFunction)}
    {e : SolverError}
    (h : optimizeAllObjectives fuel originalVars transforms feasibleSystem objPairs = .error e) :
    ∃ pair ∈ objPairs,
      optimizeAllObjectives.optimizeOne fuel originalVars transforms feasibleSystem pair
        = .error e :=
  exists_of_mapM_eq_error h

/-- A `match` with a `pure` branch, split on a hypothesis. -/
example {fuel : Nat} {reservedVars : TreeSet Var} {system : List PolyConstraint}
    {r : Option FeasibleSystem}
    (h : findFeasibleSolutionReserving fuel reservedVars system = .ok r) :
    r = none ∨ runPhaseOne fuel reservedVars system = .ok r := by
  unfold findFeasibleSolutionReserving at h
  split at h
  · exact Or.inl (pure_eq_ok.mp h).symm
  · exact Or.inr h

/-- An error of a bind: which step failed. -/
example {fuel : Nat} {objFunction : ObjectiveFunction} {feasibleSystem : FeasibleSystem}
    {e : SolverError} (h : optimizeFeasibleSystem fuel objFunction feasibleSystem = .error e) :
    ∃ dict, simplexPivot fuel feasibleSystem.objectiveVar dict = .error e := by
  unfold optimizeFeasibleSystem at h
  rcases bind_eq_error.mp h with h | ⟨mResult, -, h⟩
  · exact ⟨_, h⟩
  · split at h
    · exact absurd h pure_ne_error
    · exact absurd h pure_ne_error

/-! ## The four `simp` lemmas decide the leaves of a `do` block -/

example {b : Nat} (h : (throw .outOfFuel : Except SolverError Nat) = .ok b) : False := by
  simp at h

example {a b : Nat} (h : (pure a : Except SolverError Nat) = .ok b) : a = b := by
  simpa using h

example {a : Nat} {e : SolverError} (h : (pure a : Except SolverError Nat) = .error e) :
    False := by
  simp at h

example {e e' : SolverError} (h : (throw e : Except SolverError Nat) = .error e') : e = e' := by
  simpa using h

example (x : Nat) :
    (do
      let y ← (pure (x + 1) : Except SolverError Nat)
      if y = 0 then throw SolverError.outOfFuel else pure y) = .ok (x + 1) := by
  simp only [pure_eq, ok_bind, Nat.add_one_ne_zero, ↓reduceIte]

/-! ## One step of `simplexPivot` -/

/-- The pivot case, forwards, then `bind_eq_ok`. -/
example {fuel : Nat} {v e l : Var} {d : Dict} {row : DictValue} {r : Option Dict}
    (h : d[v]? = some row)
    (he : (row.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? = some e)
    (hr : simplexPivot.ratioTest v d e = some l)
    (hok : simplexPivot (fuel + 1) v d = .ok r) :
    ∃ d', pivot l e d = .ok d' ∧ simplexPivot fuel v d' = .ok r := by
  rw [simplexPivot_succ_of_pivot h he hr] at hok
  exact bind_eq_ok.mp hok

/-- The unfolding, backwards: an answer of a step is one of three cases. -/
example {fuel : Nat} {v : Var} {d : Dict} {r : Option Dict}
    (hok : simplexPivot (fuel + 1) v d = .ok r) :
    r = some d ∨ r = none ∨ ∃ l e d', pivot l e d = .ok d' ∧ simplexPivot fuel v d' = .ok r := by
  rw [simplexPivot_succ] at hok
  split at hok
  · cases hok
  · split at hok
    · exact Or.inl (Except.ok.inj hok).symm
    · split at hok
      · exact Or.inr (Or.inl (Except.ok.inj hok).symm)
      · obtain ⟨d', hd', hrest⟩ := bind_eq_ok.mp hok
        exact Or.inr (Or.inr ⟨_, _, d', hd', hrest⟩)

/-- The other three cases, forwards. -/
example {fuel : Nat} {v : Var} {d : Dict} (h : d[v]? = none) :
    ∃ m, simplexPivot (fuel + 1) v d = .error (.impossible m) :=
  ⟨_, simplexPivot_succ_of_missing h⟩

example {fuel : Nat} {v : Var} {d : Dict} {row : DictValue} (h : d[v]? = some row)
    (hopt : (row.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? = none) :
    simplexPivot (fuel + 1) v d = .ok (some d) :=
  simplexPivot_succ_of_optimal h hopt

example {fuel : Nat} {v e : Var} {d : Dict} {row : DictValue} (h : d[v]? = some row)
    (he : (row.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? = some e)
    (hr : simplexPivot.ratioTest v d e = none) :
    simplexPivot (fuel + 1) v d = .ok none :=
  simplexPivot_succ_of_unbounded h he hr

/-! ## `Refines`, used directly -/

/-- The form the header of `Fuel.lean` gives for a function without its own
"impossible" theorem. -/
example {fuel fuel' : Nat} (hle : fuel ≤ fuel') {reservedVars : TreeSet Var}
    {system : List PolyConstraint} {m : String}
    (h : runPhaseOne fuel reservedVars system = .error (.impossible m)) :
    runPhaseOne fuel' reservedVars system = .error (.impossible m) :=
  (runPhaseOne_refines hle reservedVars system).eq_impossible h

/-- Out of fuel with more means out of fuel with less. -/
example {fuel fuel' : Nat} (hle : fuel ≤ fuel') {domainMap : VarDomainMap}
    {objs : List ObjectiveFunction} {constraints : List PolyConstraint}
    (h : twoPhaseSimplex fuel' domainMap objs constraints = .error .outOfFuel) :
    twoPhaseSimplex fuel domainMap objs constraints = .error .outOfFuel :=
  (twoPhaseSimplex_refines hle domainMap objs constraints).eq_outOfFuel h

/-- Fuel raised in two steps. -/
example {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) (v : Var) (d : Dict) :
    Refines (simplexPivot a v d) (simplexPivot c v d) :=
  (simplexPivot_refines hab v d).trans (simplexPivot_refines hbc v d)

/-- A fueled function written after this branch gets its `_refines` from the
three rules. -/
def pivotTwice (fuel : Nat) (v : Var) (d : Dict) : Except SolverError (Option Dict) := do
  let first ← simplexPivot fuel v d
  match first with
  | none => pure none
  | some d' => simplexPivot fuel v d'

example {fuel fuel' : Nat} (hle : fuel ≤ fuel') (v : Var) (d : Dict) :
    Refines (pivotTwice fuel v d) (pivotTwice fuel' v d) := by
  unfold pivotTwice
  refine Refines.bind (simplexPivot_refines hle v d) (fun first => ?_)
  split
  · exact Refines.refl _
  · exact simplexPivot_refines hle v _

/-! ## `solve` and the specification -/

/-- The three fields of `Correct`, with the one this branch proves. -/
example (hsound : ∀ fuel, Sound (solve fuel)) (hterm : Terminates solve) : Correct solve :=
  ⟨hsound, hterm, solve_fuelMonotone⟩

/-- The owner's corollary, as a statement about "impossible". -/
example (hterm : Terminates solve) {fuel : Nat} {domainMap : VarDomainMap}
    {objs : List ObjectiveFunction} {constraints : List PolyConstraint} {m : String} :
    twoPhaseSimplex fuel domainMap objs constraints ≠ .error (.impossible m) := by
  intro he
  cases only_error_is_outOfFuel hterm he

/-- `solve` gives no answer exactly when the solver reports an error. -/
example {fuel : Nat} {domainMap : VarDomainMap} {objs : List ObjectiveFunction}
    {constraints : List PolyConstraint} :
    solve fuel domainMap objs constraints = none ↔
      ∃ e, twoPhaseSimplex fuel domainMap objs constraints = .error e :=
  toOption_eq_none

/-- With `Terminates`, "no answer" is "out of fuel". -/
example (hterm : Terminates solve) {fuel : Nat} {domainMap : VarDomainMap}
    {objs : List ObjectiveFunction} {constraints : List PolyConstraint}
    (h : solve fuel domainMap objs constraints = none) :
    twoPhaseSimplex fuel domainMap objs constraints = .error .outOfFuel := by
  obtain ⟨e, he⟩ := toOption_eq_none.mp h
  rw [he, only_error_is_outOfFuel hterm he]

/-- Two answers of `solve` agree, whatever the fuels. -/
example {fuel fuel' : Nat} {domainMap : VarDomainMap} {objs : List ObjectiveFunction}
    {constraints : List PolyConstraint} {r r' : SimplexResult}
    (h : solve fuel domainMap objs constraints = some r)
    (h' : solve fuel' domainMap objs constraints = some r') : r = r' :=
  twoPhaseSimplex_ok_unique (solve_eq_some_iff.mp h) (solve_eq_some_iff.mp h')

/-- Every outcome is an answer or an error. -/
example (fuel : Nat) (domainMap : VarDomainMap) (objs : List ObjectiveFunction)
    (constraints : List PolyConstraint) :
    (∃ r, solve fuel domainMap objs constraints = some r) ∨
      solve fuel domainMap objs constraints = none := by
  rcases eq_ok_or_eq_error (twoPhaseSimplex fuel domainMap objs constraints) with ⟨r, hr⟩ | ⟨e, he⟩
  · exact Or.inl ⟨r, solve_eq_some_iff.mpr hr⟩
  · exact Or.inr (toOption_eq_none.mpr ⟨e, he⟩)

/-! ## The invariant forms, on small steps that can throw -/

/-- `foldlM_eq_ok_of_forall`: the step answers only from a state within the
bound, and keeps the bound. -/
example (xs : List Nat) :
    ∃ r, xs.foldlM
      (fun (acc : Nat) (x : Nat) =>
        if acc ≤ 100 then (pure (min (acc + x) 100) : Except String Nat) else throw "too big")
      0 = .ok r ∧ r ≤ 100 := by
  refine foldlM_eq_ok_of_forall (fun acc => acc ≤ 100) (Nat.zero_le _) (fun b x _ hb => ?_)
  refine ⟨min (b + x) 100, ?_, Nat.min_le_right ..⟩
  simp only [hb, ↓reduceIte, pure_eq]

/-- `foldlM_eq_ok_induction`: the same bound, from a run known to answer. -/
example (xs : List Nat) (r : Nat)
    (h : xs.foldlM
      (fun (acc : Nat) (x : Nat) =>
        if acc ≤ 100 then (pure (min (acc + x) 100) : Except String Nat) else throw "too big")
      0 = .ok r) : r ≤ 100 := by
  refine foldlM_eq_ok_induction (fun acc => acc ≤ 100) h (Nat.zero_le _) (fun b x b' _ hb hb' => ?_)
  simp only [hb, ↓reduceIte] at hb'
  rw [← pure_eq_ok.mp hb']
  exact Nat.min_le_right ..

/-- `foldlM_cons_eq_ok` and `foldlM_nil_eq_ok`, by hand. -/
example (f : Nat → Nat → Except String Nat) (b r x : Nat) (h : [x].foldlM f b = .ok r) :
    f b x = .ok r := by
  obtain ⟨b', hb', h⟩ := foldlM_cons_eq_ok.mp h
  rw [← foldlM_nil_eq_ok.mp h]
  exact hb'

/-- `mapAccumLM_eq_ok_of_forall`: the step answers according to the input, as
`toTableauRow` does, so the invariant is `True` and `x ∈ xs` does the work. -/
example (xs : List Nat) (h : ∀ x ∈ xs, x ≠ 0) :
    ∃ s ys, mapAccumLM
      (fun (s : Nat) (x : Nat) =>
        if x = 0 then (throw "zero" : Except String (Nat × Nat)) else pure (s + x, s))
      0 xs = .ok (s, ys) ∧ True := by
  refine mapAccumLM_eq_ok_of_forall (fun _ => True) trivial (fun s x hx _ => ?_)
  refine ⟨s + x, s, ?_, trivial⟩
  simp only [h x hx, ↓reduceIte, pure_eq]

/-- The same in other universes: the state, the inputs and the outputs need not
share one. -/
example {σ : Type 1} {α : Type 2} {β : Type} (f : σ → α → Except String (σ × β)) (s : σ)
    (xs : List α) (h : ∀ s x, ∃ s' y, f s x = .ok (s', y)) :
    ∃ s' ys, mapAccumLM f s xs = .ok (s', ys) ∧ True :=
  mapAccumLM_eq_ok_of_forall (fun _ => True) trivial
    (fun s x _ _ => (h s x).elim fun s' hy => hy.elim fun y hy => ⟨s', y, hy, trivial⟩)

/-- `mapM` over inputs in a higher universe than the outputs. -/
example {α : Type 1} (f : α → Except String Nat) (xs : List α) (ys : List Nat)
    (h : xs.mapM f = .ok ys) : ys.length = xs.length :=
  length_of_mapM_eq_ok h

end FuelUsage
