import Linear

/-!
Review round 1 of `proof/fuel`: the consumers the plan review had in mind,
written against the library only.

    nix develop -c lake env lean docs/process/proof-fuel/review-scratch/Usability.lean
-/

set_option autoImplicit false

namespace Linear.Simplex.ReviewFuel

open Std

/-! ## 0. Statements: the two results against the spec, no extra hypothesis -/

example : FuelMonotone solve := solve_fuelMonotone
example (sound : ∀ fuel, Sound (solve fuel)) (term : Terminates solve) : Correct solve :=
  ⟨sound, term, solve_fuelMonotone⟩
example : Terminates solve → ∀ fuel dm objs cs e,
    twoPhaseSimplex fuel dm objs cs = .error e → e = .outOfFuel :=
  fun h _ _ _ _ _ he => only_error_is_outOfFuel h he

/-! ## 1. `runPhaseOne ... = .ok (some fs)` taken apart with the bind lemmas -/

theorem runPhaseOne_artificialVars_lt_objectiveVar {fuel : Nat} {rv : TreeSet Var}
    {cs : List PolyConstraint} {fs : FeasibleSystem}
    (h : runPhaseOne fuel rv cs = .ok (some fs)) :
    ∀ a ∈ fs.artificialVars, a < fs.objectiveVar := by
  unfold runPhaseOne at h
  dsimp only at h
  obtain ⟨⟨systemWithBasicVars, artificialVars⟩, hart, h⟩ := bind_eq_ok.mp h
  dsimp only at h
  have key : ∀ (m : Var), ∀ a ∈ artificialVars, a < artificialVars.max?.getD m + 1 :=
    fun m a ha => Nat.lt_succ_of_le (List.le_max?_getD_of_mem ha)
  split at h
  · obtain rfl : _ = fs := by simpa using h
    exact key _
  · obtain ⟨mPhase1Dict, hpivot, h⟩ := bind_eq_ok.mp h
    split at h
    next phase1Dict =>
      split at h
      · exact absurd h throw_ne_ok
      next row hrow =>
        split at h
        · obtain ⟨dict, hdict, h⟩ := bind_eq_ok.mp h
          obtain rfl : _ = fs := by simpa using h
          exact key _
        · split at h
          · simp at h
          · simp at h
    · simp at h

/-! ## 2. An invariant through `removeArtificialBasics` -/

theorem pivot_eq_ok_iff (l e : Var) (d d' : Dict) :
    pivot l e d = .ok d' ↔
      ∃ row coeff, d[l]? = some row ∧ row.varMapSum[e]? = some coeff ∧
        d' = pivot.updatedRows l e d (pivot.pivotEnteringRow l e row coeff) := by
  unfold pivot
  split
  next h => simp [h]
  next row h =>
    split
    next coeff h' =>
      simp only [h, h', Option.some.injEq, exists_and_left, exists_eq_left', pure_eq_ok]
      exact eq_comm
    next h' => simp [h, h']

theorem mem_of_pivot_eq_ok {l e : Var} {d d' : Dict} (h : pivot l e d = .ok d') (k : Var) :
    k ∈ d' ↔ k = e ∨ (k ≠ l ∧ k ∈ d) := by
  obtain ⟨row, coeff, -, -, rfl⟩ := (pivot_eq_ok_iff l e d d').mp h
  simp only [pivot.updatedRows, TreeMap.mem_insert, TreeMap.mem_map, TreeMap.mem_erase,
    compare_eq_iff_eq, ne_eq, @eq_comm _ e k, @eq_comm _ l k]

/-- One step: the keys afterwards. -/
theorem removeBasic_eq_ok {avSet : TreeSet Var} {d d' : Dict} {a : Var}
    (ha : a ∈ avSet)
    (h : runPhaseOne.removeArtificialBasics.removeBasic avSet d a = .ok d') :
    a ∉ d' ∧ ∀ k ∈ d', k ∈ d ∨ k ∉ avSet := by
  unfold runPhaseOne.removeArtificialBasics.removeBasic at h
  split at h
  next hnone =>
    obtain rfl : d = d' := by simpa using h
    exact ⟨by rw [TreeMap.mem_iff_isSome_getElem?, hnone]; simp, fun k hk => Or.inl hk⟩
  next row hrow =>
    split at h
    · exact absurd h throw_ne_ok
    · split at h
      next hmin =>
        obtain rfl : _ = d' := by simpa using h
        exact ⟨by simp, fun k hk => Or.inl (TreeMap.mem_of_mem_erase hk)⟩
      next e hmin =>
        rw [TreeMap.minKey?_eq_some_iff_mem_and_forall] at hmin
        have he : e ∉ avSet := ((mem_withoutKeys _ _ _).mp (TreeMap.mem_of_mem_filter hmin.1)).2
        refine ⟨?_, fun k hk => ?_⟩
        · rw [mem_of_pivot_eq_ok h]
          rintro (rfl | ⟨hne, -⟩)
          · exact he ha
          · exact hne rfl
        · rcases (mem_of_pivot_eq_ok h k).mp hk with rfl | ⟨-, hk⟩
          · exact Or.inr he
          · exact Or.inl hk

/-- (a) A plain invariant with `foldlM_eq_ok_induction`: no key is gained
except non-artificial ones. Direct. -/
theorem removeArtificialBasics_keys {avs : List Var} {avSet : TreeSet Var} {d d' : Dict}
    (hsub : ∀ a ∈ avs, a ∈ avSet)
    (h : runPhaseOne.removeArtificialBasics avs avSet d = .ok d') :
    ∀ k ∈ d', k ∈ d ∨ k ∉ avSet := by
  unfold runPhaseOne.removeArtificialBasics at h
  obtain ⟨mid, hfold, h⟩ := bind_eq_ok.mp h
  obtain rfl := pure_eq_ok.mp h
  intro k hk
  rw [TreeMap.mem_map] at hk
  exact foldlM_eq_ok_induction (fun m => ∀ k ∈ m, k ∈ d ∨ k ∉ avSet) hfold
    (fun k hk => Or.inl hk)
    (fun b x b' hx hP hstep k hk =>
      ((removeBasic_eq_ok (hsub x hx) hstep).2 k hk).elim (hP k) Or.inr) k hk

/-- (b) The property the fold is for: afterwards no artificial is basic. Each
step achieves it for its own element, and every later step keeps it. This is
not an invariant of the state alone, so `foldlM_eq_ok_induction` does not
apply as it stands; by hand it is an induction with `foldlM_cons_eq_ok`. -/
theorem removeArtificialBasics_not_mem_byHand {avs : List Var} {avSet : TreeSet Var}
    {d d' : Dict} (hsub : ∀ a ∈ avs, a ∈ avSet)
    (h : avs.foldlM (runPhaseOne.removeArtificialBasics.removeBasic avSet) d = .ok d') :
    ∀ a ∈ avSet, a ∈ avs ∨ a ∉ d → a ∉ d' := by
  induction avs generalizing d with
  | nil =>
    obtain rfl := foldlM_nil_eq_ok.mp h
    intro a _ ha
    rcases ha with ha | ha
    · cases ha
    · exact ha
  | cons x xs ih =>
    obtain ⟨mid, hstep, hrest⟩ := foldlM_cons_eq_ok.mp h
    obtain ⟨hx, hkeys⟩ := removeBasic_eq_ok (hsub x List.mem_cons_self) hstep
    intro a ha hor
    refine ih (fun a ha => hsub a (List.mem_cons_of_mem _ ha)) hrest a ha ?_
    rcases hor with hmem | hnot
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · exact Or.inr hx
      · exact Or.inl hmem
    · exact Or.inr (fun hmid => (hkeys a hmid).elim hnot (fun h => h ha))

/-- The lemma (b) wants: a goal per element, reached by that element's step and
kept by every step. -/
theorem foldlM_eq_ok_forall_mem {ε : Type} {α β : Type} {f : β → α → Except ε β}
    (Q : α → β → Prop) {xs : List α} {b r : β} (h : xs.foldlM f b = .ok r)
    (hreach : ∀ b x b', x ∈ xs → f b x = .ok b' → Q x b')
    (hkeep : ∀ b x b' y, x ∈ xs → y ∈ xs → Q y b → f b x = .ok b' → Q y b') :
    ∀ x ∈ xs, Q x r := by
  -- Generalised: elements already done (`Q y b`) stay done.
  suffices key : ∀ (ys : List α) (b : β), ys.foldlM f b = .ok r → (∀ y ∈ ys, y ∈ xs) →
      ∀ y ∈ xs, (y ∈ ys ∨ Q y b) → Q y r from
    fun x hx => key xs b h (fun _ hy => hy) x hx (Or.inl hx)
  intro ys
  induction ys with
  | nil =>
    intro b h _ y _ hor
    obtain rfl := foldlM_nil_eq_ok.mp h
    rcases hor with hmem | hQ
    · cases hmem
    · exact hQ
  | cons x ys ih =>
    intro b h hsub y hy hor
    obtain ⟨b', hstep, hrest⟩ := foldlM_cons_eq_ok.mp h
    have hx : x ∈ xs := hsub x List.mem_cons_self
    refine ih b' hrest (fun z hz => hsub z (List.mem_cons_of_mem _ hz)) y hy ?_
    rcases hor with hmem | hQ
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · exact Or.inr (hreach b y b' hx hstep)
      · exact Or.inl hmem
    · exact Or.inr (hkeep b x b' y hx hy hQ hstep)

/-- (b) again, with that lemma. -/
theorem removeArtificialBasics_not_mem {avs : List Var} {avSet : TreeSet Var} {d d' : Dict}
    (hsub : ∀ a ∈ avs, a ∈ avSet)
    (h : avs.foldlM (runPhaseOne.removeArtificialBasics.removeBasic avSet) d = .ok d') :
    ∀ a ∈ avs, a ∉ d' :=
  foldlM_eq_ok_forall_mem (fun a m => a ∉ m) h
    (fun _ x _ hx hstep => (removeBasic_eq_ok (hsub x hx) hstep).1)
    (fun _ x _ y hx hy hQ hstep hmem =>
      ((removeBasic_eq_ok (hsub x hx) hstep).2 y hmem).elim hQ (fun h => h (hsub y hy)))

/-! ## 3. A fact about every `r ∈ result.objectiveResults` -/

theorem optimizeOne_eq_ok {fuel : Nat} {originalVars : TreeSet Var}
    {transforms : List VarTransform} {fs : FeasibleSystem}
    {pair : ObjectiveFunction × ObjectiveFunction} {r : ObjectiveResult}
    (h : optimizeAllObjectives.optimizeOne fuel originalVars transforms fs pair = .ok r) :
    ∃ outcome, optimizeFeasibleSystem fuel pair.2 fs = .ok outcome ∧
      r = { objectiveFunction := pair.1, outcome := postprocess originalVars transforms outcome } := by
  obtain ⟨origObj, transformedObj⟩ := pair
  unfold optimizeAllObjectives.optimizeOne at h
  obtain ⟨outcome, houtcome, h⟩ := bind_eq_ok.mp h
  exact ⟨outcome, houtcome, (pure_eq_ok.mp h).symm⟩

/-- From `solve`, through `twoPhaseSimplex` and the `mapM`, to the run of phase
two that produced a given result. -/
theorem solve_objectiveResult {fuel : Nat} {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {result : SimplexResult}
    (h : solve fuel dm objs cs = some result) :
    ∀ r ∈ result.objectiveResults, ∃ fs transformedObj outcome,
      result.feasibleSystem = some fs ∧
      optimizeFeasibleSystem fuel transformedObj fs = .ok outcome ∧
      r.objectiveFunction ∈ objs := by
  rw [solve_eq_some_iff] at h
  unfold twoPhaseSimplex at h
  dsimp only at h
  obtain ⟨mfs, -, h⟩ := bind_eq_ok.mp h
  split at h
  · obtain rfl := pure_eq_ok.mp h
    intro r hr
    cases hr
  next fs =>
    obtain ⟨rs, hrs, h⟩ := bind_eq_ok.mp h
    obtain rfl := pure_eq_ok.mp h
    intro r hr
    unfold optimizeAllObjectives at hrs
    obtain ⟨pair, hpair, hone⟩ := exists_of_mem_of_mapM_eq_ok hrs hr
    obtain ⟨outcome, houtcome, rfl⟩ := optimizeOne_eq_ok hone
    exact ⟨fs, pair.2, outcome, rfl, houtcome, (List.of_mem_zip hpair).1⟩

/-! ## 4. The `simp` set at the leaves -/

-- A leaf written the other way round is not decided by the four `simp` lemmas.
example (a b : Nat) (h : (.ok b : Except SolverError Nat) = pure a) : a = b := by
  fail_if_success simp at h
  exact (pure_eq_ok.mp h.symm)

example (b : Nat) (h : (throw (.impossible "x") : Except SolverError Nat) = .ok b) : False := by
  simp at h

example (e : SolverError) (h : (pure 1 : Except SolverError Nat) = .error e) : False := by
  simp at h

example (e : SolverError) (h : (throw .outOfFuel : Except SolverError Nat) = .error e) :
    e = .outOfFuel := by
  simp at h
  exact h.symm

end Linear.Simplex.ReviewFuel

open Linear.Simplex in
#print axioms solve_fuelMonotone
open Linear.Simplex in
#print axioms only_error_is_outOfFuel
open Linear.Simplex in
#print axioms twoPhaseSimplex_refines
open Linear.Simplex in
#print axioms simplexPivot_succ
open Linear.Simplex in
#print axioms bind_eq_error
open Linear.Simplex in
#print axioms exists_of_mapM_eq_error
open Linear.Simplex in
#print axioms foldlM_eq_ok_of_forall
open Linear.Simplex in
#print axioms mapAccumLM_eq_ok_of_forall
open Linear.Simplex in
#print axioms twoPhaseSimplex_ok_unique
#check @Linear.Simplex.only_error_is_outOfFuel
#check @Linear.Simplex.solve_fuelMonotone
#check @Linear.Simplex.solve_eq_some_iff
