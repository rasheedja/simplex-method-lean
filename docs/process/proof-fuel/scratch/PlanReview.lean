import Linear.Simplex.SpecTermination
import Linear.Simplex.Solver.TwoPhase
import Linear.Simplex.Proofs.MapLemmas

/-!
Plan review, round 1 (`proof/fuel`): every statement the review proposes, proved.

    nix develop -c lake env lean docs/process/proof-fuel/scratch/PlanReview.lean

Written inside `namespace Linear.Simplex` with `open Std`, as the two new
modules will be, and against the real `FuelMonotone`/`Terminates` of
`SpecTermination.lean` (the scratch `Port.lean` used copies).
-/

set_option autoImplicit false

namespace Linear.Simplex

open Std

universe u v

/-! ## `ExceptLemmas`: the plan's list -/

section ExceptLemmas

variable {ε : Type u} {α β γ : Type v}

theorem pure_eq (a : α) : (pure a : Except ε α) = .ok a := rfl

theorem throw_eq (e : ε) : (throw e : Except ε α) = .error e := rfl

theorem ok_bind (a : α) (f : α → Except ε β) : ((.ok a : Except ε α) >>= f) = f a := rfl

theorem error_bind (e : ε) (f : α → Except ε β) :
    ((.error e : Except ε α) >>= f) = .error e := rfl

theorem bind_eq_ok {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem bind_eq_error {x : Except ε α} {f : α → Except ε β} {e : ε} :
    (x >>= f) = .error e ↔ x = .error e ∨ ∃ a, x = .ok a ∧ f a = .error e := by
  cases x <;> simp [bind, Except.bind]

@[simp] theorem pure_eq_ok {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

@[simp] theorem throw_ne_ok {e : ε} {b : α} : (throw e : Except ε α) ≠ .ok b := by
  simp [throw, throwThe, MonadExceptOf.throw]

@[simp] theorem pure_ne_error {a : α} {e : ε} : (pure a : Except ε α) ≠ .error e := by
  simp [pure, Except.pure]

@[simp] theorem throw_eq_error {e e' : ε} : (throw e : Except ε α) = .error e' ↔ e = e' := by
  simp [throw, throwThe, MonadExceptOf.throw]

theorem toOption_eq_some {x : Except ε α} {b : α} : x.toOption = some b ↔ x = .ok b := by
  cases x <;> simp [Except.toOption]

/-! ### Missing from the plan's list (point 6) -/

theorem toOption_eq_none {x : Except ε α} : x.toOption = none ↔ ∃ e, x = .error e := by
  cases x <;> simp [Except.toOption]

/-- Every outcome is an answer or an error; the form a termination proof ends on. -/
theorem eq_ok_or_eq_error (x : Except ε α) : (∃ a, x = .ok a) ∨ ∃ e, x = .error e := by
  cases x with
  | error e => exact Or.inr ⟨e, rfl⟩
  | ok a => exact Or.inl ⟨a, rfl⟩

/-! #### `List.mapM` -/

theorem mapM_nil_eq_ok {f : α → Except ε β} {ys : List β} :
    ([] : List α).mapM f = .ok ys ↔ ys = [] := by
  rw [List.mapM_nil]
  exact ⟨fun h => by cases h; rfl, fun h => by subst h; rfl⟩

theorem mapM_cons_eq_ok {f : α → Except ε β} {x : α} {xs : List α} {ys : List β} :
    (x :: xs).mapM f = .ok ys ↔
      ∃ y ys', f x = .ok y ∧ xs.mapM f = .ok ys' ∧ ys = y :: ys' := by
  rw [List.mapM_cons]
  constructor
  · intro h
    obtain ⟨y, hy, h⟩ := bind_eq_ok.1 h
    obtain ⟨ys', hys, h⟩ := bind_eq_ok.1 h
    exact ⟨y, ys', hy, hys, (pure_eq_ok.1 h).symm⟩
  · rintro ⟨y, ys', hy, hys, rfl⟩
    rw [hy, ok_bind, hys, ok_bind]
    rfl

theorem length_of_mapM_eq_ok {f : α → Except ε β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => obtain rfl := mapM_nil_eq_ok.1 h; rfl
  | cons x xs ih =>
    obtain ⟨y, ys', -, hys, rfl⟩ := mapM_cons_eq_ok.1 h
    rw [List.length_cons, List.length_cons, ih hys]

/-- Pointwise, by position. With `length_of_mapM_eq_ok` this is all of it. -/
theorem getElem_of_mapM_eq_ok {f : α → Except ε β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) (i : Nat) (hx : i < xs.length) (hy : i < ys.length) :
    f xs[i] = .ok ys[i] := by
  induction xs generalizing ys i with
  | nil => cases hx
  | cons x xs ih =>
    obtain ⟨y, ys', hy', hys, rfl⟩ := mapM_cons_eq_ok.1 h
    cases i with
    | zero => exact hy'
    | succ i => exact ih hys i (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

/-- Every output came from some input: the form `Sound.optimal`, `keys` and
`unbounded` need (`∀ r ∈ result.objectiveResults, ...`). -/
theorem exists_of_mem_of_mapM_eq_ok {f : α → Except ε β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) {y : β} (hy : y ∈ ys) : ∃ x ∈ xs, f x = .ok y := by
  induction xs generalizing ys with
  | nil => rw [mapM_nil_eq_ok.1 h] at hy; cases hy
  | cons x xs ih =>
    obtain ⟨y', ys', hy', hys, rfl⟩ := mapM_cons_eq_ok.1 h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨x, List.mem_cons_self .., hy'⟩
    · obtain ⟨x', hx', hfx'⟩ := ih hys hy
      exact ⟨x', List.mem_cons_of_mem _ hx', hfx'⟩

/-- The form `Sound.objectives` needs (lifted from `Prove.lean`). -/
theorem map_of_mapM_eq_ok {δ : Type v} {f : α → Except ε β} {g : β → δ} {g' : α → δ}
    (hfg : ∀ x y, f x = .ok y → g y = g' x) {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) : ys.map g = xs.map g' := by
  induction xs generalizing ys with
  | nil => rw [mapM_nil_eq_ok.1 h]; rfl
  | cons x xs ih =>
    obtain ⟨y, ys', hy, hys, rfl⟩ := mapM_cons_eq_ok.1 h
    rw [List.map_cons, List.map_cons, hfg x y hy, ih hys]

/-- Introduction: if every step answers, so does the whole. Termination of
`optimizeAllObjectives` is this, after each objective's fuel is raised to a
common amount. -/
theorem mapM_eq_ok_of_forall {f : α → Except ε β} {xs : List α}
    (h : ∀ x ∈ xs, ∃ y, f x = .ok y) : ∃ ys, xs.mapM f = .ok ys := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨y, hy⟩ := h x (List.mem_cons_self ..)
    obtain ⟨ys, hys⟩ := ih (fun x' hx' => h x' (List.mem_cons_of_mem _ hx'))
    exact ⟨y :: ys, mapM_cons_eq_ok.2 ⟨y, ys, hy, hys, rfl⟩⟩

/-- An error of the whole is the error of some step. -/
theorem exists_of_mapM_eq_error {f : α → Except ε β} {xs : List α} {e : ε}
    (h : xs.mapM f = .error e) : ∃ x ∈ xs, f x = .error e := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    rcases bind_eq_error.1 h with hx | ⟨y, -, h⟩
    · exact ⟨x, List.mem_cons_self .., hx⟩
    · rcases bind_eq_error.1 h with hxs | ⟨ys, -, h⟩
      · obtain ⟨x', hx', hfx'⟩ := ih hxs
        exact ⟨x', List.mem_cons_of_mem _ hx', hfx'⟩
      · exact absurd h pure_ne_error

/-! #### `List.foldlM` -/

theorem foldlM_nil_eq_ok {f : β → α → Except ε β} {b r : β} :
    ([] : List α).foldlM f b = .ok r ↔ b = r := by
  rw [List.foldlM_nil]; exact pure_eq_ok

theorem foldlM_cons_eq_ok {f : β → α → Except ε β} {b r : β} {x : α} {xs : List α} :
    (x :: xs).foldlM f b = .ok r ↔ ∃ b', f b x = .ok b' ∧ xs.foldlM f b' = .ok r := by
  rw [List.foldlM_cons]; exact bind_eq_ok

/-- Invariant, elimination: what held at the start and is kept by every
successful step holds of the result (`removeArtificialBasics`: feasibility,
the solution set). -/
theorem foldlM_eq_ok_induction {f : β → α → Except ε β} (P : β → Prop) {xs : List α} {b r : β}
    (h : xs.foldlM f b = .ok r) (h0 : P b)
    (hstep : ∀ b x b', x ∈ xs → P b → f b x = .ok b' → P b') : P r := by
  induction xs generalizing b with
  | nil => rw [← foldlM_nil_eq_ok.1 h]; exact h0
  | cons x xs ih =>
    obtain ⟨b', hb', h⟩ := foldlM_cons_eq_ok.1 h
    exact ih h (hstep b x b' (List.mem_cons_self ..) h0 hb')
      (fun b x' b'' hx' => hstep b x' b'' (List.mem_cons_of_mem _ hx'))

/-- Invariant, introduction: if every step from a state satisfying `P` answers
and keeps `P`, the fold answers (`removeArtificialBasics` does not throw). -/
theorem foldlM_eq_ok_of_forall {f : β → α → Except ε β} (P : β → Prop) {xs : List α} {b : β}
    (h0 : P b) (hstep : ∀ b x, x ∈ xs → P b → ∃ b', f b x = .ok b' ∧ P b') :
    ∃ r, xs.foldlM f b = .ok r ∧ P r := by
  induction xs generalizing b with
  | nil => exact ⟨b, rfl, h0⟩
  | cons x xs ih =>
    obtain ⟨b', hb', hP⟩ := hstep b x (List.mem_cons_self ..) h0
    obtain ⟨r, hr, hPr⟩ := ih hP (fun b x' hx' => hstep b x' (List.mem_cons_of_mem _ hx'))
    exact ⟨r, foldlM_cons_eq_ok.2 ⟨b', hb', hr⟩, hPr⟩

/-! #### `mapAccumLM`: the introduction form `MapLemmas` lacks -/

theorem mapAccumLM_eq_ok_of_forall {σ : Type v} {f : σ → α → Except ε (σ × β)} (P : σ → Prop)
    {xs : List α} {s : σ} (h0 : P s)
    (hstep : ∀ s x, x ∈ xs → P s → ∃ s' y, f s x = .ok (s', y) ∧ P s') :
    ∃ s' ys, mapAccumLM f s xs = .ok (s', ys) ∧ P s' := by
  induction xs generalizing s with
  | nil => exact ⟨s, [], rfl, h0⟩
  | cons x xs ih =>
    obtain ⟨s', y, hy, hP⟩ := hstep s x (List.mem_cons_self ..) h0
    obtain ⟨s'', ys, hys, hP'⟩ := ih hP (fun s x' hx' => hstep s x' (List.mem_cons_of_mem _ hx'))
    exact ⟨s'', y :: ys, (mapAccumLM_cons_eq_ok f s s'' x xs (y :: ys)).2 ⟨s', y, ys, hy, hys, rfl⟩,
      hP'⟩

end ExceptLemmas

/-! ## `Fuel`: `Refines` and its generic consequences (points 3 and 4) -/

def Refines {α : Type} (a b : Except SolverError α) : Prop := a = b ∨ a = .error .outOfFuel

theorem Refines.refl {α : Type} (a : Except SolverError α) : Refines a a := Or.inl rfl

theorem Refines.eq_ok {α : Type} {a b : Except SolverError α} (h : Refines a b) {r : α}
    (ha : a = .ok r) : b = .ok r := by
  rcases h with rfl | h
  · exact ha
  · rw [ha] at h; cases h

theorem Refines.eq_impossible {α : Type} {a b : Except SolverError α} (h : Refines a b)
    {m : String} (ha : a = .error (.impossible m)) : b = .error (.impossible m) := by
  rcases h with rfl | h
  · exact ha
  · rw [ha] at h; cases h

/-- The other direction: running out of fuel with more fuel means running out with less. -/
theorem Refines.eq_outOfFuel {α : Type} {a b : Except SolverError α} (h : Refines a b)
    (hb : b = .error .outOfFuel) : a = .error .outOfFuel := by
  rcases h with rfl | h
  · exact hb
  · exact h

theorem Refines.trans {α : Type} {a b c : Except SolverError α} (hab : Refines a b)
    (hbc : Refines b c) : Refines a c := by
  rcases hab with rfl | h
  · exact hbc
  · exact Or.inr h

/-- `Refines` is not symmetric and says nothing of `b` when `a` ran out. -/
example : Refines (.error .outOfFuel : Except SolverError Nat) (.ok 0) := Or.inr rfl

/-! ## The plan's statements against the real spec definitions -/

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

/-- Not in either scratch file; the plan lists it. -/
theorem findFeasibleSolution_refines (fuel fuel' : Nat) (hle : fuel ≤ fuel')
    (system : List PolyConstraint) :
    Refines (findFeasibleSolution fuel system) (findFeasibleSolution fuel' system) :=
  findFeasibleSolutionReserving_refines fuel fuel' hle ∅ system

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

/-- Not a separate theorem in either scratch file; the plan lists it. -/
theorem optimizeAllObjectives_refines (fuel fuel' : Nat) (hle : fuel ≤ fuel')
    (originalVars : Std.TreeSet Var) (transforms : List VarTransform)
    (feasibleSystem : FeasibleSystem) (objPairs : List (ObjectiveFunction × ObjectiveFunction)) :
    Refines (optimizeAllObjectives fuel originalVars transforms feasibleSystem objPairs)
      (optimizeAllObjectives fuel' originalVars transforms feasibleSystem objPairs) := by
  unfold optimizeAllObjectives
  exact mapM_refines (fun pair => optimizeOne_refines fuel fuel' hle _ _ _ pair) _

theorem twoPhaseSimplex_refines (fuel fuel' : Nat) (hle : fuel ≤ fuel') (domainMap : VarDomainMap)
    (objs : List ObjectiveFunction) (constraints : List PolyConstraint) :
    Refines (twoPhaseSimplex fuel domainMap objs constraints)
      (twoPhaseSimplex fuel' domainMap objs constraints) := by
  unfold twoPhaseSimplex
  dsimp only
  refine Refines.bind (findFeasibleSolutionReserving_refines fuel fuel' hle _ _) (fun _ => ?_)
  split
  · exact Refines.refl _
  · exact Refines.bind (optimizeAllObjectives_refines fuel fuel' hle _ _ _ _)
      (fun _ => Refines.refl _)

theorem solve_eq_some_iff (fuel : Nat) (domainMap : VarDomainMap) (objs : List ObjectiveFunction)
    (constraints : List PolyConstraint) (result : SimplexResult) :
    solve fuel domainMap objs constraints = some result ↔
      twoPhaseSimplex fuel domainMap objs constraints = .ok result :=
  toOption_eq_some

/-- Against the real `FuelMonotone`. -/
theorem solve_fuelMonotone : FuelMonotone solve := by
  intro domainMap objs constraints fuel fuel' result hr hle
  rw [solve_eq_some_iff] at hr ⊢
  exact (twoPhaseSimplex_refines fuel fuel' hle domainMap objs constraints).eq_ok hr

/-- Against the real `Terminates`. -/
theorem only_error_is_outOfFuel (h : Terminates solve) (fuel : Nat) (domainMap : VarDomainMap)
    (objs : List ObjectiveFunction) (constraints : List PolyConstraint) (e : SolverError)
    (he : twoPhaseSimplex fuel domainMap objs constraints = .error e) : e = .outOfFuel := by
  obtain ⟨enough, result, hr⟩ := h domainMap objs constraints
  rw [solve_eq_some_iff] at hr
  rcases Nat.le_total fuel enough with hle | hle
  · rcases twoPhaseSimplex_refines fuel enough hle domainMap objs constraints with heq | hout
    · rw [he, hr] at heq; cases heq
    · rw [he] at hout; injection hout
  · have := (twoPhaseSimplex_refines enough fuel hle domainMap objs constraints).eq_ok hr
    rw [he] at this; cases this

/-! ### Two forms a termination proof wants that the plan does not list (point 5) -/

/-- The answer does not depend on the fuel: no `fuel ≤ fuel'` hypothesis. -/
theorem twoPhaseSimplex_ok_unique {fuel fuel' : Nat} {domainMap : VarDomainMap}
    {objs : List ObjectiveFunction} {constraints : List PolyConstraint} {r r' : SimplexResult}
    (h : twoPhaseSimplex fuel domainMap objs constraints = .ok r)
    (h' : twoPhaseSimplex fuel' domainMap objs constraints = .ok r') : r = r' := by
  rcases Nat.le_total fuel fuel' with hle | hle
  · have := (twoPhaseSimplex_refines fuel fuel' hle domainMap objs constraints).eq_ok h
    rw [h'] at this; cases this; rfl
  · have := (twoPhaseSimplex_refines fuel' fuel hle domainMap objs constraints).eq_ok h'
    rw [h] at this; cases this; rfl

/-- Termination of `optimizeAllObjectives` from termination of each objective,
each with its own fuel: the `ok` form at `fuel ≤ fuel'` plus
`mapM_eq_ok_of_forall`. This is the use that fixes the shape of both. -/
theorem optimizeAllObjectives_terminates (originalVars : Std.TreeSet Var)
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
    | nil => exact ⟨0, fun _ hp => by cases hp⟩
    | cons p ps ih =>
      obtain ⟨n, r, hr⟩ := h p (List.mem_cons_self ..)
      obtain ⟨m, hm⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      refine ⟨max n m, fun q hq => ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨r, (optimizeOne_refines n (max n m) (Nat.le_max_left ..) _ _ _ _).eq_ok hr⟩
      · obtain ⟨r', hr'⟩ := hm q hq
        exact ⟨r', (optimizeOne_refines m (max n m) (Nat.le_max_right ..) _ _ _ _).eq_ok hr'⟩
  obtain ⟨fuel, hfuel⟩ := key
  exact ⟨fuel, mapM_eq_ok_of_forall hfuel⟩

/-! ## Item 6: the unfolding of `simplexPivot (fuel + 1)` (point 7) -/

theorem simplexPivot_zero (v : Var) (d : Dict) : simplexPivot 0 v d = .error .outOfFuel := rfl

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

/-- The four cases as conditional equations, for rewriting forwards. -/
theorem simplexPivot_succ_of_missing {fuel : Nat} {v : Var} {d : Dict} (h : d[v]? = none) :
    simplexPivot (fuel + 1) v d
      = .error (.impossible "simplexPivot: objective row missing from the dictionary") := by
  rw [simplexPivot_succ, h]

theorem simplexPivot_succ_of_optimal {fuel : Nat} {v : Var} {d : Dict} {row : DictValue}
    (h : d[v]? = some row)
    (hopt : (row.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? = none) :
    simplexPivot (fuel + 1) v d = .ok (some d) := by
  rw [simplexPivot_succ, h]; dsimp only; rw [hopt]

theorem simplexPivot_succ_of_unbounded {fuel : Nat} {v : Var} {d : Dict} {row : DictValue}
    {e : Var} (h : d[v]? = some row)
    (he : (row.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? = some e)
    (hr : simplexPivot.ratioTest v d e = none) :
    simplexPivot (fuel + 1) v d = .ok none := by
  rw [simplexPivot_succ, h]; dsimp only; rw [he]; dsimp only; rw [hr]

theorem simplexPivot_succ_of_pivot {fuel : Nat} {v : Var} {d : Dict} {row : DictValue}
    {e l : Var} (h : d[v]? = some row)
    (he : (row.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? = some e)
    (hr : simplexPivot.ratioTest v d e = some l) :
    simplexPivot (fuel + 1) v d = pivot l e d >>= simplexPivot fuel v := by
  rw [simplexPivot_succ, h]; dsimp only; rw [he]; dsimp only; rw [hr]

end Linear.Simplex

open Linear.Simplex in
#print axioms solve_fuelMonotone
open Linear.Simplex in
#print axioms only_error_is_outOfFuel
open Linear.Simplex in
#print axioms optimizeAllObjectives_terminates
open Linear.Simplex in
#print axioms simplexPivot_succ_of_pivot
open Linear.Simplex in
#print axioms mapAccumLM_eq_ok_of_forall
open Linear.Simplex in
#print axioms foldlM_eq_ok_of_forall
