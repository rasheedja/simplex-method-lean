import Linear

/-!
Review round 1: every lemma the review proposes to add, proved from the library, and the
check that each proposal removes the problem it is for.

    nix develop -c lake env lean docs/process/proof-linear-expr/review-scratch/Proposals.lean

Expected: no errors, no warnings.
-/

set_option autoImplicit false

namespace ReviewProposals

open Linear.Simplex Std

universe u v

/-! ## Finding 1: lookups, once `simp` can prove the key present

Fix A: the `m[k]` companions, as `Std` has for its own lookups. -/

section

variable {α : Type u} {β : Type v} {cmp : α → α → Ordering} [TransCmp cmp]

theorem getElem_insertWith_self (f : β → β → β) (k : α) (new : β) (m : TreeMap α β cmp)
    (h : k ∈ insertWith f k new m) : (insertWith f k new m)[k] = m[k]?.elim new (f new) := by
  apply Option.some.inj
  rw [← TreeMap.getElem?_eq_some_getElem h, getElem?_insertWith_self]

variable [LawfulEqCmp cmp]

theorem getElem_withoutKeys (m : TreeMap α β cmp) (ks : TreeSet α cmp) (k : α)
    (h : k ∈ withoutKeys m ks) :
    (withoutKeys m ks)[k] = m[k]'((mem_withoutKeys m ks k).mp h).1 := by
  apply Option.some.inj
  rw [← TreeMap.getElem?_eq_some_getElem h, getElem?_withoutKeys,
    ← TreeMap.getElem?_eq_some_getElem]
  simp only [((mem_withoutKeys m ks k).mp h).2, ↓reduceIte]

theorem getElem_restrictKeys (m : TreeMap α β cmp) (ks : TreeSet α cmp) (k : α)
    (h : k ∈ restrictKeys m ks) :
    (restrictKeys m ks)[k] = m[k]'((mem_restrictKeys m ks k).mp h).1 := by
  apply Option.some.inj
  rw [← TreeMap.getElem?_eq_some_getElem h, getElem?_restrictKeys,
    ← TreeMap.getElem?_eq_some_getElem]
  simp only [((mem_restrictKeys m ks k).mp h).2, ↓reduceIte]

end

section FixA
attribute [local simp] getElem_insertWith_self getElem_withoutKeys getElem_restrictKeys

example (f : SimplexNum → SimplexNum → SimplexNum) (k : Var) (c : SimplexNum) (m : VarLitMap) :
    (insertWith f k c m)[k]? = some (m[k]?.elim c (f c)) := by simp
example (d : Dict) (ks : TreeSet Var) (k : Var) (hd : k ∈ d) (hk : k ∉ ks) :
    (withoutKeys d ks)[k]? = d[k]? := by simp [hk, hd]
example (d : Dict) (ks : TreeSet Var) (k : Var) (hd : k ∈ d) (hk : k ∈ ks) :
    (restrictKeys d ks)[k]? = d[k]? := by simp [hk, hd]
end FixA

/-! Fix B: the existing lemmas at `simp high`, so they are tried before core's `getElem?_pos`. -/

section FixB
attribute [local simp high] getElem?_insertWith getElem?_insertWith_self getElem?_withoutKeys
  getElem?_restrictKeys

example (f : SimplexNum → SimplexNum → SimplexNum) (k : Var) (c : SimplexNum) (m : VarLitMap) :
    (insertWith f k c m)[k]? = some (m[k]?.elim c (f c)) := by simp
example (d : Dict) (ks : TreeSet Var) (k : Var) (hd : k ∈ d) (hk : k ∉ ks) :
    (withoutKeys d ks)[k]? = d[k]? := by simp [hk, hd]
example (d : Dict) (ks : TreeSet Var) (k : Var) (hd : k ∈ d) (hk : k ∈ ks) :
    (restrictKeys d ks)[k]? = d[k]? := by simp [hk, hd]
end FixB

/-! ## Finding 2: signs (the optimality condition of consumer (d)) -/

theorem sum_map_nonneg {α : Type u} (l : List α) (f : α → SimplexNum) (h : ∀ a ∈ l, 0 ≤ f a) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => exact Rat.le_refl
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, List.sum_cons]
    grind

/-- The value is non-negative when every term is. -/
theorem evalLinear_nonneg (expr : VarLitMapSum) (x : Assignment)
    (h : ∀ v, 0 ≤ coeff expr v * x v) : 0 ≤ evalLinear expr x := by
  rw [evalLinear_eq_sum_range expr x _ (Nat.le_refl _)]
  exact sum_map_nonneg _ _ (fun v _ => h v)

/-- The value is non-positive when every term is. -/
theorem evalLinear_nonpos (expr : VarLitMapSum) (x : Assignment)
    (h : ∀ v, coeff expr v * x v ≤ 0) : evalLinear expr x ≤ 0 := by
  have := evalLinear_nonneg (expr.map (fun _ c => -c)) x (fun v => by
    rw [coeff_map _ (fun c => -c) (by grind)]
    have := h v
    grind)
  rw [evalLinear_map_neg] at this
  grind

/-- A non-negative sum of non-negative terms is zero only if each term is: a zero phase-one
objective forces every artificial variable to zero. -/
theorem sum_map_eq_zero_iff_of_nonneg {α : Type u} (l : List α) (f : α → SimplexNum)
    (h : ∀ a ∈ l, 0 ≤ f a) : (l.map f).sum = 0 ↔ ∀ a ∈ l, f a = 0 := by
  constructor
  · induction l with
    | nil => intro _ a ha; cases ha
    | cons b l ih =>
      intro hs a ha
      have h1 := h b List.mem_cons_self
      have h2 := sum_map_nonneg l f (fun c hc => h c (List.mem_cons_of_mem _ hc))
      simp only [List.map_cons, List.sum_cons] at hs
      rcases List.mem_cons.mp ha with rfl | ha
      · grind
      · exact ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) (by grind) a ha
  · exact sum_map_eq_zero l f

/-! ## Finding 3: `minKey?` of a `filter`, in terms of `coeff` -/

/-- When the selection finds nothing, the test fails at every variable with a nonzero
coefficient: no case split on the lookup, and a variable that is not a key is covered. -/
theorem coeff_eq_zero_of_minKey?_filter_eq_none (expr : VarLitMapSum)
    (p : Var → SimplexNum → Bool) (h : (expr.filter p).minKey? = none) (v : Var)
    (hp : p v (coeff expr v) = true) : coeff expr v = 0 := by
  cases hc : expr[v]? with
  | none => exact coeff_of_getElem?_eq_none hc
  | some c =>
    rw [coeff_of_getElem?_eq_some hc] at hp
    rw [minKey?_filter_eq_none expr p h v c hc] at hp
    cases hp

/-- A selected variable passes the test, in terms of `coeff`. -/
theorem minKey?_filter_eq_some_coeff (expr : VarLitMapSum) (p : Var → SimplexNum → Bool) (k : Var)
    (h : (expr.filter p).minKey? = some k) : k ∈ expr ∧ p k (coeff expr k) = true := by
  obtain ⟨c, hc, hp⟩ := minKey?_filter_eq_some expr p k h
  refine ⟨TreeMap.mem_iff_isSome_getElem?.mpr (by rw [hc]; rfl), ?_⟩
  rw [coeff_of_getElem?_eq_some hc]
  exact hp

-- The consumers of (d), with the two lemmas above.
example (expr : VarLitMapSum) (h : (expr.filter (fun _ coeff => coeff > 0)).minKey? = none)
    (v : Var) : coeff expr v ≤ 0 := by
  have := coeff_eq_zero_of_minKey?_filter_eq_none expr _ h v
  grind

example (expr : VarLitMapSum) (k : Var)
    (h : (expr.filter (fun _ coeff => coeff > 0)).minKey? = some k) : 0 < coeff expr k := by
  simpa using (minKey?_filter_eq_some_coeff expr _ k h).2

example (row : VarLitMapSum) (S : TreeSet Var) (v : Var)
    (h : ((withoutKeys row S).filter (fun _ coeff => coeff != 0)).minKey? = none) (hv : v ∉ S) :
    coeff row v = 0 := by
  have := coeff_eq_zero_of_minKey?_filter_eq_none _ _ h v
  simp only [coeff_withoutKeys, hv, ↓reduceIte] at this
  grind

-- Optimality, end to end.
example (expr : VarLitMapSum) (y : Assignment)
    (h : (expr.filter (fun _ coeff => coeff > 0)).minKey? = none) (hy : ∀ v, 0 ≤ y v) :
    evalLinear expr y ≤ 0 := by
  apply evalLinear_nonpos
  intro v
  have h1 := coeff_eq_zero_of_minKey?_filter_eq_none expr _ h v
  have h2 := Rat.mul_nonneg (a := -coeff expr v) (b := y v) (by grind) (hy v)
  grind

/-! ## Finding 4: lambdas that `simp` rewrites before the `map` lemmas see them -/

theorem evalLinear_map_id (expr : VarLitMapSum) (x : Assignment) :
    evalLinear (expr.map (fun _ c => c)) x = evalLinear expr x := by
  rw [evalLinear_map_of_linear expr (fun c => c) 1 (fun c => (Rat.one_mul c).symm) x, Rat.one_mul]

theorem evalLinear_map_zero (expr : VarLitMapSum) (x : Assignment) :
    evalLinear (expr.map (fun _ _ => 0)) x = 0 := by
  rw [evalLinear_map_of_linear expr (fun _ => 0) 0 (fun c => (Rat.zero_mul c).symm) x,
    Rat.zero_mul]

section
attribute [local simp] evalLinear_map_id evalLinear_map_zero
example (expr : VarLitMapSum) (k : SimplexNum) (hk : k = 1) (x : Assignment) :
    evalLinear (expr.map (fun _ c => k * c)) x = evalLinear expr x := by simp [hk]
example (expr : VarLitMapSum) (k : SimplexNum) (hk : k = 0) (x : Assignment) :
    evalLinear (expr.map (fun _ c => k * c)) x = 0 := by simp [hk]
example (expr : VarLitMapSum) (x : Assignment) :
    evalLinear (expr.map (fun _ c => c * 1)) x = evalLinear expr x := by simp
end

/-! ## Finding 5: the solver's `getD _ 0` and `assignmentOf` -/

theorem getD_zero_eq_assignmentOf (m : VarLitMap) (v : Var) : m.getD v 0 = assignmentOf m v := rfl

example (valMap : VarLitMap) (orig pos neg v : Var) :
    assignmentOf (unapplyTransformToVarMap (.split orig pos neg) valMap) v
      = if orig = v then assignmentOf valMap pos - assignmentOf valMap neg
        else if pos = v then 0 else if neg = v then 0 else assignmentOf valMap v := by
  simp [unapplyTransformToVarMap, getD_zero_eq_assignmentOf]

/-! ## A phase-one consumer of the list-sum lemmas: `createArtificialObjectiveRow` -/

theorem sum_map_neg {α : Type u} (l : List α) (f : α → SimplexNum) :
    (l.map (fun a => -f a)).sum = -(l.map f).sum := by
  have := sum_map_mul_left l (-1) f
  have e : (fun a => -f a) = (fun a => -1 * f a) := by funext a; grind
  rw [e, this]; grind

theorem value_createArtificialObjectiveRow (rows : Dict) (arts : List Var) (x : Assignment)
    (hx : ∀ v ∈ arts, x v = 0) :
    (runPhaseOne.createArtificialObjectiveRow rows arts).constant
        + evalLinear (runPhaseOne.createArtificialObjectiveRow rows arts).varMapSum x
      = -(((restrictKeys rows (TreeSet.ofList arts)).toList.map
            (fun p => p.2.constant + evalLinear p.2.varMapSum x)).sum) := by
  have hx' : ∀ v ∈ (TreeSet.ofList arts : TreeSet Var), x v = 0 := fun v hv =>
    hx v (by simpa using hv)
  simp only [runPhaseOne.createArtificialObjectiveRow, evalLinear_foldVarLitMap, List.map_map]
  rw [← sum_map_add, ← sum_map_neg]
  congr 1
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply, evalLinear_map_neg,
    evalLinear_withoutKeys_of_assignment_eq_zero _ _ x hx']
  grind

end ReviewProposals
