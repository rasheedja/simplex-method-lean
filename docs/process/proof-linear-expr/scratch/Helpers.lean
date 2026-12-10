import Linear.Simplex.SpecSanity
import Linear.Simplex.Util
import Linear.Simplex.Solver.TwoPhase

/-!
Plan reviewer scratch (round 1): the `MapLemmas` statements the plan leaves
open (`minimumBy`, `signum`, `mapAccumLM`), and one naming probe.

    nix develop -c lake env lean docs/process/proof-linear-expr/scratch/Helpers.lean
-/

open Linear.Simplex Std

namespace Scratch

/-! ## `minimumBy` -/

theorem minimumBy_eq_none_iff {α} (lt : α → α → Bool) (xs : List α) :
    minimumBy lt xs = none ↔ xs = [] := by
  cases xs <;> simp [minimumBy]

theorem foldl_min_mem {α} (lt : α → α → Bool) (ys : List α) (b : α) :
    ys.foldl (fun best y => if lt y best then y else best) b ∈ b :: ys := by
  induction ys generalizing b with
  | nil => simp
  | cons z zs ih =>
    rw [List.foldl_cons]
    have := ih (if lt z b then z else b)
    split at this <;> simp_all <;> grind

theorem minimumBy_mem {α} (lt : α → α → Bool) (xs : List α) (m : α)
    (h : minimumBy lt xs = some m) : m ∈ xs := by
  cases xs with
  | nil => simp [minimumBy] at h
  | cons y ys =>
    simp only [minimumBy, Option.some.injEq] at h
    subst h
    exact foldl_min_mem lt ys y

/-- The fold keeps "nothing seen so far is below `best`". Needs `lt` irreflexive
and transitive; **not** total. -/
theorem foldl_min_not_lt {α} (lt : α → α → Bool) (hirr : ∀ a, lt a a = false)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (ys seen : List α) (b : α) (hb : ∀ z ∈ seen, lt z b = false) (hbs : b ∈ seen) :
    ∀ z ∈ seen ++ ys, lt z (ys.foldl (fun best y => if lt y best then y else best) b) = false := by
  induction ys generalizing b seen with
  | nil => simpa using hb
  | cons y ys ih =>
    rw [List.foldl_cons]
    have step : ∀ z ∈ seen ++ [y], lt z (if lt y b = true then y else b) = false := by
      intro z hz
      rw [List.mem_append, List.mem_singleton] at hz
      by_cases hyb : lt y b = true
      · simp only [hyb, ↓reduceIte]
        rcases hz with hz | rfl
        · cases hzy : lt z y with
          | false => rfl
          | true => have := htrans z y b hzy hyb; rw [hb z hz] at this; cases this
        · exact hirr _
      · simp only [hyb]
        rcases hz with hz | rfl
        · exact hb z hz
        · simpa using hyb
    have hmem : (if lt y b = true then y else b) ∈ seen ++ [y] := by
      split <;> simp [hbs]
    have := ih (seen ++ [y]) _ step hmem
    simpa using this

/-- The plan's minimality statement with the hypotheses it needs. -/
theorem minimumBy_not_lt {α} (lt : α → α → Bool) (hirr : ∀ a, lt a a = false)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (xs : List α) (m : α) (h : minimumBy lt xs = some m) : ∀ y ∈ xs, lt y m = false := by
  cases xs with
  | nil => simp [minimumBy] at h
  | cons x xs =>
    simp only [minimumBy, Option.some.injEq] at h
    subst h
    have := foldl_min_not_lt lt hirr htrans xs [x] x (by simpa using hirr x) (by simp)
    simpa using this

/-- Without transitivity the statement is false: a three-cycle. -/
def cyc : Fin 3 → Fin 3 → Bool := fun a b => (a, b) ∈ [((1 : Fin 3), (0 : Fin 3)), (2, 1), (0, 2)]

example : (∀ a, cyc a a = false) ∧ minimumBy cyc [0, 1, 2] = some 2 ∧ cyc 0 2 = true := by decide

/-- Without irreflexivity it is false too. -/
example : minimumBy (fun (_ _ : Nat) => true) [0, 1] = some 1
    ∧ (fun (_ _ : Nat) => true) 1 1 = true := by decide

/-- The order `simplexPivot.ratioTest` passes (`TwoPhase.lean:118`), and what
the pivot proof needs from it: the chosen step is the smallest. -/
def ratioLt (a b : SimplexNum × Var) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

theorem ratioLt_irrefl (a : SimplexNum × Var) : ratioLt a a = false := by
  simp [ratioLt, Rat.lt_irrefl]

theorem ratioLt_trans (a b c : SimplexNum × Var) (h1 : ratioLt a b = true)
    (h2 : ratioLt b c = true) : ratioLt a c = true := by
  simp only [ratioLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
  grind

theorem ratioTest_minimal (l : List (SimplexNum × Var)) (m : SimplexNum × Var)
    (h : minimumBy (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)) l = some m) :
    ∀ y ∈ l, m.1 ≤ y.1 := by
  intro y hy
  have := minimumBy_not_lt ratioLt ratioLt_irrefl ratioLt_trans l m h y hy
  simp only [ratioLt, Bool.or_eq_false_iff, decide_eq_false_iff_not] at this
  exact Rat.not_lt.mp this.1

/-! ## `signum` -/

theorem signum_eq_zero_iff (q : SimplexNum) : signum q = 0 ↔ q = 0 := by
  unfold signum; grind

theorem signum_eq_one_iff (q : SimplexNum) : signum q = 1 ↔ 0 < q := by
  unfold signum; grind

theorem signum_eq_neg_one_iff (q : SimplexNum) : signum q = -1 ↔ q < 0 := by
  unfold signum; grind

theorem signum_eq_signum_iff (a b : SimplexNum) :
    signum a = signum b ↔ (a < 0 ∧ b < 0) ∨ (a = 0 ∧ b = 0) ∨ (0 < a ∧ 0 < b) := by
  unfold signum; grind

/-- What `toTableauRow` (`TwoPhase.lean:262`) keeps a basic variable for: the
dictionary constant `r / c` is non-negative. No `c = 1 ∨ c = -1` is needed. -/
theorem div_nonneg_of_signum_eq (c r : SimplexNum) (h : ¬(r ≠ 0 ∧ signum c ≠ signum r)) :
    0 ≤ r / c := by
  have h' : r = 0 ∨ signum c = signum r := by
    by_cases hr : r = 0
    · exact Or.inl hr
    · exact Or.inr (Classical.byContradiction fun hs => h ⟨hr, hs⟩)
  rcases h' with rfl | hs
  · rw [Rat.div_def, Rat.zero_mul]; exact Rat.le_refl
  · rw [signum_eq_signum_iff] at hs
    rw [Rat.div_def]
    rcases hs with ⟨hc, hr⟩ | ⟨rfl, rfl⟩ | ⟨hc, hr⟩
    · have hc' : 0 < (-c)⁻¹ := Rat.inv_pos.mpr (by grind)
      have hr' : 0 < -r := by grind
      have := Rat.mul_pos hr' hc'
      have e : -r * (-c)⁻¹ = r * c⁻¹ := by grind
      rw [e] at this
      exact Rat.le_of_lt this
    · rw [Rat.zero_mul]; exact Rat.le_refl
    · exact Rat.le_of_lt (Rat.mul_pos hr (Rat.inv_pos.mpr hc))

/-! ## Arithmetic on `Rat` in core: what closes what -/

-- `simp` has no `Rat` ring lemmas, not even `x + 0 = x`; `grind` has.
example (c : SimplexNum) : c + 0 = c := by
  fail_if_success simp
  grind

-- `decide` cannot evaluate closed `Rat` arithmetic; `grind` can.
example : (0 : SimplexNum) ≠ 0 + 1 := by
  fail_if_success decide
  grind

-- `grind` does field identities with inverses, and linear order.
example (r c : SimplexNum) : -r * (-c)⁻¹ = r * c⁻¹ := by grind
example (a b c : SimplexNum) (h1 : a < b) (h2 : b ≤ c) : a < c := by grind

/-! ## `mapAccumLM` in `Except` -/

theorem mapAccumLM_nil {ε σ α β} (f : σ → α → Except ε (σ × β)) (s : σ) :
    mapAccumLM f s [] = .ok (s, []) := rfl

/-- The inversion form of the `cons` equation: the one a proof by induction uses. -/
theorem mapAccumLM_cons_eq_ok {ε σ α β} (f : σ → α → Except ε (σ × β)) (s s'' : σ) (x : α)
    (xs : List α) (ys : List β) :
    mapAccumLM f s (x :: xs) = .ok (s'', ys) ↔
      ∃ s' y ys', f s x = .ok (s', y) ∧ mapAccumLM f s' xs = .ok (s'', ys') ∧ ys = y :: ys' := by
  simp only [mapAccumLM, bind, Except.bind, pure, Except.pure]
  cases hf : f s x with
  | error e => simp
  | ok p =>
    obtain ⟨s', y⟩ := p
    cases hr : mapAccumLM f s' xs with
    | error e =>
      simp only [hr]
      constructor
      · intro h; cases h
      · rintro ⟨a, b, c, hab, hrest, -⟩
        cases hab
        rw [hr] at hrest
        cases hrest
    | ok q =>
      obtain ⟨t, ys'⟩ := q
      simp only [hr]
      constructor
      · intro h
        cases h
        exact ⟨s', y, ys', rfl, hr, rfl⟩
      · rintro ⟨a, b, c, hab, hrest, rfl⟩
        cases hab
        rw [hr] at hrest
        cases hrest
        rfl

theorem length_of_mapAccumLM_eq_ok {ε σ α β} (f : σ → α → Except ε (σ × β)) (s s' : σ)
    (xs : List α) (ys : List β) (h : mapAccumLM f s xs = .ok (s', ys)) : ys.length = xs.length := by
  induction xs generalizing s ys with
  | nil => rw [mapAccumLM_nil] at h; cases h; rfl
  | cons x xs ih =>
    obtain ⟨t, y, ys', _, hrest, rfl⟩ := (mapAccumLM_cons_eq_ok ..).mp h
    simp [ih _ _ hrest]

#print axioms minimumBy_not_lt
#print axioms ratioTest_minimal
#print axioms div_nonneg_of_signum_eq
#print axioms mapAccumLM_cons_eq_ok

end Scratch

/-! ## Naming probe: `SpecSanity` already owns three of the planned names

The plan asks for `Std`-style names (`evalLinear_insert`, ...) and for
`import SpecSanity`, reusing its lemmas. `SpecSanity.evalLinear_insert`,
`SpecSanity.evalLinear_empty` and `SpecSanity.evalLinear_congr` exist with
different statements. Declaring the new ones in `Linear.Simplex` is legal, but a
file that also opens `SpecSanity` then sees both. -/

namespace Linear.Simplex

/-- Stand-in for the planned general lemma (statement only matters here). -/
theorem evalLinear_empty (x : Assignment) : evalLinear ∅ x = 0 :=
  SpecSanity.evalLinear_empty _ (by rfl) x

open SpecSanity in
example (x : Assignment) : evalLinear ∅ x = 0 := by
  rw [evalLinear_empty]

open SpecSanity in
example (x : Assignment) : evalLinear ∅ x = 0 := evalLinear_empty x

open SpecSanity in
#check (evalLinear_empty)

end Linear.Simplex

/-! Outside the namespace, with both opened (as a later proof file might do),
the name is ambiguous. The three errors this file prints are expected and all
come from this section: "Ambiguous term evalLinear_empty" at the `rw`, the
unsolved goal it leaves, and the same ambiguity at the `#check`. -/

section
open Linear.Simplex Linear.Simplex.SpecSanity

example (x : Assignment) : evalLinear ∅ x = 0 := by
  rw [evalLinear_empty]

#check (evalLinear_empty)
end
