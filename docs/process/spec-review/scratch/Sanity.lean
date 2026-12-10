import Linear.Simplex.Spec

/-!
# Review round 1: facts about the specification, checked by Lean

Nothing here is part of the specification. Each theorem is a claim made in
`review-round1.md`, proved so that it does not rest on argument alone.

Build: `nix develop -c lake env lean docs/process/spec-review/scratch/Sanity.lean`
-/

open Linear.Simplex

namespace SpecReview

/-! ## `evalLinear` means what its doc comment says -/

theorem foldl_add_eq_sum (f : Var × SimplexNum → SimplexNum) (l : List (Var × SimplexNum))
    (init : SimplexNum) :
    l.foldl (fun acc p => acc + f p) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp [Rat.add_zero]
  | cons p ps ih => simp [ih, Rat.add_assoc]

/-- `evalLinear` is the sum of `coefficient * x var` over the entries of the map. -/
theorem evalLinear_eq_sum (expr : VarLitMapSum) (x : Assignment) :
    evalLinear expr x = (expr.toList.map (fun p => p.2 * x p.1)).sum := by
  unfold evalLinear
  rw [Std.TreeMap.foldl_eq_foldl_toList, foldl_add_eq_sum (fun p => p.2 * x p.1), Rat.zero_add]

/-- The empty expression is 0. -/
theorem evalLinear_empty (expr : VarLitMapSum) (h : expr.isEmpty) (x : Assignment) :
    evalLinear expr x = 0 := by
  have : expr.toList = [] := by
    have := Std.TreeMap.isEmpty_toList (t := expr)
    rw [h] at this
    exact List.isEmpty_iff.mp this
  rw [evalLinear_eq_sum, this]; rfl

/-- The value of an expression depends only on the variables that are its keys. -/
theorem evalLinear_congr (expr : VarLitMapSum) (x y : Assignment)
    (h : ∀ var, var ∈ expr → x var = y var) : evalLinear expr x = evalLinear expr y := by
  rw [evalLinear_eq_sum, evalLinear_eq_sum]
  congr 1
  apply List.map_congr_left
  intro p hp
  have hk : p.1 ∈ expr := by
    have := (Std.TreeMap.mem_toList_iff_getKey?_eq_some_and_getElem?_eq_some (t := expr)
      (k := p.1) (v := p.2)).mp hp
    exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (by rw [this.2]; rfl)
  rw [h p.1 hk]

/-! ## Consequences of `Sound` that the structure does not state outright -/

/-- An "infeasible" answer carries no objective results. `Sound` does not say
this in so many words, but it follows: any result would assert a feasible point. -/
theorem results_nil_of_infeasible {solve : Solver} (h : Sound solve)
    {domainMap : VarDomainMap} {objs : List ObjectiveFunction} {constraints : List PolyConstraint}
    {result : SimplexResult} (hs : solve domainMap objs constraints = some result)
    (hn : result.feasibleSystem = none) : result.objectiveResults = [] := by
  have hinf := h.infeasible domainMap objs constraints result hs hn
  cases hres : result.objectiveResults with
  | nil => rfl
  | cons r rs =>
    exfalso
    have hr : r ∈ result.objectiveResults := by rw [hres]; exact List.mem_cons_self
    cases ho : r.outcome with
    | optimal m => exact hinf _ (h.optimal domainMap objs constraints result hs r hr m ho).1
    | unbounded =>
      obtain ⟨y, hy, _⟩ := h.unbounded domainMap objs constraints result hs r hr ho 0
      exact hinf y hy

/-- "Optimal" and "unbounded" exclude each other, so a sound solver cannot hedge. -/
theorem not_isUnbounded_of_isOptimal {domainMap : VarDomainMap} {objs : List ObjectiveFunction}
    {constraints : List PolyConstraint} {obj : ObjectiveFunction} {x : Assignment}
    (h : IsOptimal domainMap objs constraints obj x) :
    ¬ IsUnbounded domainMap objs constraints obj := by
  intro hu
  obtain ⟨y, hy, hb⟩ := hu (obj.value x)
  have hw := h.2 y hy
  cases obj with
  | max o => exact (Rat.not_lt.mpr hw) hb
  | min o => exact (Rat.not_lt.mpr hw) hb

/-- A "feasible" answer and an "infeasible" answer exclude each other. -/
theorem not_infeasible_of_feasible {domainMap : VarDomainMap} {objs : List ObjectiveFunction}
    {constraints : List PolyConstraint}
    (h : ∃ x, Feasible domainMap objs constraints x) :
    ¬ ∀ x, ¬ Feasible domainMap objs constraints x := fun hn => h.elim hn

/-! ## The specification is not vacuous: wrong solvers are rejected -/

/-- The accepted trivial solver. -/
theorem sound_none : Sound (fun _ _ _ => none) := by
  constructor <;> intro _ _ _ _ h <;> simp at h

def emptyDomains : VarDomainMap := ⟨∅⟩

theorem feasible_trivial (objs : List ObjectiveFunction) (x : Assignment)
    (hobjs : ∀ obj ∈ objs, obj.objective.isEmpty) : Feasible emptyDomains objs [] x := by
  refine ⟨by simp, ?_⟩
  rintro var (⟨obj, hobj, hmem⟩ | ⟨c, hc, _⟩)
  · exact absurd hmem ((Std.TreeMap.isEmpty_iff_forall_not_mem.mp (hobjs obj hobj)) var)
  · simp at hc

/-- A solver that always answers "infeasible" is not sound. -/
theorem not_sound_alwaysInfeasible : ¬ Sound (fun _ _ _ => some ⟨none, []⟩) := by
  intro h
  exact h.infeasible emptyDomains [] [] ⟨none, []⟩ rfl rfl (fun _ => 0)
    (feasible_trivial [] _ (by simp))

def anySystem : FeasibleSystem := ⟨∅, [], [], 0⟩

/-- A solver that always answers "unbounded" is not sound. -/
theorem not_sound_alwaysUnbounded :
    ¬ Sound (fun _ objs _ => some ⟨some anySystem, objs.map (⟨·, .unbounded⟩)⟩) := by
  intro h
  have hu := h.unbounded emptyDomains [.max ∅] [] _ rfl ⟨.max ∅, .unbounded⟩ (by simp) rfl
  obtain ⟨y, _, hb⟩ := hu 0
  have hy : evalLinear (∅ : VarLitMap) y = 0 := evalLinear_empty _ (by rfl) y
  simp only [ObjectiveFunction.Beats, ObjectiveFunction.value, ObjectiveFunction.objective] at hb
  rw [hy] at hb
  exact Rat.lt_irrefl hb

/-- A solver that answers "feasible" but skips the objectives is not sound. -/
theorem not_sound_noResults : ¬ Sound (fun _ _ _ => some ⟨some anySystem, []⟩) := by
  intro h
  have := h.objectives emptyDomains [.max ∅] [] _ rfl rfl
  simp at this

/-! ## How `Feasible` relates to the textbook notion

`Feasible` enforces the domain of a variable only if the problem mentions it.
The textbook notion enforces every domain. The two agree unless the domain map
gives an *empty* domain to a variable the problem never mentions. -/

/-- Textbook feasibility: every constraint holds and every variable is in its domain. -/
def FeasiblePlain (domainMap : VarDomainMap) (constraints : List PolyConstraint)
    (x : Assignment) : Prop :=
  (∀ c ∈ constraints, c.Holds x) ∧ ∀ var, (domainMap.domainOf var).Contains (x var)

theorem feasible_of_feasiblePlain {domainMap : VarDomainMap} {objs : List ObjectiveFunction}
    {constraints : List PolyConstraint} {x : Assignment}
    (h : FeasiblePlain domainMap constraints x) : Feasible domainMap objs constraints x :=
  ⟨h.1, fun var _ => h.2 var⟩

theorem holds_congr (c : PolyConstraint) (x y : Assignment)
    (h : ∀ var, var ∈ c.lhs → x var = y var) : c.Holds x → c.Holds y := by
  cases c with
  | leq l r => intro hx; show evalLinear l y ≤ r; rw [← evalLinear_congr l x y h]; exact hx
  | geq l r => intro hx; show evalLinear l y ≥ r; rw [← evalLinear_congr l x y h]; exact hx
  | eq l r => intro hx; show evalLinear l y = r; rw [← evalLinear_congr l x y h]; exact hx

/-- If no unmentioned variable has an empty domain, every `Feasible` point agrees
on the mentioned variables with a textbook-feasible point. Objective values are
then equal too (`evalLinear_congr`), so nothing observable distinguishes the two
notions. -/
theorem feasiblePlain_of_feasible {domainMap : VarDomainMap} {objs : List ObjectiveFunction}
    {constraints : List PolyConstraint} {x : Assignment}
    (hne : ∀ var, ¬ Mentions objs constraints var → ∃ v, (domainMap.domainOf var).Contains v)
    (h : Feasible domainMap objs constraints x) :
    ∃ x', FeasiblePlain domainMap constraints x' ∧
      ∀ var, Mentions objs constraints var → x' var = x var := by
  classical
  refine ⟨fun var => if hm : Mentions objs constraints var then x var else (hne var hm).choose,
    ⟨?_, ?_⟩, ?_⟩
  · intro c hc
    refine holds_congr c x _ ?_ (h.1 c hc)
    intro var hvar
    have hm : Mentions objs constraints var := Or.inr ⟨c, hc, hvar⟩
    simp [hm]
  · intro var
    by_cases hm : Mentions objs constraints var
    · simp only [hm, dite_true]; exact h.2 var hm
    · simp only [hm, dite_false]; exact (hne var hm).choose_spec
  · intro var hm
    simp [hm]

/-- The quirk itself: an empty domain on a variable nobody mentions is ignored.
Here variable 7 must be both ≥ 1 and ≤ 0, yet the problem counts as feasible. -/
theorem empty_domain_of_unmentioned_var_ignored :
    Feasible ⟨(∅ : Std.TreeMap Var VarDomain).insert 7 (boundedRange 1 0)⟩ [] [] (fun _ => 0) := by
  refine ⟨by simp, ?_⟩
  rintro var (⟨obj, hobj, _⟩ | ⟨c, hc, _⟩)
  · simp at hobj
  · simp at hc

/-! ## Each small definition, pinned to a statement a reader can check by eye -/

theorem perm_sum_eq {l₁ l₂ : List SimplexNum} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l =>
    simp only [List.sum_cons]
    rw [← Rat.add_assoc, ← Rat.add_assoc, Rat.add_comm b a]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Adding a term for a new variable adds `coefficient * x var` to the value. -/
theorem evalLinear_insert (expr : VarLitMapSum) (var : Var) (coeff : SimplexNum)
    (h : var ∉ expr) (x : Assignment) :
    evalLinear (expr.insert var coeff) x = coeff * x var + evalLinear expr x := by
  rw [evalLinear_eq_sum, evalLinear_eq_sum]
  have hperm := (Std.TreeMap.toList_insert_perm (t := expr) (k := var) (v := coeff)).map
    (fun p => p.2 * x p.1)
  rw [perm_sum_eq hperm]
  have hfilter : expr.toList.filter (fun p => decide ¬(var == p.fst) = true) = expr.toList := by
    apply List.filter_eq_self.mpr
    intro p hp
    have hk : p.1 ∈ expr := by
      have := (Std.TreeMap.mem_toList_iff_getKey?_eq_some_and_getElem?_eq_some (t := expr)
        (k := p.1) (v := p.2)).mp hp
      exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (by rw [this.2]; rfl)
    have hne : var ≠ p.1 := fun heq => h (heq ▸ hk)
    simpa using hne
  rw [hfilter]
  simp

/-- A worked example: the map `{1 ↦ 2, 2 ↦ -3}` is the expression `2·x₁ - 3·x₂`. -/
example (x : Assignment) :
    evalLinear (((∅ : VarLitMap).insert 1 2).insert 2 (-3)) x = -3 * x 2 + (2 * x 1 + 0) := by
  rw [evalLinear_insert _ _ _ (by simp [Std.TreeMap.mem_insert]),
    evalLinear_insert _ _ _ (by simp), evalLinear_empty _ (by rfl)]

/-- A key with coefficient 0 contributes nothing to the value (but it still
counts as mentioned, see `Mentions`). -/
example (x : Assignment) : evalLinear ((∅ : VarLitMap).insert 5 0) x = 0 := by
  rw [evalLinear_insert _ _ _ (by simp), evalLinear_empty _ (by rfl)]
  simp [Rat.zero_mul, Rat.add_zero]

/-- A variable absent from a result map is 0. -/
theorem assignmentOf_of_not_mem (varValMap : VarLitMap) (var : Var) (h : var ∉ varValMap) :
    assignmentOf varValMap var = 0 :=
  Std.TreeMap.getD_eq_fallback h

/-- A variable absent from the domain map is unbounded. -/
theorem domainOf_of_not_mem (domainMap : VarDomainMap) (var : Var)
    (h : var ∉ domainMap.unVarDomainMap) : domainMap.domainOf var = unbounded :=
  Std.TreeMap.getD_eq_fallback h

theorem contains_unbounded (v : SimplexNum) : unbounded.Contains v := by
  simp [VarDomain.Contains, unbounded]

theorem contains_nonNegative (v : SimplexNum) : nonNegative.Contains v ↔ 0 ≤ v := by
  simp [VarDomain.Contains, nonNegative]

theorem contains_boundedRange (l u v : SimplexNum) :
    (boundedRange l u).Contains v ↔ l ≤ v ∧ v ≤ u := by
  simp [VarDomain.Contains, boundedRange]

/-- A domain whose lower bound exceeds its upper bound contains nothing. -/
theorem not_contains_of_lt (l u v : SimplexNum) (h : u < l) : ¬ (boundedRange l u).Contains v := by
  rw [contains_boundedRange]
  rintro ⟨hl, hu⟩
  exact (Rat.not_lt.mpr (Rat.le_trans hl hu)) h

example (lhs : VarLitMapSum) (rhs : SimplexNum) (x : Assignment) :
    (PolyConstraint.leq lhs rhs).Holds x ↔ evalLinear lhs x ≤ rhs := Iff.rfl
example (lhs : VarLitMapSum) (rhs : SimplexNum) (x : Assignment) :
    (PolyConstraint.geq lhs rhs).Holds x ↔ rhs ≤ evalLinear lhs x := Iff.rfl
example (lhs : VarLitMapSum) (rhs : SimplexNum) (x : Assignment) :
    (PolyConstraint.eq lhs rhs).Holds x ↔ evalLinear lhs x = rhs := Iff.rfl

example (o : VarLitMapSum) (x y : Assignment) :
    (ObjectiveFunction.max o).NoWorse x y ↔ evalLinear o y ≤ evalLinear o x := Iff.rfl
example (o : VarLitMapSum) (x y : Assignment) :
    (ObjectiveFunction.min o).NoWorse x y ↔ evalLinear o x ≤ evalLinear o y := Iff.rfl
example (o : VarLitMapSum) (y : Assignment) (bound : SimplexNum) :
    (ObjectiveFunction.max o).Beats y bound ↔ bound < evalLinear o y := Iff.rfl
example (o : VarLitMapSum) (y : Assignment) (bound : SimplexNum) :
    (ObjectiveFunction.min o).Beats y bound ↔ evalLinear o y < bound := Iff.rfl

/-! ## `=` on maps is not "same entries"

`Sound.objectives` compares objectives with `=`. On a `TreeMap` that is equality
of the underlying trees. The two maps below hold the same entries and are not
equal, because they were built in a different order. So the port has to hand
back the objective it was given, not a rebuilt copy. -/

def rootKey (m : VarLitMap) : Option Var :=
  match m.inner.inner with
  | .inner _ k _ _ _ => some k
  | .leaf => none

def oneThenTwo : VarLitMap := ((∅ : VarLitMap).insert 1 0).insert 2 0
def twoThenOne : VarLitMap := ((∅ : VarLitMap).insert 2 0).insert 1 0

theorem same_entries (var : Var) (fallback : SimplexNum) :
    oneThenTwo.getD var fallback = twoThenOne.getD var fallback := by
  simp only [oneThenTwo, twoThenOne, Std.TreeMap.getD_insert, Std.TreeMap.getD_emptyc]
  by_cases h1 : (1 : Var) = var <;> by_cases h2 : (2 : Var) = var <;> simp_all

theorem not_equal : oneThenTwo ≠ twoThenOne := by
  intro h
  have h1 : rootKey oneThenTwo = some 1 := by rfl
  have h2 : rootKey twoThenOne = some 2 := by rfl
  rw [h] at h1
  rw [h1] at h2
  cases h2

end SpecReview

#print axioms SpecReview.evalLinear_eq_sum
#print axioms SpecReview.evalLinear_congr
#print axioms SpecReview.evalLinear_insert
#print axioms SpecReview.results_nil_of_infeasible
#print axioms SpecReview.not_isUnbounded_of_isOptimal
#print axioms SpecReview.not_sound_alwaysInfeasible
#print axioms SpecReview.not_sound_alwaysUnbounded
#print axioms SpecReview.not_sound_noResults
#print axioms SpecReview.feasiblePlain_of_feasible
#print axioms SpecReview.empty_domain_of_unmentioned_var_ignored
#print axioms SpecReview.same_entries
#print axioms SpecReview.not_equal
