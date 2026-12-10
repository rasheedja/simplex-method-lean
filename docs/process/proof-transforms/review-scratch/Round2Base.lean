import Linear
import Linear.Simplex.Proofs.LinearExpr
import Linear.Simplex.Proofs.Fuel
import Linear.Simplex.Solver.TwoPhase

/-!
# Plan review: the planner's scratch file with the reviewer's Part 7 appended

Everything up to Part 6 is `scratch/Transforms.lean`, byte for byte. Part 7 is
the reviewer's: the bridge of `review-scratch/Bridge.lean` on top of the real
definitions, `Sound (solve fuel)` from phase theorems stated with
"non-negative everywhere", the hypothesis form of `postprocess_optimal`, and a
probe of what `simp?` gives for one `Block` lemma. Run from the worktree root:

    nix develop -c lake env lean docs/process/proof-transforms/review-scratch/TransformsPlus.lean
-/

namespace Linear.Simplex

set_option autoImplicit false

open Std

/-! ## Part 0: definitions -/

/-- `y` is a feasible point of a problem in which every variable is
non-negative: every constraint holds and every mentioned variable is `≥ 0`. -/
def FeasibleNonneg (objs : List ObjectiveFunction) (constraints : List PolyConstraint)
    (y : Assignment) : Prop :=
  (∀ c ∈ constraints, c.Holds y) ∧ ∀ var, Mentions objs constraints var → 0 ≤ y var

/-- `IsOptimal` for a problem in which every variable is non-negative. -/
def IsOptimalNonneg (objs : List ObjectiveFunction) (constraints : List PolyConstraint)
    (obj : ObjectiveFunction) (y : Assignment) : Prop :=
  FeasibleNonneg objs constraints y ∧
    ∀ y', FeasibleNonneg objs constraints y' → obj.NoWorse y y'

/-- `IsUnbounded` for a problem in which every variable is non-negative. -/
def IsUnboundedNonneg (objs : List ObjectiveFunction) (constraints : List PolyConstraint)
    (obj : ObjectiveFunction) : Prop :=
  ∀ bound, ∃ y, FeasibleNonneg objs constraints y ∧ obj.Beats y bound

/-- One transform undone on an assignment of the transformed problem. -/
def VarTransform.decode : VarTransform → Assignment → Assignment
  | .addUpperBound _ _, y => y
  | .shift origVar shiftedVar shiftBy, y =>
    fun var => if var = origVar then y shiftedVar + shiftBy else y var
  | .split origVar posVar negVar, y =>
    fun var => if var = origVar then y posVar - y negVar else y var
  | .fix fixedVar value, y => fun var => if var = fixedVar then value else y var

/-- All transforms undone, in the order `unapplyTransformsToVarMap` uses. -/
def decode (transforms : List VarTransform) (y : Assignment) : Assignment :=
  transforms.foldl (fun acc transform => transform.decode acc) y

/-- The objectives after the transforms, as `preprocess` computes them. -/
def transformObjectives (transforms : List VarTransform) (objs : List ObjectiveFunction) :
    List ObjectiveFunction :=
  objs.map (fun obj => transforms.foldr applyTransformToObjective obj)

/-- The constraints after the transforms, as `preprocess` computes them. -/
def transformConstraints (transforms : List VarTransform) (constraints : List PolyConstraint) :
    List PolyConstraint :=
  transforms.foldr applyTransformToConstraints constraints

/-- The variables a transform introduces are distinct and the problem does not
mention them. -/
def VarTransform.Fresh (objs : List ObjectiveFunction) (constraints : List PolyConstraint) :
    VarTransform → Prop
  | .shift _ shiftedVar _ => ¬ Mentions objs constraints shiftedVar
  | .split _ posVar negVar =>
    posVar ≠ negVar ∧ ¬ Mentions objs constraints posVar ∧ ¬ Mentions objs constraints negVar
  | _ => True

/-- Every transform of the list is `Fresh` for the problem it is applied to:
the problem after the transforms behind it in the list. -/
def FreshFor (objs : List ObjectiveFunction) (constraints : List PolyConstraint) :
    List VarTransform → Prop
  | [] => True
  | t :: ts =>
    FreshFor objs constraints ts ∧
      t.Fresh (transformObjectives ts objs) (transformConstraints ts constraints)

/-- The condition a transform's own new constraint puts on an assignment of the
transformed problem. -/
def VarTransform.BoundHolds : VarTransform → Assignment → Prop
  | .addUpperBound var bound, y => y var ≤ bound
  | _, _ => True

/-- The upper-bound rows of all transforms, each read at the stage of decoding
where its variable has not been substituted yet. -/
def BoundsHold : List VarTransform → Assignment → Prop
  | [], _ => True
  | t :: ts, y => t.BoundHolds y ∧ BoundsHold ts (t.decode y)

/-! ### The non-negative problem: checked facts about the three definitions -/

/-- `FeasibleNonneg` is `Feasible` for a domain map that makes every mentioned
variable `nonNegative`. -/
theorem feasible_iff_feasibleNonneg {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint}
    (h : ∀ var, Mentions objs cs var → dm.domainOf var = nonNegative) (y : Assignment) :
    Feasible dm objs cs y ↔ FeasibleNonneg objs cs y :=
  and_congr Iff.rfl (forall_congr' fun var => forall_congr' fun hvar => by
    rw [h var hvar]
    exact SpecSanity.contains_nonNegative _)

/-- `IsOptimalNonneg` is `IsOptimal` for such a domain map. -/
theorem isOptimal_iff_isOptimalNonneg {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint}
    (h : ∀ var, Mentions objs cs var → dm.domainOf var = nonNegative) (obj : ObjectiveFunction)
    (y : Assignment) : IsOptimal dm objs cs obj y ↔ IsOptimalNonneg objs cs obj y :=
  and_congr (feasible_iff_feasibleNonneg h y)
    (forall_congr' fun y' => imp_congr (feasible_iff_feasibleNonneg h y') Iff.rfl)

/-- `IsUnboundedNonneg` is `IsUnbounded` for such a domain map. -/
theorem isUnbounded_iff_isUnboundedNonneg {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint}
    (h : ∀ var, Mentions objs cs var → dm.domainOf var = nonNegative) (obj : ObjectiveFunction) :
    IsUnbounded dm objs cs obj ↔ IsUnboundedNonneg objs cs obj :=
  forall_congr' fun _ => exists_congr fun y => and_congr (feasible_iff_feasibleNonneg h y) Iff.rfl

/-- An assignment that is non-negative everywhere and satisfies the constraints
is feasible, whatever the objectives. -/
theorem feasibleNonneg_of_nonneg {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {y : Assignment} (hcs : ∀ c ∈ cs, c.Holds y) (h0 : ∀ var, 0 ≤ y var) :
    FeasibleNonneg objs cs y :=
  ⟨hcs, fun var _ => h0 var⟩

/-- Fewer objectives, fewer variables that have to be non-negative. Phase one
knows nothing about the objectives; this takes its "no feasible point" from
`[]` to the transformed objectives. -/
theorem FeasibleNonneg.of_objs {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {y : Assignment} (h : FeasibleNonneg objs cs y) : FeasibleNonneg [] cs y :=
  ⟨h.1, fun var hvar => h.2 var (hvar.elim (fun ⟨_, ho, _⟩ => nomatch ho) Or.inr)⟩

/-! ## Part 1: one transform -/

/-! ### `withLhs`, `withRhs`, `withObjective` -/

@[simp] theorem lhs_withLhs (l : VarLitMapSum) (c : PolyConstraint) : (withLhs l c).lhs = l := by
  cases c <;> rfl
@[simp] theorem rhs_withLhs (l : VarLitMapSum) (c : PolyConstraint) : (withLhs l c).rhs = c.rhs := by
  cases c <;> rfl
@[simp] theorem lhs_withRhs (r : SimplexNum) (c : PolyConstraint) : (withRhs r c).lhs = c.lhs := by
  cases c <;> rfl
@[simp] theorem rhs_withRhs (r : SimplexNum) (c : PolyConstraint) : (withRhs r c).rhs = r := by
  cases c <;> rfl
@[simp] theorem constraintKind_withLhs (l : VarLitMapSum) (c : PolyConstraint) :
    constraintKind (withLhs l c) = constraintKind c := by cases c <;> rfl
@[simp] theorem constraintKind_withRhs (r : SimplexNum) (c : PolyConstraint) :
    constraintKind (withRhs r c) = constraintKind c := by cases c <;> rfl
@[simp] theorem objective_withObjective (o : VarLitMapSum) (obj : ObjectiveFunction) :
    (withObjective o obj).objective = o := by cases obj <;> rfl
@[simp] theorem isMax_withObjective (o : VarLitMapSum) (obj : ObjectiveFunction) :
    isMax (withObjective o obj) = isMax obj := by cases obj <;> rfl

/-- Two constraints with the same relation, read at two assignments: if
`lhs - rhs` has the same value, one holds exactly when the other does. -/
theorem holds_iff_of_sub_eq (c c' : PolyConstraint) (x y : Assignment)
    (hkind : constraintKind c' = constraintKind c)
    (h : evalLinear c'.lhs y - c'.rhs = evalLinear c.lhs x - c.rhs) : c'.Holds y ↔ c.Holds x := by
  cases c <;> cases c' <;> simp [constraintKind] at hkind <;>
    simp only [PolyConstraint.Holds, PolyConstraint.lhs, PolyConstraint.rhs] at * <;> grind

/-- A constraint holds at two assignments that agree on its keys. -/
theorem holds_congr (c : PolyConstraint) (x y : Assignment)
    (h : ∀ var, var ∈ c.lhs → x var = y var) : c.Holds x ↔ c.Holds y :=
  ⟨SpecSanity.holds_congr c x y h, SpecSanity.holds_congr c y x (fun v hv => (h v hv).symm)⟩

/-- `NoWorse` and `Beats` read through `isMax`. -/
theorem noWorse_iff (obj : ObjectiveFunction) (x y : Assignment) :
    obj.NoWorse x y ↔ if isMax obj then obj.value y ≤ obj.value x else obj.value x ≤ obj.value y := by
  cases obj <;> simp [ObjectiveFunction.NoWorse, isMax]

theorem beats_iff (obj : ObjectiveFunction) (y : Assignment) (bound : SimplexNum) :
    obj.Beats y bound ↔ if isMax obj then bound < obj.value y else obj.value y < bound := by
  cases obj <;> simp [ObjectiveFunction.Beats, isMax]

/-! ### `shiftVarInMap`, `splitVarInMap` -/

theorem shiftVarInMap_snd (v f : Var) (s : SimplexNum) (e : VarLitMapSum) :
    (shiftVarInMap v f s e).2 = coeff e v * s := by
  unfold shiftVarInMap
  cases h : e[v]? with
  | none => simp [coeff_of_getElem?_eq_none h]
  | some c => simp [coeff_of_getElem?_eq_some h]

theorem mem_shiftVarInMap (v f : Var) (s : SimplexNum) (e : VarLitMapSum) (w : Var) :
    w ∈ (shiftVarInMap v f s e).1 ↔ (w ∈ e ∧ w ≠ v) ∨ (w = f ∧ v ∈ e) := by
  unfold shiftVarInMap
  cases h : e[v]? with
  | none =>
    have hv := not_mem_of_getElem?_eq_none h
    simp only
    constructor
    · intro hw
      exact Or.inl ⟨hw, fun e => hv (e ▸ hw)⟩
    · rintro (⟨hw, _⟩ | ⟨_, hv'⟩)
      · exact hw
      · exact absurd hv' hv
  | some c =>
    have hv := mem_of_getElem?_eq_some h
    simp only [TreeMap.mem_insert, TreeMap.mem_erase, compare_eq_iff_eq, ne_eq]
    grind

theorem evalLinear_shiftVarInMap (v f : Var) (s : SimplexNum) (e : VarLitMapSum) (y : Assignment)
    (hf : coeff e f = 0) :
    evalLinear (shiftVarInMap v f s e).1 y = evalLinear e y + coeff e v * (y f - y v) := by
  unfold shiftVarInMap
  cases h : e[v]? with
  | none =>
    simp only
    rw [coeff_of_getElem?_eq_none h]
    grind
  | some c =>
    simp only
    rw [evalLinear_insert, evalLinear_erase, coeff_erase, coeff_of_getElem?_eq_some h]
    split <;> grind

theorem mem_splitVarInMap (v p n : Var) (e : VarLitMapSum) (w : Var) :
    w ∈ splitVarInMap v p n e ↔ (w ∈ e ∧ w ≠ v) ∨ ((w = p ∨ w = n) ∧ v ∈ e) := by
  unfold splitVarInMap
  cases h : e[v]? with
  | none =>
    have hv := not_mem_of_getElem?_eq_none h
    simp only
    constructor
    · intro hw
      exact Or.inl ⟨hw, fun e => hv (e ▸ hw)⟩
    · rintro (⟨hw, _⟩ | ⟨_, hv'⟩)
      · exact hw
      · exact absurd hv' hv
  | some c =>
    have hv := mem_of_getElem?_eq_some h
    simp only [TreeMap.mem_insert, TreeMap.mem_erase, compare_eq_iff_eq, ne_eq]
    grind

theorem evalLinear_splitVarInMap (v p n : Var) (e : VarLitMapSum) (y : Assignment)
    (hpn : p ≠ n) (hp : coeff e p = 0) (hn : coeff e n = 0) :
    evalLinear (splitVarInMap v p n e) y = evalLinear e y + coeff e v * (y p - y n - y v) := by
  unfold splitVarInMap
  cases h : e[v]? with
  | none =>
    simp only
    rw [coeff_of_getElem?_eq_none h]
    grind
  | some c =>
    simp only
    rw [evalLinear_insert, evalLinear_insert, evalLinear_erase, coeff_insert, coeff_erase,
      coeff_erase, coeff_of_getElem?_eq_some h]
    have hnp : ¬ n = p := fun e => hpn e.symm
    simp only [hnp, ↓reduceIte]
    split <;> split <;> grind

/-! ### The constraints -/

theorem lhs_applyShiftToConstraint (v f : Var) (s : SimplexNum) (c : PolyConstraint) :
    (applyShiftToConstraint v f s c).lhs = (shiftVarInMap v f s c.lhs).1 := by
  simp [applyShiftToConstraint]

theorem lhs_applySplitToConstraint (v p n : Var) (c : PolyConstraint) :
    (applySplitToConstraint v p n c).lhs = splitVarInMap v p n c.lhs := by
  simp [applySplitToConstraint]

theorem mem_lhs_applyFixToConstraint (v : Var) (a : SimplexNum) (c : PolyConstraint) (w : Var) :
    w ∈ (applyFixToConstraint v a c).lhs ↔ w ∈ c.lhs ∧ w ≠ v := by
  unfold applyFixToConstraint
  cases h : c.lhs[v]? with
  | none =>
    have hv := not_mem_of_getElem?_eq_none h
    simp only
    exact ⟨fun hw => ⟨hw, fun e => hv (e ▸ hw)⟩, fun hw => hw.1⟩
  | some k =>
    simp only [lhs_withLhs, TreeMap.mem_erase, compare_eq_iff_eq, ne_eq]
    grind

theorem holds_applyShiftToConstraint (v f : Var) (s : SimplexNum) (c : PolyConstraint)
    (y : Assignment) (hf : coeff c.lhs f = 0) :
    (applyShiftToConstraint v f s c).Holds y ↔ c.Holds ((VarTransform.shift v f s).decode y) := by
  apply holds_iff_of_sub_eq
  · simp [applyShiftToConstraint]
  · simp only [applyShiftToConstraint, lhs_withRhs, lhs_withLhs, rhs_withRhs, VarTransform.decode]
    rw [evalLinear_shiftVarInMap v f s c.lhs y hf, shiftVarInMap_snd, evalLinear_update]
    grind

theorem holds_applySplitToConstraint (v p n : Var) (c : PolyConstraint) (y : Assignment)
    (hpn : p ≠ n) (hp : coeff c.lhs p = 0) (hn : coeff c.lhs n = 0) :
    (applySplitToConstraint v p n c).Holds y ↔ c.Holds ((VarTransform.split v p n).decode y) := by
  apply holds_iff_of_sub_eq
  · simp [applySplitToConstraint]
  · simp only [applySplitToConstraint, lhs_withLhs, rhs_withLhs, VarTransform.decode]
    rw [evalLinear_splitVarInMap v p n c.lhs y hpn hp hn, evalLinear_update]

theorem holds_applyFixToConstraint (v : Var) (a : SimplexNum) (c : PolyConstraint)
    (y : Assignment) :
    (applyFixToConstraint v a c).Holds y ↔ c.Holds ((VarTransform.fix v a).decode y) := by
  unfold applyFixToConstraint
  cases h : c.lhs[v]? with
  | none =>
    simp only [VarTransform.decode]
    apply holds_iff_of_sub_eq _ _ _ _ rfl
    rw [evalLinear_update, coeff_of_getElem?_eq_none h]
    grind
  | some k =>
    simp only [VarTransform.decode]
    apply holds_iff_of_sub_eq
    · simp
    · simp only [lhs_withLhs, rhs_withLhs, rhs_withRhs]
      rw [evalLinear_erase, evalLinear_update, coeff_of_getElem?_eq_some h]
      grind

/-! ### Freshness, read as coefficients -/

theorem coeff_objective_of_not_mentions {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {f : Var} (h : ¬ Mentions objs cs f) {obj : ObjectiveFunction}
    (hobj : obj ∈ objs) : coeff obj.objective f = 0 :=
  coeff_of_not_mem (fun hm => h (Or.inl ⟨obj, hobj, hm⟩))

theorem coeff_lhs_of_not_mentions {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {f : Var} (h : ¬ Mentions objs cs f) {c : PolyConstraint}
    (hc : c ∈ cs) : coeff c.lhs f = 0 :=
  coeff_of_not_mem (fun hm => h (Or.inr ⟨c, hc, hm⟩))

/-! ### One transform on the constraints -/

/-- **One transform, constraints.** `y` satisfies the transformed constraints
exactly when the decoded assignment satisfies the constraints it was applied
to, and `y` satisfies the transform's own row. -/
theorem holds_applyTransformToConstraints (t : VarTransform) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (y : Assignment) (hfresh : t.Fresh objs cs) :
    (∀ c ∈ applyTransformToConstraints t cs, c.Holds y)
      ↔ t.BoundHolds y ∧ ∀ c ∈ cs, c.Holds (t.decode y) := by
  cases t with
  | addUpperBound v u =>
    simp only [applyTransformToConstraints, List.forall_mem_cons, VarTransform.BoundHolds,
      VarTransform.decode, PolyConstraint.Holds, evalLinear_singleton, Rat.one_mul]
  | shift v f s =>
    simp only [applyTransformToConstraints, List.forall_mem_map, VarTransform.BoundHolds, true_and]
    exact forall_congr' fun c => forall_congr' fun hc =>
      holds_applyShiftToConstraint v f s c y (coeff_lhs_of_not_mentions hfresh hc)
  | split v p n =>
    simp only [applyTransformToConstraints, List.forall_mem_map, VarTransform.BoundHolds, true_and]
    exact forall_congr' fun c => forall_congr' fun hc =>
      holds_applySplitToConstraint v p n c y hfresh.1 (coeff_lhs_of_not_mentions hfresh.2.1 hc)
        (coeff_lhs_of_not_mentions hfresh.2.2 hc)
  | fix v a =>
    simp only [applyTransformToConstraints, List.forall_mem_map, VarTransform.BoundHolds, true_and]
    exact forall_congr' fun c => forall_congr' fun _ => holds_applyFixToConstraint v a c y

/-! ### One transform on an objective -/

@[simp] theorem isMax_applyTransformToObjective (t : VarTransform) (obj : ObjectiveFunction) :
    isMax (applyTransformToObjective t obj) = isMax obj := by
  cases t <;> simp [applyTransformToObjective, applyShiftToObjective, applySplitToObjective]

/-- **One transform, objective.** The objective at the decoded assignment is
the transformed objective at `y` plus a constant: the objective at the decoded
origin. A `shift` drops `coeff * shiftBy`, a `fix` drops `coeff * value`. -/
theorem value_decode_one (t : VarTransform) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (obj : ObjectiveFunction) (hobj : obj ∈ objs)
    (hfresh : t.Fresh objs cs) (y : Assignment) :
    obj.value (t.decode y)
      = (applyTransformToObjective t obj).value y + obj.value (t.decode (fun _ => 0)) := by
  cases t with
  | addUpperBound v u =>
    simp only [VarTransform.decode, applyTransformToObjective, ObjectiveFunction.value,
      evalLinear_zero]
    grind
  | shift v f s =>
    simp only [VarTransform.decode, applyTransformToObjective, applyShiftToObjective,
      ObjectiveFunction.value, objective_withObjective]
    rw [evalLinear_shiftVarInMap v f 0 _ y (coeff_objective_of_not_mentions hfresh hobj),
      evalLinear_update, evalLinear_update, evalLinear_zero]
    grind
  | split v p n =>
    simp only [VarTransform.decode, applyTransformToObjective, applySplitToObjective,
      ObjectiveFunction.value, objective_withObjective]
    rw [evalLinear_splitVarInMap v p n _ y hfresh.1
        (coeff_objective_of_not_mentions hfresh.2.1 hobj)
        (coeff_objective_of_not_mentions hfresh.2.2 hobj),
      evalLinear_update, evalLinear_update, evalLinear_zero]
    grind
  | fix v a =>
    simp only [VarTransform.decode, applyTransformToObjective, ObjectiveFunction.value,
      objective_withObjective]
    rw [evalLinear_erase, evalLinear_update, evalLinear_update, evalLinear_zero]
    grind

/-- What one transform drops from an objective, spelled out. -/
theorem value_decode_one_origin (t : VarTransform) (obj : ObjectiveFunction) :
    obj.value (t.decode (fun _ => 0))
      = match t with
        | .shift v _ s => coeff obj.objective v * s
        | .fix v a => coeff obj.objective v * a
        | _ => 0 := by
  cases t <;> simp only [VarTransform.decode, ObjectiveFunction.value] <;>
    first
      | exact evalLinear_zero _
      | (rw [evalLinear_update, evalLinear_zero]; grind)

/-! ### One transform and the mentioned variables -/

/-- Mapping a substitution of `v` over the objectives and the constraints:
every other mentioned variable stays, `v` goes, and the variables `F` come in
if `v` was mentioned. -/
theorem mentions_map_subst (objs : List ObjectiveFunction) (cs : List PolyConstraint)
    (g₁ : ObjectiveFunction → ObjectiveFunction) (g₂ : PolyConstraint → PolyConstraint)
    (v : Var) (F : Var → Prop)
    (h₁ : ∀ obj w, w ∈ (g₁ obj).objective ↔ (w ∈ obj.objective ∧ w ≠ v) ∨ (F w ∧ v ∈ obj.objective))
    (h₂ : ∀ c w, w ∈ (g₂ c).lhs ↔ (w ∈ c.lhs ∧ w ≠ v) ∨ (F w ∧ v ∈ c.lhs)) (w : Var) :
    Mentions (objs.map g₁) (cs.map g₂) w
      ↔ (Mentions objs cs w ∧ w ≠ v) ∨ (F w ∧ Mentions objs cs v) := by
  unfold Mentions
  constructor
  · rintro (⟨obj', hobj', hw⟩ | ⟨c', hc', hw⟩)
    · obtain ⟨obj, hobj, rfl⟩ := List.mem_map.mp hobj'
      rcases (h₁ obj w).mp hw with ⟨hw, hne⟩ | ⟨hF, hv⟩
      · exact Or.inl ⟨Or.inl ⟨obj, hobj, hw⟩, hne⟩
      · exact Or.inr ⟨hF, Or.inl ⟨obj, hobj, hv⟩⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      rcases (h₂ c w).mp hw with ⟨hw, hne⟩ | ⟨hF, hv⟩
      · exact Or.inl ⟨Or.inr ⟨c, hc, hw⟩, hne⟩
      · exact Or.inr ⟨hF, Or.inr ⟨c, hc, hv⟩⟩
  · rintro (⟨(⟨obj, hobj, hw⟩ | ⟨c, hc, hw⟩), hne⟩ | ⟨hF, (⟨obj, hobj, hv⟩ | ⟨c, hc, hv⟩)⟩)
    · exact Or.inl ⟨_, List.mem_map_of_mem hobj, (h₁ obj w).mpr (Or.inl ⟨hw, hne⟩)⟩
    · exact Or.inr ⟨_, List.mem_map_of_mem hc, (h₂ c w).mpr (Or.inl ⟨hw, hne⟩)⟩
    · exact Or.inl ⟨_, List.mem_map_of_mem hobj, (h₁ obj w).mpr (Or.inr ⟨hF, hv⟩)⟩
    · exact Or.inr ⟨_, List.mem_map_of_mem hc, (h₂ c w).mpr (Or.inr ⟨hF, hv⟩)⟩

theorem applyTransformToObjective_addUpperBound (v : Var) (u : SimplexNum) :
    applyTransformToObjective (.addUpperBound v u) = id := rfl
theorem applyTransformToObjective_shift (v f : Var) (s : SimplexNum) :
    applyTransformToObjective (.shift v f s) = applyShiftToObjective v f s := rfl
theorem applyTransformToObjective_split (v p n : Var) :
    applyTransformToObjective (.split v p n) = applySplitToObjective v p n := rfl
theorem applyTransformToObjective_fix (v : Var) (a : SimplexNum) :
    applyTransformToObjective (.fix v a)
      = fun obj => withObjective (obj.objective.erase v) obj := rfl

/-- **One transform, mentioned variables.** -/
theorem mentions_applyTransform (t : VarTransform) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (w : Var) :
    Mentions (objs.map (applyTransformToObjective t)) (applyTransformToConstraints t cs) w
      ↔ match t with
        | .addUpperBound v _ => Mentions objs cs w ∨ w = v
        | .shift v f _ => (Mentions objs cs w ∧ w ≠ v) ∨ (w = f ∧ Mentions objs cs v)
        | .split v p n => (Mentions objs cs w ∧ w ≠ v) ∨ ((w = p ∨ w = n) ∧ Mentions objs cs v)
        | .fix v _ => Mentions objs cs w ∧ w ≠ v := by
  cases t with
  | addUpperBound v u =>
    simp only [Mentions, applyTransformToObjective_addUpperBound, applyTransformToConstraints,
      List.map_id, List.mem_cons]
    constructor
    · rintro (h | ⟨c, (rfl | hc), hw⟩)
      · exact Or.inl (Or.inl h)
      · right
        have hw' : w ∈ ((∅ : VarLitMapSum).insert v 1) := hw
        rcases TreeMap.mem_insert.mp hw' with h | h
        · exact (compare_eq_iff_eq.mp h).symm
        · exact absurd h TreeMap.not_mem_emptyc
      · exact Or.inl (Or.inr ⟨c, hc, hw⟩)
    · rintro ((h | ⟨c, hc, hw⟩) | rfl)
      · exact Or.inl h
      · exact Or.inr ⟨c, Or.inr hc, hw⟩
      · exact Or.inr ⟨_, Or.inl rfl, by simp [PolyConstraint.lhs, TreeMap.mem_insert]⟩
  | shift v f s =>
    simp only [applyTransformToObjective_shift, applyTransformToConstraints]
    exact mentions_map_subst objs cs _ _ v (· = f)
      (fun obj w => by
        simp only [applyShiftToObjective, objective_withObjective]
        exact mem_shiftVarInMap v f 0 obj.objective w)
      (fun c w => by
        rw [lhs_applyShiftToConstraint]
        exact mem_shiftVarInMap v f s c.lhs w) w
  | split v p n =>
    simp only [applyTransformToObjective_split, applyTransformToConstraints]
    exact mentions_map_subst objs cs _ _ v (fun w => w = p ∨ w = n)
      (fun obj w => by
        simp only [applySplitToObjective, objective_withObjective]
        exact mem_splitVarInMap v p n obj.objective w)
      (fun c w => by
        rw [lhs_applySplitToConstraint]
        exact mem_splitVarInMap v p n c.lhs w) w
  | fix v a =>
    simp only [applyTransformToObjective_fix, applyTransformToConstraints]
    have := mentions_map_subst objs cs
      (fun obj => withObjective (obj.objective.erase v) obj) (applyFixToConstraint v a) v
      (fun _ => False)
      (fun obj w => by
        simp only [objective_withObjective, TreeMap.mem_erase, compare_eq_iff_eq, ne_eq]
        grind)
      (fun c w => by
        rw [mem_lhs_applyFixToConstraint]
        simp)
      w
    simpa using this

/-! ## Part 2: a list of transforms -/

@[simp] theorem decode_nil (y : Assignment) : decode [] y = y := rfl
@[simp] theorem decode_cons (t : VarTransform) (ts : List VarTransform) (y : Assignment) :
    decode (t :: ts) y = decode ts (t.decode y) := rfl
theorem decode_append (ts ts' : List VarTransform) (y : Assignment) :
    decode (ts ++ ts') y = decode ts' (decode ts y) := by
  simp [decode, List.foldl_append]

@[simp] theorem transformConstraints_nil (cs : List PolyConstraint) :
    transformConstraints [] cs = cs := rfl
theorem transformConstraints_cons (t : VarTransform) (ts : List VarTransform)
    (cs : List PolyConstraint) :
    transformConstraints (t :: ts) cs = applyTransformToConstraints t (transformConstraints ts cs) :=
  rfl
theorem transformConstraints_append (ts ts' : List VarTransform) (cs : List PolyConstraint) :
    transformConstraints (ts ++ ts') cs = transformConstraints ts (transformConstraints ts' cs) := by
  simp [transformConstraints, List.foldr_append]

@[simp] theorem transformObjectives_nil (objs : List ObjectiveFunction) :
    transformObjectives [] objs = objs := by
  simp [transformObjectives]
theorem transformObjectives_cons (t : VarTransform) (ts : List VarTransform)
    (objs : List ObjectiveFunction) :
    transformObjectives (t :: ts) objs
      = (transformObjectives ts objs).map (applyTransformToObjective t) := by
  simp [transformObjectives, List.map_map]
theorem transformObjectives_append (ts ts' : List VarTransform) (objs : List ObjectiveFunction) :
    transformObjectives (ts ++ ts') objs = transformObjectives ts (transformObjectives ts' objs) := by
  simp [transformObjectives, List.map_map, List.foldr_append]

/-- **One more transform, mentioned variables.** -/
theorem mentions_cons (t : VarTransform) (ts : List VarTransform) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (w : Var) :
    Mentions (transformObjectives (t :: ts) objs) (transformConstraints (t :: ts) cs) w
      ↔ match t with
        | .addUpperBound v _ =>
          Mentions (transformObjectives ts objs) (transformConstraints ts cs) w ∨ w = v
        | .shift v f _ =>
          (Mentions (transformObjectives ts objs) (transformConstraints ts cs) w ∧ w ≠ v) ∨
            (w = f ∧ Mentions (transformObjectives ts objs) (transformConstraints ts cs) v)
        | .split v p n =>
          (Mentions (transformObjectives ts objs) (transformConstraints ts cs) w ∧ w ≠ v) ∨
            ((w = p ∨ w = n) ∧
              Mentions (transformObjectives ts objs) (transformConstraints ts cs) v)
        | .fix v _ =>
          Mentions (transformObjectives ts objs) (transformConstraints ts cs) w ∧ w ≠ v := by
  rw [transformObjectives_cons, transformConstraints_cons]
  exact mentions_applyTransform t _ _ w

theorem freshFor_append (objs : List ObjectiveFunction) (cs : List PolyConstraint)
    (ts ts' : List VarTransform) :
    FreshFor objs cs (ts ++ ts')
      ↔ FreshFor objs cs ts' ∧
        FreshFor (transformObjectives ts' objs) (transformConstraints ts' cs) ts := by
  induction ts with
  | nil => simp [FreshFor]
  | cons t ts ih =>
    simp only [List.cons_append, FreshFor, ih, transformObjectives_append,
      transformConstraints_append]
    grind

theorem boundsHold_append (ts ts' : List VarTransform) (y : Assignment) :
    BoundsHold (ts ++ ts') y ↔ BoundsHold ts y ∧ BoundsHold ts' (decode ts y) := by
  induction ts generalizing y with
  | nil => simp [BoundsHold]
  | cons t ts ih => simp only [List.cons_append, BoundsHold, ih, decode_cons]; grind

@[simp] theorem isMax_foldr_applyTransformToObjective (ts : List VarTransform)
    (obj : ObjectiveFunction) : isMax (ts.foldr applyTransformToObjective obj) = isMax obj := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [ih]

/-- **A list of transforms, constraints.** -/
theorem holds_transformConstraints (objs : List ObjectiveFunction) (cs : List PolyConstraint)
    (ts : List VarTransform) (hfresh : FreshFor objs cs ts) (y : Assignment) :
    (∀ c ∈ transformConstraints ts cs, c.Holds y)
      ↔ BoundsHold ts y ∧ ∀ c ∈ cs, c.Holds (decode ts y) := by
  induction ts generalizing y with
  | nil => simp [BoundsHold]
  | cons t ts ih =>
    rw [transformConstraints_cons, holds_applyTransformToConstraints t _ _ y hfresh.2,
      ih hfresh.1]
    simp only [BoundsHold, decode_cons]
    grind

/-- **A list of transforms, objective.** The objective at the decoded
assignment is the transformed objective at `y` plus a constant, the objective
at the decoded origin. -/
theorem value_decode (objs : List ObjectiveFunction) (cs : List PolyConstraint)
    (ts : List VarTransform) (hfresh : FreshFor objs cs ts) (obj : ObjectiveFunction)
    (hobj : obj ∈ objs) (y : Assignment) :
    obj.value (decode ts y)
      = (ts.foldr applyTransformToObjective obj).value y + obj.value (decode ts (fun _ => 0)) := by
  induction ts generalizing y with
  | nil =>
    simp only [decode_nil, List.foldr_nil, ObjectiveFunction.value, evalLinear_zero]
    grind
  | cons t ts ih =>
    have hmem : ts.foldr applyTransformToObjective obj ∈ transformObjectives ts objs :=
      List.mem_map.mpr ⟨obj, hobj, rfl⟩
    have h1 := value_decode_one t _ _ _ hmem hfresh.2 y
    rw [decode_cons, ih hfresh.1 (t.decode y), decode_cons, ih hfresh.1 (t.decode (fun _ => 0)),
      List.foldr_cons, h1]
    grind

/-! ## Part 3: the transforms of one variable -/

/-- One transform done on an assignment of the original problem: the new
variables get the values that decode to the old one. Only the existence proof
(`GenInv.encode`) uses it. -/
def VarTransform.encode : VarTransform → Assignment → Assignment
  | .addUpperBound _ _, x => x
  | .shift origVar shiftedVar shiftBy, x =>
    fun var => if var = shiftedVar then x origVar - shiftBy else x var
  | .split origVar posVar negVar, x =>
    fun var =>
      if var = posVar then (if 0 ≤ x origVar then x origVar else 0)
      else if var = negVar then (if 0 ≤ x origVar then 0 else -(x origVar))
      else x var
  | .fix _ _, x => x

/-- All transforms done on an assignment. The order does not matter for the
lists `preprocess` builds; this one makes the induction go through. -/
def encode (transforms : List VarTransform) (x : Assignment) : Assignment :=
  transforms.foldl (fun acc transform => transform.encode acc) x

@[simp] theorem encode_nil (x : Assignment) : encode [] x = x := rfl
@[simp] theorem encode_cons (t : VarTransform) (ts : List VarTransform) (x : Assignment) :
    encode (t :: ts) x = encode ts (t.encode x) := rfl

/-- The shapes of `getTransform nf v d`: the transforms of the variable `v`
with domain `d`, and the number of fresh variables they use, starting at `nf`.
The side conditions `l ≠ u`, `l ≠ 0` of the code are not recorded: no proof
needs them. -/
inductive Block (nf v : Var) (d : VarDomain) : List VarTransform → Nat → Prop
  | fix (l : SimplexNum) : d.lowerBound = some l → d.upperBound = some l →
      Block nf v d [.fix v l] 0
  | upper (u : SimplexNum) : d.lowerBound = some 0 → d.upperBound = some u →
      Block nf v d [.addUpperBound v u] 0
  | shiftUpper (l u : SimplexNum) : d.lowerBound = some l → d.upperBound = some u →
      Block nf v d [.shift v nf l, .addUpperBound v u] 1
  | none : d.lowerBound = some 0 → d.upperBound = none → Block nf v d [] 0
  | shift (l : SimplexNum) : d.lowerBound = some l → d.upperBound = none →
      Block nf v d [.shift v nf l] 1
  | splitUpper (u : SimplexNum) : d.lowerBound = none → d.upperBound = some u →
      Block nf v d [.split v nf (nf + 1), .addUpperBound v u] 2
  | split : d.lowerBound = none → d.upperBound = none →
      Block nf v d [.split v nf (nf + 1)] 2

theorem block_getTransform (nf v : Var) (d : VarDomain) :
    Block nf v d (getTransform nf v d).1 (getTransform nf v d).2 := by
  obtain ⟨lo, hi⟩ := d
  cases lo with
  | none =>
    cases hi with
    | none => exact .split rfl rfl
    | some u => exact .splitUpper u rfl rfl
  | some l =>
    cases hi with
    | none =>
      by_cases hl : l = 0
      · subst hl
        simpa [getTransform, getTransform.boundTransforms] using Block.none rfl rfl
      · simpa [getTransform, getTransform.boundTransforms, hl] using Block.shift l rfl rfl
    | some u =>
      by_cases hlu : l = u
      · subst hlu
        simpa [getTransform] using Block.fix l rfl rfl
      · by_cases hl : l = 0
        · subst hl
          simpa [getTransform, getTransform.boundTransforms, hlu] using Block.upper u rfl rfl
        · simpa [getTransform, getTransform.boundTransforms, hlu, hl] using
            Block.shiftUpper l u rfl rfl

section Block

variable {nf v : Var} {d : VarDomain} {T : List VarTransform} {off : Nat}

/-- A block changes the decoded assignment at its own variable only. -/
theorem Block.decode_of_ne (h : Block nf v d T off) (y : Assignment) {w : Var} (hw : w ≠ v) :
    decode T y w = y w := by
  cases h <;> simp [VarTransform.decode, hw]

/-- A block changes which variables below `nf` are mentioned at its own variable only. -/
theorem Block.mentions_iff (h : Block nf v d T off) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) {w : Var} (hw : w ≠ v) (hlt : w < nf) :
    Mentions (transformObjectives T objs) (transformConstraints T cs) w ↔ Mentions objs cs w := by
  have h1 : w ≠ nf := Nat.ne_of_lt hlt
  have h2 : w ≠ nf + 1 := by grind
  cases h <;> simp [mentions_cons, hw, h1, h2]

/-- After a block every mentioned variable is below the next fresh id. -/
theorem Block.mentions_lt (h : Block nf v d T off) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (hlt : ∀ w, Mentions objs cs w → w < nf) (hv : v < nf) {w : Var}
    (hw : Mentions (transformObjectives T objs) (transformConstraints T cs) w) : w < nf + off := by
  cases h <;> simp [mentions_cons] at hw <;> grind

/-- If the block's variable is still mentioned after the block, it was not
substituted, and its lower bound is 0. -/
theorem Block.lowerBound_of_mentions (h : Block nf v d T off) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (hv : v < nf)
    (hm : Mentions (transformObjectives T objs) (transformConstraints T cs) v) :
    d.lowerBound = some 0 := by
  cases h <;> simp [mentions_cons] at hm <;> first | assumption | grind

/-- A block is fresh for a problem that mentions only variables below `nf`. -/
theorem Block.freshFor (h : Block nf v d T off) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (hlt : ∀ w, Mentions objs cs w → w < nf) (hv : v < nf) :
    FreshFor objs cs T := by
  have h0 : ¬ Mentions objs cs nf := fun hm => Nat.lt_irrefl _ (hlt _ hm)
  have h1 : ¬ Mentions objs cs (nf + 1) := fun hm => by have := hlt _ hm; grind
  have h2 : nf ≠ v := (Nat.ne_of_lt hv).symm
  have h3 : nf + 1 ≠ v := by grind
  cases h <;> simp [FreshFor, VarTransform.Fresh, mentions_cons, h0, h1, h2, h3]

/-- **Decoding a block lands in the domain.** -/
theorem Block.contains_decode (h : Block nf v d T off) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (hv : Mentions objs cs v) (y : Assignment)
    (hb : BoundsHold T y)
    (hnn : ∀ w, Mentions (transformObjectives T objs) (transformConstraints T cs) w →
      (w = v ∨ nf ≤ w) → 0 ≤ y w) :
    d.Contains (decode T y v) := by
  cases h with
  | fix l hl hu => simp [VarDomain.Contains, VarTransform.decode, hl, hu]
  | upper u hl hu =>
    have h0 := hnn v (by simp [mentions_cons]) (Or.inl rfl)
    simp [BoundsHold, VarTransform.BoundHolds] at hb
    simp [VarDomain.Contains, VarTransform.decode, hl, hu, h0, hb]
  | shiftUpper l u hl hu =>
    have h0 := hnn nf (by simp [mentions_cons]) (Or.inr (Nat.le_refl _))
    simp [BoundsHold, VarTransform.BoundHolds, VarTransform.decode] at hb
    simp [VarDomain.Contains, VarTransform.decode, hl, hu, hb]
    grind
  | none hl hu =>
    have h0 := hnn v (by simpa using hv) (Or.inl rfl)
    simp [VarDomain.Contains, hl, hu, h0]
  | shift l hl hu =>
    have h0 := hnn nf (by simp [mentions_cons, hv]) (Or.inr (Nat.le_refl _))
    simp [VarDomain.Contains, VarTransform.decode, hl, hu]
    grind
  | splitUpper u hl hu =>
    simp [BoundsHold, VarTransform.BoundHolds, VarTransform.decode] at hb
    simp [VarDomain.Contains, VarTransform.decode, hl, hu, hb]
  | split hl hu => simp [VarDomain.Contains, hl, hu]

/-- Encoding a block writes only the block's fresh variables. -/
theorem Block.encode_of_not_fresh (h : Block nf v d T off) (x : Assignment) {w : Var}
    (hw : w < nf ∨ nf + off ≤ w) : encode T x w = x w := by
  cases h <;> simp [VarTransform.encode] <;> grind

/-- Encoding a block gives its fresh variables non-negative values. -/
theorem Block.encode_nonneg (h : Block nf v d T off) (x : Assignment) (hx : d.Contains (x v))
    {w : Var} (h1 : nf ≤ w) (h2 : w < nf + off) : 0 ≤ encode T x w := by
  cases h <;> simp [VarTransform.encode, VarDomain.Contains] at * <;> grind

/-- **Decoding undoes encoding.** An assignment that carries the encoded values
on the block's fresh variables decodes to itself, and satisfies the block's
bound row. -/
theorem Block.decode_of_encode (h : Block nf v d T off) (x : Assignment) (hx : d.Contains (x v))
    (hv : v < nf) (y : Assignment) (hyv : y v = x v)
    (hy : ∀ w, nf ≤ w → w < nf + off → y w = encode T x w) :
    decode T y = y ∧ BoundsHold T y := by
  have hne : v ≠ nf := Nat.ne_of_lt hv
  have hne' : v ≠ nf + 1 := by grind
  cases h with
  | fix l hl hu =>
    simp [VarDomain.Contains, hl, hu] at hx
    refine ⟨?_, by simp [BoundsHold, VarTransform.BoundHolds]⟩
    funext w
    simp [VarTransform.decode]
    grind
  | upper u hl hu =>
    simp [VarDomain.Contains, hl, hu] at hx
    simp [BoundsHold, VarTransform.BoundHolds, VarTransform.decode, hyv, hx]
  | shiftUpper l u hl hu =>
    simp [VarDomain.Contains, hl, hu] at hx
    have h0 := hy nf (Nat.le_refl _) (by grind)
    simp [VarTransform.encode] at h0
    refine ⟨?_, ?_⟩
    · funext w
      simp [VarTransform.decode]
      grind
    · simp [BoundsHold, VarTransform.BoundHolds, VarTransform.decode]
      grind
  | none hl hu => simp [BoundsHold]
  | shift l hl hu =>
    have h0 := hy nf (Nat.le_refl _) (by grind)
    simp [VarTransform.encode] at h0
    refine ⟨?_, by simp [BoundsHold, VarTransform.BoundHolds]⟩
    funext w
    simp [VarTransform.decode]
    grind
  | splitUpper u hl hu =>
    simp [VarDomain.Contains, hl, hu] at hx
    have h0 := hy nf (Nat.le_refl _) (by grind)
    have h1 := hy (nf + 1) (by grind) (by grind)
    simp [VarTransform.encode] at h0 h1
    refine ⟨?_, ?_⟩
    · funext w
      simp [VarTransform.decode]
      grind
    · simp [BoundsHold, VarTransform.BoundHolds, VarTransform.decode]
      grind
  | split hl hu =>
    have h0 := hy nf (Nat.le_refl _) (by grind)
    have h1 := hy (nf + 1) (by grind) (by grind)
    simp [VarTransform.encode] at h0 h1
    refine ⟨?_, by simp [BoundsHold, VarTransform.BoundHolds]⟩
    funext w
    simp [VarTransform.decode]
    grind

/-- **A block on a result map.** Below `nf`, what `unapplyTransformsToVarMap`
does to a map is what `decode` does to an assignment that agrees with the map
below `nf + off`. -/
theorem Block.assignmentOf_unapply (h : Block nf v d T off) (m : VarLitMap)
    (a : Assignment) (hma : ∀ u, u < nf + off → assignmentOf m u = a u) {u : Var} (hu : u < nf) :
    assignmentOf (unapplyTransformsToVarMap T m) u = decode T a u := by
  have h0 := hma u (by grind)
  have hne : nf ≠ u := (Nat.ne_of_lt hu).symm
  have hne' : nf + 1 ≠ u := by grind
  cases h with
  | fix l hl hu' =>
    simp [unapplyTransformsToVarMap, unapplyTransformToVarMap, VarTransform.decode, h0]
    grind
  | upper u' hl hu' =>
    simp [unapplyTransformsToVarMap, unapplyTransformToVarMap, VarTransform.decode, h0]
  | shiftUpper l u' hl hu' =>
    have h1 := hma nf (by grind)
    simp [unapplyTransformsToVarMap, unapplyTransformToVarMap, VarTransform.decode,
      getD_zero_eq_assignmentOf, h0, h1, hne]
    grind
  | none hl hu' => simp [unapplyTransformsToVarMap, h0]
  | shift l hl hu' =>
    have h1 := hma nf (by grind)
    simp [unapplyTransformsToVarMap, unapplyTransformToVarMap, VarTransform.decode,
      getD_zero_eq_assignmentOf, h0, h1, hne]
    grind
  | splitUpper u' hl hu' =>
    have h1 := hma nf (by grind)
    have h2 := hma (nf + 1) (by grind)
    simp [unapplyTransformsToVarMap, unapplyTransformToVarMap, VarTransform.decode,
      getD_zero_eq_assignmentOf, h0, h1, h2, hne, hne']
    grind
  | split hl hu' =>
    have h1 := hma nf (by grind)
    have h2 := hma (nf + 1) (by grind)
    simp [unapplyTransformsToVarMap, unapplyTransformToVarMap, VarTransform.decode,
      getD_zero_eq_assignmentOf, h0, h1, h2, hne, hne']
    grind

end Block

/-! ## Part 4: the fold of `preprocess` over the variables -/

/-- What holds after `preprocess` has generated the transforms `ts` for the
variables `vs`, with `nf` the next fresh id and `b0` the first one. -/
structure GenInv (dm : TreeMap Var VarDomain) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (b0 : Var) (vs : List Var) (ts : List VarTransform) (nf : Var) :
    Prop where
  /-- Fresh ids only go up. -/
  le : b0 ≤ nf
  /-- Every variable of the transformed problem is below the next fresh id. -/
  mentions_lt : ∀ w, Mentions (transformObjectives ts objs) (transformConstraints ts cs) w → w < nf
  /-- A variable that has not been handled yet is mentioned as before. -/
  mentions_iff : ∀ w, w ∉ vs → w < b0 →
    (Mentions (transformObjectives ts objs) (transformConstraints ts cs) w ↔ Mentions objs cs w)
  /-- A handled variable that is still mentioned was not substituted: its lower
  bound is 0. -/
  lowerBound_of_mentions : ∀ v ∈ vs,
    Mentions (transformObjectives ts objs) (transformConstraints ts cs) v →
    (dm.getD v unbounded).lowerBound = some 0
  /-- Each transform's new variables are new to the problem it is applied to. -/
  fresh : FreshFor objs cs ts
  /-- Decoding changes the handled variables only. -/
  decode_of_not_mem : ∀ (y : Assignment) (w : Var), w ∉ vs → decode ts y w = y w
  /-- Decoding lands in the domain of every handled variable. -/
  contains : ∀ y : Assignment, BoundsHold ts y →
    (∀ w, Mentions (transformObjectives ts objs) (transformConstraints ts cs) w →
      (w ∈ vs ∨ b0 ≤ w) → 0 ≤ y w) →
    ∀ v ∈ vs, (dm.getD v unbounded).Contains (decode ts y v)
  /-- Every assignment that respects the domains of the handled variables is
  the decoding of a suitable assignment of the transformed problem. -/
  exists_decode_eq : ∀ x : Assignment, (∀ v ∈ vs, (dm.getD v unbounded).Contains (x v)) →
    ∃ y : Assignment, BoundsHold ts y ∧
      (∀ w, Mentions (transformObjectives ts objs) (transformConstraints ts cs) w →
        (w ∈ vs ∨ b0 ≤ w) → 0 ≤ y w) ∧
      (∀ w, w < b0 → decode ts y w = x w) ∧
      (∀ w, w < b0 ∨ nf ≤ w → y w = x w)
  /-- On the original ids, unapplying the transforms to a result map is decoding. -/
  unapply : ∀ (m : VarLitMap) (a : Assignment), (∀ u, u < nf → assignmentOf m u = a u) →
    ∀ w, w < b0 → assignmentOf (unapplyTransformsToVarMap ts m) w = decode ts a w

theorem unapplyTransformsToVarMap_append (ts ts' : List VarTransform) (m : VarLitMap) :
    unapplyTransformsToVarMap (ts ++ ts') m
      = unapplyTransformsToVarMap ts' (unapplyTransformsToVarMap ts m) := by
  simp [unapplyTransformsToVarMap, List.foldl_append]

theorem genInv_nil (dm : TreeMap Var VarDomain) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (b0 : Var) (hb0 : ∀ w, Mentions objs cs w → w < b0) :
    GenInv dm objs cs b0 [] [] b0 where
  le := Nat.le_refl _
  mentions_lt := by simpa using hb0
  mentions_iff := by simp
  lowerBound_of_mentions := by simp
  fresh := trivial
  decode_of_not_mem := by simp
  contains := by simp
  exists_decode_eq := fun x _ =>
    ⟨x, trivial, fun w hw hor => by
      simp at hor hw
      exact absurd (hb0 w hw) (Nat.not_lt.mpr hor), by simp, by simp⟩
  unapply := fun m a h w hw => by simpa [unapplyTransformsToVarMap] using h w hw

/-- **The step.** Handling one more variable keeps the invariant. -/
theorem GenInv.step {dm : TreeMap Var VarDomain} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {b0 : Var} {vs : List Var} {ts : List VarTransform} {nf : Var}
    (inv : GenInv dm objs cs b0 vs ts nf) (hb0 : ∀ w, Mentions objs cs w → w < b0)
    (hvs : ∀ u ∈ vs, Mentions objs cs u) {v : Var} (hv : Mentions objs cs v) (hnot : v ∉ vs)
    {T : List VarTransform} {off : Nat} (hT : Block nf v (dm.getD v unbounded) T off) :
    GenInv dm objs cs b0 (v :: vs) (T ++ ts) (nf + off) := by
  have hvb : v < b0 := hb0 v hv
  have hvnf : v < nf := Nat.lt_of_lt_of_le hvb inv.le
  have hPv : Mentions (transformObjectives ts objs) (transformConstraints ts cs) v :=
    (inv.mentions_iff v hnot hvb).mpr hv
  refine
    { le := Nat.le_trans inv.le (Nat.le_add_right _ _)
      mentions_lt := ?_
      mentions_iff := ?_
      lowerBound_of_mentions := ?_
      fresh := ?_
      decode_of_not_mem := ?_
      contains := ?_
      exists_decode_eq := ?_
      unapply := ?_ }
  · intro w hw
    rw [transformObjectives_append, transformConstraints_append] at hw
    exact hT.mentions_lt _ _ inv.mentions_lt hvnf hw
  · intro w hw hwb
    have hne : w ≠ v := fun e => hw (e ▸ List.mem_cons_self)
    have hw' : w ∉ vs := fun h => hw (List.mem_cons_of_mem _ h)
    rw [transformObjectives_append, transformConstraints_append,
      hT.mentions_iff _ _ hne (Nat.lt_of_lt_of_le hwb inv.le)]
    exact inv.mentions_iff w hw' hwb
  · intro u hu hm
    rw [transformObjectives_append, transformConstraints_append] at hm
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hT.lowerBound_of_mentions _ _ hvnf hm
    · have hne : u ≠ v := fun e => hnot (e ▸ hu)
      have hlt : u < nf := Nat.lt_of_lt_of_le (hb0 u (hvs u hu)) inv.le
      exact inv.lowerBound_of_mentions u hu ((hT.mentions_iff _ _ hne hlt).mp hm)
  · exact (freshFor_append objs cs T ts).mpr
      ⟨inv.fresh, hT.freshFor _ _ inv.mentions_lt hvnf⟩
  · intro y w hw
    have hne : w ≠ v := fun e => hw (e ▸ List.mem_cons_self)
    have hw' : w ∉ vs := fun h => hw (List.mem_cons_of_mem _ h)
    rw [decode_append, inv.decode_of_not_mem _ w hw', hT.decode_of_ne y hne]
  · intro y hb hnn u hu
    rw [boundsHold_append] at hb
    rw [transformObjectives_append, transformConstraints_append] at hnn
    rw [decode_append]
    rcases List.mem_cons.mp hu with rfl | hu
    · rw [inv.decode_of_not_mem _ u hnot]
      refine hT.contains_decode _ _ hPv y hb.1 ?_
      rintro w hw (rfl | hle)
      · exact hnn w hw (Or.inl List.mem_cons_self)
      · exact hnn w hw (Or.inr (Nat.le_trans inv.le hle))
    · refine inv.contains (decode T y) hb.2 ?_ u hu
      intro w hw hor
      have hne : w ≠ v := by
        rintro rfl
        rcases hor with h | h
        · exact hnot h
        · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hvb h)
      rw [hT.decode_of_ne y hne]
      refine hnn w ((hT.mentions_iff _ _ hne (inv.mentions_lt w hw)).mpr hw) ?_
      rcases hor with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr h
  · intro x hx
    have hxv := hx v List.mem_cons_self
    have hx' : ∀ u ∈ vs, (dm.getD u unbounded).Contains (encode T x u) := by
      intro u hu
      rw [hT.encode_of_not_fresh x (Or.inl (Nat.lt_of_lt_of_le (hb0 u (hvs u hu)) inv.le))]
      exact hx u (List.mem_cons_of_mem _ hu)
    obtain ⟨y, hyb, hynn, hyd, hye⟩ := inv.exists_decode_eq (encode T x) hx'
    have hyv : y v = x v := by
      rw [hye v (Or.inl hvb), hT.encode_of_not_fresh x (Or.inl hvnf)]
    obtain ⟨hdec, hbT⟩ := hT.decode_of_encode x hxv hvnf y hyv
      (fun w h1 _ => hye w (Or.inr h1))
    refine ⟨y, ?_, ?_, ?_, ?_⟩
    · rw [boundsHold_append, hdec]
      exact ⟨hbT, hyb⟩
    · intro w hw hor
      rw [transformObjectives_append, transformConstraints_append] at hw
      by_cases hwv : w = v
      · subst hwv
        have hl := hT.lowerBound_of_mentions _ _ hvnf hw
        rw [hyv]
        exact hxv.1 0 hl
      · by_cases hlt : w < nf
        · refine hynn w ((hT.mentions_iff _ _ hwv hlt).mp hw) ?_
          rcases hor with h | h
          · rcases List.mem_cons.mp h with h | h
            · exact absurd h hwv
            · exact Or.inl h
          · exact Or.inr h
        · have hge : nf ≤ w := Nat.le_of_not_lt hlt
          rw [hye w (Or.inr hge)]
          exact hT.encode_nonneg x hxv hge (hT.mentions_lt _ _ inv.mentions_lt hvnf hw)
    · intro w hw
      rw [decode_append, hdec, hyd w hw,
        hT.encode_of_not_fresh x (Or.inl (Nat.lt_of_lt_of_le hw inv.le))]
    · intro w hw
      have h1 : w < b0 ∨ nf ≤ w := by
        rcases hw with h | h
        · exact Or.inl h
        · exact Or.inr (Nat.le_trans (Nat.le_add_right _ _) h)
      have h2 : w < nf ∨ nf + off ≤ w := by
        rcases hw with h | h
        · exact Or.inl (Nat.lt_of_lt_of_le h inv.le)
        · exact Or.inr h
      rw [hye w h1, hT.encode_of_not_fresh x h2]
  · intro m a hma w hw
    rw [unapplyTransformsToVarMap_append, decode_append]
    exact inv.unapply _ _ (fun u hu => hT.assignmentOf_unapply m a hma hu) w hw

/-- The state of the fold of `preprocess` after the variables `vs`. -/
theorem foldr_generateTransform_cons (dm : TreeMap Var VarDomain) (b0 v : Var) (vs : List Var) :
    (v :: vs).foldr (generateTransform dm) ([], b0)
      = ((getTransform (vs.foldr (generateTransform dm) ([], b0)).2 v (dm.getD v unbounded)).1
            ++ (vs.foldr (generateTransform dm) ([], b0)).1,
          (vs.foldr (generateTransform dm) ([], b0)).2
            + (getTransform (vs.foldr (generateTransform dm) ([], b0)).2 v
                (dm.getD v unbounded)).2) := rfl

/-- **The invariant holds for the transforms `preprocess` generates**, for any
list of distinct mentioned variables and any first fresh id above every
mentioned variable. -/
theorem genInv_foldr (dm : TreeMap Var VarDomain) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (b0 : Var) (hb0 : ∀ w, Mentions objs cs w → w < b0)
    (vs : List Var) (hnodup : vs.Nodup) (hvs : ∀ u ∈ vs, Mentions objs cs u) :
    GenInv dm objs cs b0 vs (vs.foldr (generateTransform dm) ([], b0)).1
      (vs.foldr (generateTransform dm) ([], b0)).2 := by
  induction vs with
  | nil => exact genInv_nil dm objs cs b0 hb0
  | cons v vs ih =>
    rw [List.nodup_cons] at hnodup
    have ih' := ih hnodup.2 (fun u hu => hvs u (List.mem_cons_of_mem _ hu))
    rw [foldr_generateTransform_cons]
    exact ih'.step hb0 (fun u hu => hvs u (List.mem_cons_of_mem _ hu)) (hvs v List.mem_cons_self)
      hnodup.1 (block_getTransform _ v _)

/-! ## Part 5: `preprocess` and `postprocess` -/

/-- `collectAllVars` collects exactly the mentioned variables. -/
theorem mem_collectAllVars (objs : List ObjectiveFunction) (cs : List PolyConstraint) (v : Var) :
    v ∈ collectAllVars objs cs ↔ Mentions objs cs v := by
  simp [collectAllVars, Mentions]

/-- Every element of a set of variables is below `max? + 1`, the first fresh id
of `preprocess`. -/
theorem lt_max?_getD_succ (s : TreeSet Var) {w : Var} (hw : w ∈ s) : w < s.max?.getD 0 + 1 := by
  cases h : s.max? with
  | none =>
    exact absurd hw (TreeSet.isEmpty_iff_forall_not_mem.mp (TreeSet.max?_eq_none_iff.mp h) w)
  | some km =>
    have hle := (TreeSet.max?_eq_some_iff_mem_and_forall.mp h).2 w hw
    have : w ≤ km := Nat.isLE_compare.mp hle
    simp only [Option.getD_some]
    exact Nat.lt_succ_of_le this

theorem nodup_toList_treeSet (s : TreeSet Var) : s.toList.Nodup :=
  List.nodup_iff_pairwise_ne.mpr
    (TreeSet.distinct_toList.imp (fun hab e => hab (compare_eq_iff_eq.mpr e)))

/-- The three results of `preprocess`, for any set of variables: the transforms
generated by the fold, and the objectives and constraints after them. -/
theorem preprocess_eq {allVars : TreeSet Var} {objs : List ObjectiveFunction} {dm : VarDomainMap}
    {cs : List PolyConstraint} {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint}
    {ts : List VarTransform} (h : preprocess allVars objs dm cs = (tObjs, tCs, ts)) :
    tObjs = transformObjectives ts objs ∧ tCs = transformConstraints ts cs ∧
      ts = (allVars.toList.foldr (generateTransform dm.unVarDomainMap)
        ([], allVars.max?.getD 0 + 1)).1 := by
  have hpre : preprocess allVars objs dm cs
      = (transformObjectives
            (allVars.toList.foldr (generateTransform dm.unVarDomainMap)
              ([], allVars.max?.getD 0 + 1)).1 objs,
          transformConstraints
            (allVars.toList.foldr (generateTransform dm.unVarDomainMap)
              ([], allVars.max?.getD 0 + 1)).1 cs,
          (allVars.toList.foldr (generateTransform dm.unVarDomainMap)
              ([], allVars.max?.getD 0 + 1)).1) := rfl
  rw [hpre] at h
  cases h
  exact ⟨rfl, rfl, rfl⟩

/-- `preprocess` on the variables of the problem: its three results, and the
invariant of its fold. -/
theorem genInv_preprocess (dm : VarDomainMap) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint}
    {ts : List VarTransform}
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts)) :
    tObjs = transformObjectives ts objs ∧ tCs = transformConstraints ts cs ∧
      ∃ nf, GenInv dm.unVarDomainMap objs cs ((collectAllVars objs cs).max?.getD 0 + 1)
        (collectAllVars objs cs).toList ts nf := by
  obtain ⟨rfl, rfl, rfl⟩ := preprocess_eq h
  exact ⟨rfl, rfl, _, genInv_foldr dm.unVarDomainMap objs cs
    ((collectAllVars objs cs).max?.getD 0 + 1)
    (fun w hw => lt_max?_getD_succ _ ((mem_collectAllVars objs cs w).mpr hw))
    (collectAllVars objs cs).toList (nodup_toList_treeSet _)
    (fun u hu => (mem_collectAllVars objs cs u).mp (TreeSet.mem_toList.mp hu))⟩

section Main

variable {dm : VarDomainMap} {objs : List ObjectiveFunction} {cs : List PolyConstraint}
  {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint} {ts : List VarTransform}

/-- **Decode.** A feasible point of the transformed problem decodes to a
feasible point of the caller's problem. -/
theorem feasible_decode (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {y : Assignment} (hy : FeasibleNonneg tObjs tCs y) : Feasible dm objs cs (decode ts y) := by
  obtain ⟨rfl, rfl, nf, inv⟩ := genInv_preprocess dm objs cs h
  obtain ⟨hb, hcs⟩ := (holds_transformConstraints objs cs ts inv.fresh y).mp hy.1
  refine ⟨hcs, fun var hvar => ?_⟩
  exact inv.contains y hb (fun w hw _ => hy.2 w hw) var
    (TreeSet.mem_toList.mpr ((mem_collectAllVars objs cs var).mpr hvar))

/-- **The objectives.** An original objective at the decoded point is the
transformed objective at the point, plus a constant: the original objective at
the decoded origin. -/
theorem value_decode_preprocess
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj : ObjectiveFunction} (hobj : obj ∈ objs) (y : Assignment) :
    obj.value (decode ts y)
      = (ts.foldr applyTransformToObjective obj).value y + obj.value (decode ts (fun _ => 0)) := by
  obtain ⟨rfl, rfl, nf, inv⟩ := genInv_preprocess dm objs cs h
  exact value_decode objs cs ts inv.fresh obj hobj y

/-- **Encode.** Every feasible point of the caller's problem is, on the
mentioned variables, the decoding of a feasible point of the transformed
problem. -/
theorem exists_feasibleNonneg_decode_eq
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {x : Assignment} (hx : Feasible dm objs cs x) :
    ∃ y, FeasibleNonneg tObjs tCs y ∧ ∀ var, Mentions objs cs var → decode ts y var = x var := by
  obtain ⟨rfl, rfl, nf, inv⟩ := genInv_preprocess dm objs cs h
  have hmem : ∀ var, Mentions objs cs var → var ∈ (collectAllVars objs cs).toList :=
    fun var hvar => TreeSet.mem_toList.mpr ((mem_collectAllVars objs cs var).mpr hvar)
  have hlt : ∀ var, Mentions objs cs var → var < (collectAllVars objs cs).max?.getD 0 + 1 :=
    fun var hvar => lt_max?_getD_succ _ ((mem_collectAllVars objs cs var).mpr hvar)
  obtain ⟨y, hb, hnn, hd, _⟩ := inv.exists_decode_eq x (fun v hv =>
    hx.2 v ((mem_collectAllVars objs cs v).mp (TreeSet.mem_toList.mp hv)))
  refine ⟨y, ⟨?_, ?_⟩, fun var hvar => hd var (hlt var hvar)⟩
  · refine (holds_transformConstraints objs cs ts inv.fresh y).mpr ⟨hb, fun c hc => ?_⟩
    exact (holds_congr c x (decode ts y)
      (fun var hvar => (hd var (hlt var (Or.inr ⟨c, hc, hvar⟩))).symm)).mp (hx.1 c hc)
  · intro w hw
    by_cases hwb : w < (collectAllVars objs cs).max?.getD 0 + 1
    · by_cases hwm : w ∈ (collectAllVars objs cs).toList
      · exact hnn w hw (Or.inl hwm)
      · exact absurd (hmem w ((inv.mentions_iff w hwm hwb).mp hw)) hwm
    · exact hnn w hw (Or.inr (Nat.le_of_not_lt hwb))

/-- **The map level.** On every mentioned variable, the map
`unapplyTransformsToVarMap` computes stands for the decoded assignment. -/
theorem assignmentOf_unapplyTransformsToVarMap
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    (m : VarLitMap) {var : Var} (hvar : Mentions objs cs var) :
    assignmentOf (unapplyTransformsToVarMap ts m) var = decode ts (assignmentOf m) var := by
  obtain ⟨rfl, rfl, nf, inv⟩ := genInv_preprocess dm objs cs h
  exact inv.unapply m (assignmentOf m) (fun _ _ => rfl) var
    (lt_max?_getD_succ _ ((mem_collectAllVars objs cs var).mpr hvar))

/-- **Freshness, for the phases.** A variable of the transformed problem is a
variable of the caller's problem or an id above all of them. -/
theorem mentions_of_mentions_preprocess
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {w : Var} (hw : Mentions tObjs tCs w) :
    Mentions objs cs w ∨ (collectAllVars objs cs).max?.getD 0 < w := by
  obtain ⟨rfl, rfl, nf, inv⟩ := genInv_preprocess dm objs cs h
  by_cases hwb : w < (collectAllVars objs cs).max?.getD 0 + 1
  · by_cases hwm : w ∈ (collectAllVars objs cs).toList
    · exact Or.inl ((mem_collectAllVars objs cs w).mp (TreeSet.mem_toList.mp hwm))
    · exact Or.inl ((inv.mentions_iff w hwm hwb).mp hw)
  · exact Or.inr (by grind)

/-- **Not replaced.** A variable of the caller's problem that the transformed
problem still mentions was not substituted: its lower bound is 0. -/
theorem lowerBound_of_mentions_preprocess
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {w : Var} (hw : Mentions tObjs tCs w) (hw' : Mentions objs cs w) :
    (dm.domainOf w).lowerBound = some 0 := by
  obtain ⟨rfl, rfl, nf, inv⟩ := genInv_preprocess dm objs cs h
  exact inv.lowerBound_of_mentions w
    (TreeSet.mem_toList.mpr ((mem_collectAllVars objs cs w).mpr hw')) hw

end Main

/-! ### `Feasible` and the objective only look at the mentioned variables -/

theorem feasible_congr {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {x x' : Assignment}
    (hagree : ∀ var, Mentions objs cs var → x var = x' var) (hx : Feasible dm objs cs x) :
    Feasible dm objs cs x' :=
  ⟨fun c hc => (holds_congr c x x' (fun var hvar => hagree var (Or.inr ⟨c, hc, hvar⟩))).mp
      (hx.1 c hc),
    fun var hvar => hagree var hvar ▸ hx.2 var hvar⟩

theorem FeasibleNonneg.congr {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {y y' : Assignment} (hagree : ∀ var, Mentions objs cs var → y var = y' var)
    (hy : FeasibleNonneg objs cs y) : FeasibleNonneg objs cs y' :=
  ⟨fun c hc => (holds_congr c y y' (fun var hvar => hagree var (Or.inr ⟨c, hc, hvar⟩))).mp
      (hy.1 c hc),
    fun var hvar => hagree var hvar ▸ hy.2 var hvar⟩

theorem value_congr_of_mentions {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {x x' : Assignment} (hagree : ∀ var, Mentions objs cs var → x var = x' var)
    {obj : ObjectiveFunction} (hobj : obj ∈ objs) : obj.value x = obj.value x' :=
  evalLinear_congr_of_mem _ x x' (fun var hvar => hagree var (Or.inl ⟨obj, hobj, hvar⟩))

theorem isOptimal_congr {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {x x' : Assignment}
    (hagree : ∀ var, Mentions objs cs var → x var = x' var) {obj : ObjectiveFunction}
    (hobj : obj ∈ objs) (hx : IsOptimal dm objs cs obj x) : IsOptimal dm objs cs obj x' := by
  refine ⟨feasible_congr hagree hx.1, fun y hy => ?_⟩
  have := hx.2 y hy
  rw [noWorse_iff] at this ⊢
  rw [← value_congr_of_mentions hagree hobj]
  exact this

theorem mem_zip_map {α β : Type} (f : α → β) (l : List α) {a : α} {b : β}
    (h : (a, b) ∈ l.zip (l.map f)) : a ∈ l ∧ b = f a := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨List.mem_cons_self, rfl⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩

/-! ### Transport of the answers -/

section Transport

variable {dm : VarDomainMap} {objs : List ObjectiveFunction} {cs : List PolyConstraint}
  {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint} {ts : List VarTransform}

/-- The pairs `twoPhaseSimplex` optimises: an objective and its transform. -/
theorem of_mem_zip_preprocess
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj tObj : ObjectiveFunction} (hpair : (obj, tObj) ∈ objs.zip tObjs) :
    obj ∈ objs ∧ tObj = ts.foldr applyTransformToObjective obj := by
  obtain ⟨rfl, rfl, nf, inv⟩ := genInv_preprocess dm objs cs h
  exact mem_zip_map _ objs hpair

/-- **Infeasible.** -/
theorem not_feasible_of_preprocess
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    (hno : ∀ y, ¬ FeasibleNonneg tObjs tCs y) (x : Assignment) : ¬ Feasible dm objs cs x := by
  intro hx
  obtain ⟨y, hy, _⟩ := exists_feasibleNonneg_decode_eq h hx
  exact hno y hy

/-- **Optimal.** -/
theorem isOptimal_decode
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj tObj : ObjectiveFunction} (hpair : (obj, tObj) ∈ objs.zip tObjs) {y : Assignment}
    (hy : IsOptimalNonneg tObjs tCs tObj y) : IsOptimal dm objs cs obj (decode ts y) := by
  obtain ⟨hobj, rfl⟩ := of_mem_zip_preprocess h hpair
  refine ⟨feasible_decode h hy.1, fun x hx => ?_⟩
  obtain ⟨y', hy', hagree⟩ := exists_feasibleNonneg_decode_eq h hx
  have hbest := hy.2 y' hy'
  rw [noWorse_iff] at hbest ⊢
  rw [isMax_foldr_applyTransformToObjective] at hbest
  rw [← value_congr_of_mentions hagree hobj, value_decode_preprocess h hobj y,
    value_decode_preprocess h hobj y']
  split at hbest <;> simp only [*, ↓reduceIte] <;> grind

/-- **Unbounded.** -/
theorem isUnbounded_of_preprocess
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj tObj : ObjectiveFunction} (hpair : (obj, tObj) ∈ objs.zip tObjs)
    (hu : IsUnboundedNonneg tObjs tCs tObj) : IsUnbounded dm objs cs obj := by
  obtain ⟨hobj, rfl⟩ := of_mem_zip_preprocess h hpair
  intro bound
  by_cases hmax : isMax obj = true
  · obtain ⟨y, hy, hbeat⟩ := hu (bound - obj.value (decode ts (fun _ => 0)))
    refine ⟨decode ts y, feasible_decode h hy, ?_⟩
    rw [beats_iff] at hbeat ⊢
    rw [isMax_foldr_applyTransformToObjective] at hbeat
    rw [value_decode_preprocess h hobj y]
    simp only [hmax, ↓reduceIte] at hbeat ⊢
    grind
  · obtain ⟨y, hy, hbeat⟩ := hu (bound - obj.value (decode ts (fun _ => 0)))
    refine ⟨decode ts y, feasible_decode h hy, ?_⟩
    rw [beats_iff] at hbeat ⊢
    rw [isMax_foldr_applyTransformToObjective] at hbeat
    rw [value_decode_preprocess h hobj y]
    simp only [hmax] at hbeat ⊢
    grind

/-- **`postprocess`, optimal.** What `twoPhaseSimplex` reports for an optimal
point of the transformed problem is optimal for the caller's problem, and its
keys are mentioned variables. -/
theorem postprocess_optimal
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj tObj : ObjectiveFunction} (hpair : (obj, tObj) ∈ objs.zip tObjs) {m : VarLitMap}
    (hm : IsOptimalNonneg tObjs tCs tObj (assignmentOf m)) :
    ∃ m', postprocess (collectAllVars objs cs) ts (.optimal m) = .optimal m' ∧
      IsOptimal dm objs cs obj (assignmentOf m') ∧ ∀ var ∈ m', Mentions objs cs var := by
  refine ⟨restrictKeys (unapplyTransformsToVarMap ts m) (collectAllVars objs cs), rfl, ?_, ?_⟩
  · refine isOptimal_congr ?_ (of_mem_zip_preprocess h hpair).1 (isOptimal_decode h hpair hm)
    intro var hvar
    have hmem := (mem_collectAllVars objs cs var).mpr hvar
    rw [assignmentOf_restrictKeys, assignmentOf_unapplyTransformsToVarMap h m hvar]
    simp only [hmem, ↓reduceIte]
  · intro var hvar
    exact (mem_collectAllVars objs cs var).mp ((mem_restrictKeys _ _ var).mp hvar).2

/-- **`postprocess`, unbounded.** -/
theorem postprocess_unbounded (vars : TreeSet Var) (ts : List VarTransform) :
    postprocess vars ts .unbounded = .unbounded := rfl

end Transport

#print axioms feasible_decode
#print axioms value_decode_preprocess
#print axioms exists_feasibleNonneg_decode_eq
#print axioms assignmentOf_unapplyTransformsToVarMap
#print axioms mentions_of_mentions_preprocess
#print axioms lowerBound_of_mentions_preprocess
#print axioms feasible_iff_feasibleNonneg
#print axioms not_feasible_of_preprocess
#print axioms isOptimal_decode
#print axioms isUnbounded_of_preprocess
#print axioms postprocess_optimal

/-! ## Part 6: consumer check (not a deliverable)

Do the theorems above compose into `Sound (solve fuel)`, given what the phase
branches are expected to prove about the transformed problem? `PhaseSpec` is a
guess at the shape of those theorems, with the invariant of a phase-one
`FeasibleSystem` left abstract (`Good`). -/

structure PhaseSpec (Good : TreeSet Var → List PolyConstraint → FeasibleSystem → Prop) : Prop where
  none : ∀ fuel reserved cs, findFeasibleSolutionReserving fuel reserved cs = .ok none →
    ∀ y, ¬ FeasibleNonneg [] cs y
  some : ∀ fuel reserved cs fs, findFeasibleSolutionReserving fuel reserved cs = .ok (some fs) →
    Good reserved cs fs
  feasible : ∀ reserved cs fs (objs : List ObjectiveFunction), Good reserved cs fs →
    (∀ o ∈ objs, ∀ v ∈ o.objective, v ∈ reserved) → ∃ y, FeasibleNonneg objs cs y
  optimal : ∀ fuel reserved cs fs (objs : List ObjectiveFunction) obj m, Good reserved cs fs →
    (∀ o ∈ objs, ∀ v ∈ o.objective, v ∈ reserved) → obj ∈ objs →
    optimizeFeasibleSystem fuel obj fs = .ok (.optimal m) →
    IsOptimalNonneg objs cs obj (assignmentOf m)
  unbounded : ∀ fuel reserved cs fs (objs : List ObjectiveFunction) obj, Good reserved cs fs →
    (∀ o ∈ objs, ∀ v ∈ o.objective, v ∈ reserved) → obj ∈ objs →
    optimizeFeasibleSystem fuel obj fs = .ok .unbounded →
    IsUnboundedNonneg objs cs obj

/-- A successful run of `twoPhaseSimplex`, taken apart. -/
theorem twoPhaseSimplex_eq_ok {fuel : Nat} {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {result : SimplexResult}
    (h : twoPhaseSimplex fuel dm objs cs = .ok result) :
    ∃ tObjs tCs ts reserved,
      preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts) ∧
      (∀ o ∈ tObjs, ∀ v ∈ o.objective, v ∈ reserved) ∧
      ((findFeasibleSolutionReserving fuel reserved tCs = .ok none ∧ result = ⟨none, []⟩) ∨
        ∃ fs rs, findFeasibleSolutionReserving fuel reserved tCs = .ok (some fs) ∧
          optimizeAllObjectives fuel (collectAllVars objs cs) ts fs (objs.zip tObjs) = .ok rs ∧
          result = ⟨some fs, rs⟩) := by
  unfold twoPhaseSimplex at h
  dsimp only at h
  generalize hpre : preprocess (collectAllVars objs cs) objs dm cs = p at h
  obtain ⟨tObjs, tCs, ts⟩ := p
  dsimp only at h
  have hmem : ∀ (S : TreeSet Var) (o : ObjectiveFunction), o ∈ tObjs → ∀ v ∈ o.objective,
      v ∈ unions (tObjs.map (fun obj => keysSet obj.objective)) ∪ S := by
    intro S o ho v hv
    rw [TreeSet.mem_union_iff]
    left
    exact (mem_unions_map _ _ v).mpr ⟨o, ho, (mem_keysSet _ v).mpr hv⟩
  obtain ⟨mfs, hfs, hrest⟩ := bind_eq_ok.mp h
  cases mfs with
  | none =>
    exact ⟨tObjs, tCs, ts, _, rfl, hmem _, Or.inl ⟨hfs, (pure_eq_ok.mp hrest).symm⟩⟩
  | some fs =>
    obtain ⟨rs, hrs, hres⟩ := bind_eq_ok.mp hrest
    exact ⟨tObjs, tCs, ts, _, rfl, hmem _, Or.inr ⟨fs, rs, hfs, hrs, (pure_eq_ok.mp hres).symm⟩⟩

/-- One result of `optimizeAllObjectives`, traced back to its objective pair. -/
theorem optimizeOne_eq_ok {fuel : Nat} {vars : TreeSet Var} {ts : List VarTransform}
    {fs : FeasibleSystem} {pair : ObjectiveFunction × ObjectiveFunction} {r : ObjectiveResult}
    (h : optimizeAllObjectives.optimizeOne fuel vars ts fs pair = .ok r) :
    ∃ outcome, optimizeFeasibleSystem fuel pair.2 fs = .ok outcome ∧
      r = ⟨pair.1, postprocess vars ts outcome⟩ := by
  obtain ⟨obj, tObj⟩ := pair
  unfold optimizeAllObjectives.optimizeOne at h
  obtain ⟨outcome, ho, hr⟩ := bind_eq_ok.mp h
  exact ⟨outcome, ho, (pure_eq_ok.mp hr).symm⟩

/-- **The consumer check.** With phase theorems of the shape `PhaseSpec`, the
theorems of this file give `Sound`. -/
theorem sound_of_phaseSpec {Good : TreeSet Var → List PolyConstraint → FeasibleSystem → Prop}
    (hp : PhaseSpec Good) (fuel : Nat) : Sound (solve fuel) where
  infeasible := by
    intro dm objs cs result hs hnone
    obtain ⟨tObjs, tCs, ts, reserved, hpre, hres, hcase⟩ :=
      twoPhaseSimplex_eq_ok (solve_eq_some_iff.mp hs)
    rcases hcase with ⟨hfs, rfl⟩ | ⟨fs, rs, _, _, rfl⟩
    · exact not_feasible_of_preprocess hpre
        (fun y hy => hp.none fuel reserved tCs hfs y hy.of_objs)
    · cases hnone
  feasible := by
    intro dm objs cs result hs hsome
    obtain ⟨tObjs, tCs, ts, reserved, hpre, hres, hcase⟩ :=
      twoPhaseSimplex_eq_ok (solve_eq_some_iff.mp hs)
    rcases hcase with ⟨hfs, rfl⟩ | ⟨fs, rs, hfs, _, rfl⟩
    · cases hsome
    · obtain ⟨y, hy⟩ := hp.feasible reserved tCs fs tObjs (hp.some fuel reserved tCs fs hfs) hres
      exact ⟨_, feasible_decode hpre hy⟩
  objectives := by
    intro dm objs cs result hs hsome
    obtain ⟨tObjs, tCs, ts, reserved, hpre, hres, hcase⟩ :=
      twoPhaseSimplex_eq_ok (solve_eq_some_iff.mp hs)
    rcases hcase with ⟨hfs, rfl⟩ | ⟨fs, rs, hfs, hrs, rfl⟩
    · cases hsome
    · obtain ⟨rfl, -, -⟩ := preprocess_eq hpre
      unfold optimizeAllObjectives at hrs
      have := map_of_mapM_eq_ok (g := (·.objectiveFunction)) (g' := Prod.fst)
        (fun pair r hr => by
          obtain ⟨outcome, _, rfl⟩ := optimizeOne_eq_ok hr
          rfl) hrs
      rw [this]
      exact List.map_fst_zip (by simp [transformObjectives])
  optimal := by
    intro dm objs cs result hs r hr m' hm'
    obtain ⟨tObjs, tCs, ts, reserved, hpre, hres, hcase⟩ :=
      twoPhaseSimplex_eq_ok (solve_eq_some_iff.mp hs)
    rcases hcase with ⟨hfs, rfl⟩ | ⟨fs, rs, hfs, hrs, rfl⟩
    · cases hr
    · unfold optimizeAllObjectives at hrs
      obtain ⟨⟨obj, tObj⟩, hpair, hone⟩ := exists_of_mem_of_mapM_eq_ok hrs hr
      obtain ⟨outcome, hout, rfl⟩ := optimizeOne_eq_ok hone
      cases outcome with
      | unbounded => cases hm'
      | optimal m =>
        obtain ⟨m'', hpost, hopt, _⟩ := postprocess_optimal hpre hpair
          (hp.optimal fuel reserved tCs fs tObjs tObj m (hp.some fuel reserved tCs fs hfs) hres
            (List.of_mem_zip hpair).2 hout)
        have : m' = m'' := by
          have h1 : OptimisationOutcome.optimal m'' = .optimal m' := hpost.symm.trans hm'
          cases h1
          rfl
        subst this
        exact hopt
  keys := by
    intro dm objs cs result hs r hr m' hm'
    obtain ⟨tObjs, tCs, ts, reserved, hpre, hres, hcase⟩ :=
      twoPhaseSimplex_eq_ok (solve_eq_some_iff.mp hs)
    rcases hcase with ⟨hfs, rfl⟩ | ⟨fs, rs, hfs, hrs, rfl⟩
    · cases hr
    · unfold optimizeAllObjectives at hrs
      obtain ⟨⟨obj, tObj⟩, hpair, hone⟩ := exists_of_mem_of_mapM_eq_ok hrs hr
      obtain ⟨outcome, hout, rfl⟩ := optimizeOne_eq_ok hone
      cases outcome with
      | unbounded => cases hm'
      | optimal m =>
        obtain ⟨m'', hpost, _, hkeys⟩ := postprocess_optimal hpre hpair
          (hp.optimal fuel reserved tCs fs tObjs tObj m (hp.some fuel reserved tCs fs hfs) hres
            (List.of_mem_zip hpair).2 hout)
        have : m' = m'' := by
          have h1 : OptimisationOutcome.optimal m'' = .optimal m' := hpost.symm.trans hm'
          cases h1
          rfl
        subst this
        exact hkeys
  unbounded := by
    intro dm objs cs result hs r hr hunb
    obtain ⟨tObjs, tCs, ts, reserved, hpre, hres, hcase⟩ :=
      twoPhaseSimplex_eq_ok (solve_eq_some_iff.mp hs)
    rcases hcase with ⟨hfs, rfl⟩ | ⟨fs, rs, hfs, hrs, rfl⟩
    · cases hr
    · unfold optimizeAllObjectives at hrs
      obtain ⟨⟨obj, tObj⟩, hpair, hone⟩ := exists_of_mem_of_mapM_eq_ok hrs hr
      obtain ⟨outcome, hout, rfl⟩ := optimizeOne_eq_ok hone
      cases outcome with
      | optimal m => cases hunb
      | unbounded =>
        exact isUnbounded_of_preprocess hpre hpair
          (hp.unbounded fuel reserved tCs fs tObjs tObj (hp.some fuel reserved tCs fs hfs) hres
            (List.of_mem_zip hpair).2 hout)

#print axioms sound_of_phaseSpec


/-! ## Part 7 (reviewer): the bridge, and `Sound` from "non-negative everywhere" -/

section Bridge

variable {objs : List ObjectiveFunction} {cs : List PolyConstraint} {y : Assignment}

theorem FeasibleNonneg.exists_nonneg (h : FeasibleNonneg objs cs y) :
    ∃ y', (∀ var, 0 ≤ y' var) ∧ (∀ c ∈ cs, c.Holds y') ∧
      ∀ var, Mentions objs cs var → y' var = y var := by
  classical
  refine ⟨fun var => if Mentions objs cs var then y var else 0, fun var => ?_, fun c hc => ?_,
    fun var hvar => ite_eq_left hvar⟩
  · show 0 ≤ if Mentions objs cs var then y var else 0
    by_cases hvar : Mentions objs cs var
    · rw [ite_eq_left hvar]
      exact h.2 var hvar
    · rw [ite_eq_right hvar]
      exact Rat.le_refl
  · exact (holds_congr c y _
      (fun var hvar => (ite_eq_left (Or.inr ⟨c, hc, hvar⟩)).symm)).mp (h.1 c hc)

theorem feasibleNonneg_of_nonneg_of_ne {z : Var} (hz : ¬ Mentions objs cs z)
    (hcs : ∀ c ∈ cs, c.Holds y) (h0 : ∀ var, var ≠ z → 0 ≤ y var) : FeasibleNonneg objs cs y :=
  ⟨hcs, fun var hvar => h0 var (fun e => hz (e ▸ hvar))⟩

theorem isOptimalNonneg_of_forall_nonneg {obj : ObjectiveFunction} (hobj : obj ∈ objs)
    (hy : FeasibleNonneg objs cs y)
    (hbest : ∀ y' : Assignment, (∀ var, 0 ≤ y' var) → (∀ c ∈ cs, c.Holds y') → obj.NoWorse y y') :
    IsOptimalNonneg objs cs obj y := by
  refine ⟨hy, fun y'' hy'' => ?_⟩
  obtain ⟨y', h0, hcs, hagree⟩ := hy''.exists_nonneg
  have h := hbest y' h0 hcs
  rw [noWorse_iff] at h ⊢
  rw [← value_congr_of_mentions hagree hobj]
  exact h

theorem isUnboundedNonneg_of_forall_exists_nonneg {obj : ObjectiveFunction}
    (h : ∀ bound, ∃ y : Assignment, (∀ var, 0 ≤ y var) ∧ (∀ c ∈ cs, c.Holds y) ∧ obj.Beats y bound) :
    IsUnboundedNonneg objs cs obj := fun bound =>
  let ⟨y, h0, hcs, hbeat⟩ := h bound
  ⟨y, feasibleNonneg_of_nonneg hcs h0, hbeat⟩

end Bridge

/-- Phase theorems as the dictionary results give them: every point is
non-negative at every variable, except that the reported map also holds the
objective variable; one objective at a time; no `Mentions`. -/
structure PhaseShape (Good : TreeSet Var → List PolyConstraint → FeasibleSystem → Prop) : Prop where
  none : ∀ fuel reserved cs, findFeasibleSolutionReserving fuel reserved cs = .ok none →
    ∀ y : Assignment, (∀ v, 0 ≤ y v) → ¬ ∀ c ∈ cs, c.Holds y
  some : ∀ fuel reserved cs fs, findFeasibleSolutionReserving fuel reserved cs = .ok (some fs) →
    Good reserved cs fs
  fresh : ∀ reserved cs fs, Good reserved cs fs →
    ∀ v, (v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) → v ≠ fs.objectiveVar
  feasible : ∀ reserved cs fs, Good reserved cs fs →
    ∃ y : Assignment, (∀ v, 0 ≤ y v) ∧ ∀ c ∈ cs, c.Holds y
  optimal : ∀ fuel reserved cs fs obj m, Good reserved cs fs →
    (∀ v ∈ obj.objective, v ∈ reserved) →
    optimizeFeasibleSystem fuel obj fs = .ok (.optimal m) →
    (∀ c ∈ cs, c.Holds (assignmentOf m)) ∧ (∀ v, v ≠ fs.objectiveVar → 0 ≤ assignmentOf m v) ∧
      ∀ y : Assignment, (∀ v, 0 ≤ y v) → (∀ c ∈ cs, c.Holds y) → obj.NoWorse (assignmentOf m) y
  unbounded : ∀ fuel reserved cs fs obj, Good reserved cs fs →
    (∀ v ∈ obj.objective, v ∈ reserved) →
    optimizeFeasibleSystem fuel obj fs = .ok .unbounded →
    ∀ bound, ∃ y : Assignment, (∀ v, 0 ≤ y v) ∧ (∀ c ∈ cs, c.Holds y) ∧ obj.Beats y bound

theorem phaseSpec_of_phaseShape {Good : TreeSet Var → List PolyConstraint → FeasibleSystem → Prop}
    (hp : PhaseShape Good) : PhaseSpec Good where
  none := fun fuel reserved cs h y hy =>
    let ⟨y', h0, hcs, _⟩ := hy.exists_nonneg
    hp.none fuel reserved cs h y' h0 hcs
  some := hp.some
  feasible := fun reserved cs fs objs hgood _ =>
    let ⟨y, h0, hcs⟩ := hp.feasible reserved cs fs hgood
    ⟨y, feasibleNonneg_of_nonneg hcs h0⟩
  optimal := fun fuel reserved cs fs objs obj m hgood hres hobj hrun => by
    obtain ⟨hcs, h0, hbest⟩ := hp.optimal fuel reserved cs fs obj m hgood (hres obj hobj) hrun
    have hz : ¬ Mentions objs cs fs.objectiveVar := by
      rintro (⟨o, ho, hv⟩ | hc)
      · exact hp.fresh reserved cs fs hgood _ (Or.inl (hres o ho _ hv)) rfl
      · exact hp.fresh reserved cs fs hgood _ (Or.inr hc) rfl
    exact isOptimalNonneg_of_forall_nonneg hobj (feasibleNonneg_of_nonneg_of_ne hz hcs h0) hbest
  unbounded := fun fuel reserved cs fs objs obj hgood hres hobj hrun =>
    isUnboundedNonneg_of_forall_exists_nonneg
      (hp.unbounded fuel reserved cs fs obj hgood (hres obj hobj) hrun)

/-- **The consumer check, with the phases' own shape.** -/
theorem sound_of_phaseShape {Good : TreeSet Var → List PolyConstraint → FeasibleSystem → Prop}
    (hp : PhaseShape Good) (fuel : Nat) : Sound (solve fuel) :=
  sound_of_phaseSpec (phaseSpec_of_phaseShape hp) fuel

#print axioms sound_of_phaseShape

/-! ### `postprocess_optimal` with the equation as a hypothesis -/

section Post

variable {dm : VarDomainMap} {objs : List ObjectiveFunction} {cs : List PolyConstraint}
  {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint} {ts : List VarTransform}

/-- The form the assembly applies without taking an `∃` apart: the outcome
`twoPhaseSimplex` reports is given, not produced. -/
theorem postprocess_eq_optimal
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj tObj : ObjectiveFunction} (hpair : (obj, tObj) ∈ objs.zip tObjs) {m m' : VarLitMap}
    (hm : IsOptimalNonneg tObjs tCs tObj (assignmentOf m))
    (hpost : postprocess (collectAllVars objs cs) ts (.optimal m) = .optimal m') :
    IsOptimal dm objs cs obj (assignmentOf m') ∧ ∀ var ∈ m', Mentions objs cs var := by
  obtain ⟨m'', h1, h2, h3⟩ := postprocess_optimal h hpair hm
  rw [h1] at hpost
  cases hpost
  exact ⟨h2, h3⟩

end Post

/-! ### What `Sound.objectives` needs, and the `≤` form of the bound on a set's elements -/

/-- One transformed objective per objective: the fact `Sound.objectives` needs
(`List.map_fst_zip`), without unfolding `transformObjectives`. -/
theorem length_of_preprocess {allVars : TreeSet Var} {objs : List ObjectiveFunction}
    {dm : VarDomainMap} {cs : List PolyConstraint} {tObjs : List ObjectiveFunction}
    {tCs : List PolyConstraint} {ts : List VarTransform}
    (h : preprocess allVars objs dm cs = (tObjs, tCs, ts)) : tObjs.length = objs.length := by
  obtain ⟨rfl, -, -⟩ := preprocess_eq h
  exact List.length_map _

/-- Every element of a set of variables is at most `max?.getD 0`. The plan's
`lt_max?_getD_succ` is `Nat.lt_succ_of_le` of this; phase one needs this form
for `(reserved ∪ collectAllVars [] cs).max?.getD 0`. -/
theorem le_max?_getD (s : TreeSet Var) {w : Var} (hw : w ∈ s) : w ≤ s.max?.getD 0 :=
  Nat.le_of_lt_succ (lt_max?_getD_succ s hw)


/-! ### Probe: one `Block` lemma under the rule "no bare `simp`" -/

section Probe

variable {nf v : Var} {d : VarDomain} {T : List VarTransform} {off : Nat}

theorem Block.mentions_lt' (h : Block nf v d T off) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (hlt : ∀ w, Mentions objs cs w → w < nf) (hv : v < nf) {w : Var}
    (hw : Mentions (transformObjectives T objs) (transformConstraints T cs) w) : w < nf + off := by
  cases h <;> simp? [mentions_cons] at hw <;> grind

theorem Block.freshFor' (h : Block nf v d T off) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (hlt : ∀ w, Mentions objs cs w → w < nf) (hv : v < nf) :
    FreshFor objs cs T := by
  have h0 : ¬ Mentions objs cs nf := fun hm => Nat.lt_irrefl _ (hlt _ hm)
  have h1 : ¬ Mentions objs cs (nf + 1) := fun hm => by have := hlt _ hm; grind
  have h2 : nf ≠ v := (Nat.ne_of_lt hv).symm
  have h3 : nf + 1 ≠ v := by grind
  cases h <;> simp? [FreshFor, VarTransform.Fresh, mentions_cons, h0, h1, h2, h3]

end Probe

end Linear.Simplex
