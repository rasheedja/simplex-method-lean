import Linear.Simplex.Solver.TwoPhase
import Linear.Simplex.Proofs.LinearExpr

/-!
# The variable transforms: one transform, and a list of them

`preprocess` rewrites a problem with a list of `VarTransform`s so that every
variable is non-negative: `shift` and `split` substitute a variable, `fix`
replaces it by a constant, `addUpperBound` adds a row. This file says what an
assignment of the rewritten problem means for the problem before the rewrite
(`decode`), and proves, for one transform and then for a list, the three facts
everything else is built on:

* **constraints**: `y` satisfies the rewritten constraints exactly when the
  decoded assignment satisfies the old ones and `y` satisfies the new rows
  (`holds_applyTransformToConstraints`, `holds_transformConstraints`);
* **objectives**: an objective at the decoded assignment is the rewritten
  objective at `y` plus a constant (`value_decode_one`, `value_decode`);
* **mentioned variables**: which variables the rewritten problem mentions
  (`mentions_applyTransform`, `mentions_cons`).

Nothing here looks at how `preprocess` chooses the transforms. That is
`Proofs/Preprocess.lean`, which shows that the list `preprocess` builds
satisfies the one hypothesis of this file, `FreshFor`.

## The definitions

* `VarTransform.decode t y`, `decode ts y`: the assignment of the problem
  before the transforms that `y` stands for. These two are in the statements
  of the main theorems of `Proofs/Preprocess.lean`, so a reader of those has
  to trust them.

The others appear only in statements of this file and of
`Proofs/Preprocess.lean`:

* `transformObjectives ts objs`, `transformConstraints ts cs`: the two folds of
  `preprocess`, named.
* `VarTransform.Fresh objs cs t`, `FreshFor objs cs ts`: the variables a
  transform introduces are new to the problem it is applied to.
* `VarTransform.BoundHolds t y`, `BoundsHold ts y`: the rows the transforms
  add hold.

## Design decisions

* **`decode` is a `foldl`.** `transformConstraints (t :: ts) cs` is `t` applied
  to `transformConstraints ts cs`: the head of the list is applied last. It is
  therefore undone first, which is what a `foldl` does, and it is the order of
  `unapplyTransformsToVarMap`.
* **The objective constant has no definition of its own.** It is the original
  objective at the decoded origin, `obj.value (decode ts (fun _ => 0))`.
  `value_decode_one_origin` spells out what one transform contributes.
* **Keys for freshness, coefficients for values.** `Fresh` says the new
  variable is not mentioned, that is, not a key: this is what the fresh ids of
  `preprocess` give and what `Mentions` is about. The value lemmas underneath
  (`evalLinear_shiftVarInMap`, `evalLinear_splitVarInMap`) ask only that its
  coefficient is 0. A key with coefficient 0 needs no special case anywhere.
* **`Fresh` is needed.** A `shift` onto a variable that is already a key
  overwrites its coefficient, and a `split` with `posVar = negVar` keeps one of
  its two terms. It does not ask that the new variable differs from the old
  one: no proof needs that.
* **`BoundsHold` reads each row where it is added.** The row of an
  `addUpperBound` speaks about a variable of the problem at that stage, which
  a transform further up the list may substitute. So `BoundsHold (t :: ts) y`
  reads the row of `t` at `y` and the rows of `ts` at `t.decode y`.

## Contents

* The definitions.
* The record-update stand-ins `withLhs`, `withRhs`, `withObjective`.
* `shiftVarInMap`, `splitVarInMap`: keys and value.
* One constraint under `shift`, `split` and `fix`.
* Freshness read as coefficients: `coeff_objective_of_not_mentions`,
  `coeff_lhs_of_not_mentions`.
* One transform: constraints, objective, mentioned variables.
* A list of transforms: the equations for `[]`, `::` and `++`, then the same
  three facts.

## Conventions

* The stand-in lemmas, `decode_nil`, `decode_cons`, `transformConstraints_nil`,
  `transformObjectives_nil` and the two `isMax` lemmas are `@[simp]`: they have
  no hypothesis and remove a rewrite. `transformObjectives_cons` and
  `transformConstraints_cons` are not: `simp` would fuse the two maps of the
  first (`List.map_map`) before `mentions_cons` can match.
* The lemmas about a map or about one constraint take their arguments
  explicitly, as the edit lemmas of `Proofs/LinearExpr.lean` do. In the
  theorems about a transform or a list, the arguments a hypothesis determines
  (`hfresh`, `hobj`) are implicit.
* Proofs about values go through `Proofs/LinearExpr.lean`; `evalLinear` is not
  unfolded. After `simp only [VarTransform.decode]` a decoded assignment is
  literally `fun var => if var = v then a else y var`, the shape
  `evalLinear_update` takes.
* `Rat` arithmetic is closed by `grind` or a named `Rat.*` lemma.
-/

namespace Linear.Simplex

set_option autoImplicit false

open Std

/-! ## The definitions -/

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

/-! ## `withLhs`, `withRhs`, `withObjective`

The solver's stand-ins for a record update. Each keeps the constructor, so it
keeps `constraintKind` or `isMax`, and replaces one part. With these lemmas a
proof about a rewritten constraint or objective does not split on its
constructor. -/

section RecordUpdates

/-- `withLhs` sets the left-hand side. -/
@[simp] theorem lhs_withLhs (l : VarLitMapSum) (c : PolyConstraint) : (withLhs l c).lhs = l := by
  cases c <;> rfl

/-- `withLhs` keeps the right-hand side. -/
@[simp] theorem rhs_withLhs (l : VarLitMapSum) (c : PolyConstraint) :
    (withLhs l c).rhs = c.rhs := by
  cases c <;> rfl

/-- `withRhs` keeps the left-hand side. -/
@[simp] theorem lhs_withRhs (r : SimplexNum) (c : PolyConstraint) : (withRhs r c).lhs = c.lhs := by
  cases c <;> rfl

/-- `withRhs` sets the right-hand side. -/
@[simp] theorem rhs_withRhs (r : SimplexNum) (c : PolyConstraint) : (withRhs r c).rhs = r := by
  cases c <;> rfl

/-- `withLhs` keeps the relation. -/
@[simp] theorem constraintKind_withLhs (l : VarLitMapSum) (c : PolyConstraint) :
    constraintKind (withLhs l c) = constraintKind c := by
  cases c <;> rfl

/-- `withRhs` keeps the relation. -/
@[simp] theorem constraintKind_withRhs (r : SimplexNum) (c : PolyConstraint) :
    constraintKind (withRhs r c) = constraintKind c := by
  cases c <;> rfl

/-- `withObjective` sets the expression. -/
@[simp] theorem objective_withObjective (o : VarLitMapSum) (obj : ObjectiveFunction) :
    (withObjective o obj).objective = o := by
  cases obj <;> rfl

/-- `withObjective` keeps the direction. -/
@[simp] theorem isMax_withObjective (o : VarLitMapSum) (obj : ObjectiveFunction) :
    isMax (withObjective o obj) = isMax obj := by
  cases obj <;> rfl

end RecordUpdates

/-! ## `shiftVarInMap` and `splitVarInMap`

What the two substitutions do to an expression: its keys, with no hypothesis,
and its value, for new variables with coefficient 0. Throughout, `v` is the
variable that is substituted, `f` the fresh variable of a `shift`, `p` and `n`
the two fresh variables of a `split`, and `e` an expression. -/

section Maps

/-- The constant a shift by `s` moves out of an expression: the coefficient of
the shifted variable times `s`. -/
theorem shiftVarInMap_snd (v f : Var) (s : SimplexNum) (e : VarLitMapSum) :
    (shiftVarInMap v f s e).2 = coeff e v * s := by
  unfold shiftVarInMap
  cases h : e[v]? with
  | none => simp only [coeff_of_getElem?_eq_none h, Rat.zero_mul]
  | some c => simp only [coeff_of_getElem?_eq_some h]

/-- The keys after a shift: the old ones without `v`, and `f` if `v` was a
key. No hypothesis: this is exact also when `f` is not fresh. -/
theorem mem_shiftVarInMap (v f : Var) (s : SimplexNum) (e : VarLitMapSum) (w : Var) :
    w ∈ (shiftVarInMap v f s e).1 ↔ (w ∈ e ∧ w ≠ v) ∨ (w = f ∧ v ∈ e) := by
  unfold shiftVarInMap
  cases h : e[v]? with
  | none =>
    have hv := not_mem_of_getElem?_eq_none h
    dsimp only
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

/-- The value after a shift, at any assignment: the term of `v` is read at `f`
instead. The new variable need not be absent, only have coefficient 0;
otherwise its old term is overwritten. -/
theorem evalLinear_shiftVarInMap (v f : Var) (s : SimplexNum) (e : VarLitMapSum) (y : Assignment)
    (hf : coeff e f = 0) :
    evalLinear (shiftVarInMap v f s e).1 y = evalLinear e y + coeff e v * (y f - y v) := by
  unfold shiftVarInMap
  cases h : e[v]? with
  | none =>
    dsimp only
    rw [coeff_of_getElem?_eq_none h]
    grind
  | some c =>
    dsimp only
    rw [evalLinear_insert, evalLinear_erase, coeff_erase, coeff_of_getElem?_eq_some h]
    split <;> grind

/-- The keys after a split: the old ones without `v`, and `p` and `n` if `v`
was a key. No hypothesis. -/
theorem mem_splitVarInMap (v p n : Var) (e : VarLitMapSum) (w : Var) :
    w ∈ splitVarInMap v p n e ↔ (w ∈ e ∧ w ≠ v) ∨ ((w = p ∨ w = n) ∧ v ∈ e) := by
  unfold splitVarInMap
  cases h : e[v]? with
  | none =>
    have hv := not_mem_of_getElem?_eq_none h
    dsimp only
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

/-- The value after a split, at any assignment: the term of `v` is read at
`p - n` instead. The two new variables have to be distinct, or the second
insert overwrites the first; each need only have coefficient 0. -/
theorem evalLinear_splitVarInMap (v p n : Var) (e : VarLitMapSum) (y : Assignment)
    (hpn : p ≠ n) (hp : coeff e p = 0) (hn : coeff e n = 0) :
    evalLinear (splitVarInMap v p n e) y = evalLinear e y + coeff e v * (y p - y n - y v) := by
  unfold splitVarInMap
  cases h : e[v]? with
  | none =>
    dsimp only
    rw [coeff_of_getElem?_eq_none h]
    grind
  | some c =>
    dsimp only
    rw [evalLinear_insert, evalLinear_insert, evalLinear_erase, coeff_insert, coeff_erase,
      coeff_erase, coeff_of_getElem?_eq_some h]
    have hnp : ¬ n = p := fun e => hpn e.symm
    simp only [hnp, ↓reduceIte]
    split <;> split <;> grind

end Maps

/-! ## One constraint

`shift`, `split` and `fix` map a function over the constraints. For each of
the three functions: the keys of the new left-hand side, and that the new
constraint holds at `y` exactly when the old one holds at the decoded
assignment. -/

section Constraint

/-- The left-hand side of a shifted constraint. -/
theorem lhs_applyShiftToConstraint (v f : Var) (s : SimplexNum) (c : PolyConstraint) :
    (applyShiftToConstraint v f s c).lhs = (shiftVarInMap v f s c.lhs).1 := by
  simp only [applyShiftToConstraint, lhs_withRhs, lhs_withLhs]

/-- The left-hand side of a split constraint. -/
theorem lhs_applySplitToConstraint (v p n : Var) (c : PolyConstraint) :
    (applySplitToConstraint v p n c).lhs = splitVarInMap v p n c.lhs := by
  simp only [applySplitToConstraint, lhs_withLhs]

/-- The keys of a constraint after `fix`: the old ones without the fixed
variable. Stated by membership, not as an equation of maps: when the variable
is not a key the constraint is returned as it is, and `m.erase k = m` for an
absent key is not a fact about `TreeMap` one can use. -/
theorem mem_lhs_applyFixToConstraint (v : Var) (a : SimplexNum) (c : PolyConstraint) (w : Var) :
    w ∈ (applyFixToConstraint v a c).lhs ↔ w ∈ c.lhs ∧ w ≠ v := by
  unfold applyFixToConstraint
  cases h : c.lhs[v]? with
  | none =>
    have hv := not_mem_of_getElem?_eq_none h
    dsimp only
    exact ⟨fun hw => ⟨hw, fun e => hv (e ▸ hw)⟩, fun hw => hw.1⟩
  | some k =>
    simp only [lhs_withLhs, TreeMap.mem_erase, compare_eq_iff_eq, ne_eq]
    grind

/-- A shifted constraint holds at `y` exactly when the constraint holds at the
decoded assignment, which reads `v` as `y f + s`. -/
theorem holds_applyShiftToConstraint (v f : Var) (s : SimplexNum) (c : PolyConstraint)
    (y : Assignment) (hf : coeff c.lhs f = 0) :
    (applyShiftToConstraint v f s c).Holds y ↔ c.Holds ((VarTransform.shift v f s).decode y) := by
  apply holds_iff_of_sub_eq
  · simp only [applyShiftToConstraint, constraintKind_withRhs, constraintKind_withLhs]
  · simp only [applyShiftToConstraint, lhs_withRhs, lhs_withLhs, rhs_withRhs, VarTransform.decode]
    rw [evalLinear_shiftVarInMap v f s c.lhs y hf, shiftVarInMap_snd, evalLinear_update]
    grind

/-- A split constraint holds at `y` exactly when the constraint holds at the
decoded assignment, which reads `v` as `y p - y n`. -/
theorem holds_applySplitToConstraint (v p n : Var) (c : PolyConstraint) (y : Assignment)
    (hpn : p ≠ n) (hp : coeff c.lhs p = 0) (hn : coeff c.lhs n = 0) :
    (applySplitToConstraint v p n c).Holds y ↔ c.Holds ((VarTransform.split v p n).decode y) := by
  apply holds_iff_of_sub_eq
  · simp only [applySplitToConstraint, constraintKind_withLhs]
  · simp only [applySplitToConstraint, lhs_withLhs, rhs_withLhs, VarTransform.decode]
    rw [evalLinear_splitVarInMap v p n c.lhs y hpn hp hn, evalLinear_update]

/-- A constraint after `fix` holds at `y` exactly when the constraint holds at
the decoded assignment, which reads `v` as `a`. No hypothesis. -/
theorem holds_applyFixToConstraint (v : Var) (a : SimplexNum) (c : PolyConstraint)
    (y : Assignment) :
    (applyFixToConstraint v a c).Holds y ↔ c.Holds ((VarTransform.fix v a).decode y) := by
  unfold applyFixToConstraint
  cases h : c.lhs[v]? with
  | none =>
    simp only [VarTransform.decode]
    apply holds_iff_of_sub_eq rfl
    rw [evalLinear_update, coeff_of_getElem?_eq_none h]
    grind
  | some k =>
    simp only [VarTransform.decode]
    apply holds_iff_of_sub_eq
    · simp only [constraintKind_withLhs, constraintKind_withRhs]
    · simp only [lhs_withLhs, rhs_withLhs, rhs_withRhs]
      rw [evalLinear_erase, evalLinear_update, coeff_of_getElem?_eq_some h]
      grind

end Constraint

/-! ## Freshness, read as coefficients

`Fresh` speaks of keys; the value lemmas above ask for a coefficient. -/

section FreshCoeff

variable {objs : List ObjectiveFunction} {cs : List PolyConstraint} {f : Var}

/-- A variable the problem does not mention has coefficient 0 in every
objective. -/
theorem coeff_objective_of_not_mentions (h : ¬ Mentions objs cs f) {obj : ObjectiveFunction}
    (hobj : obj ∈ objs) : coeff obj.objective f = 0 :=
  coeff_of_not_mem (fun hm => h (Or.inl ⟨obj, hobj, hm⟩))

/-- A variable the problem does not mention has coefficient 0 in every
constraint. -/
theorem coeff_lhs_of_not_mentions (h : ¬ Mentions objs cs f) {c : PolyConstraint}
    (hc : c ∈ cs) : coeff c.lhs f = 0 :=
  coeff_of_not_mem (fun hm => h (Or.inr ⟨c, hc, hm⟩))

end FreshCoeff

/-! ## One transform

The three facts about one transform: what it does to the constraints, to an
objective, and to the set of mentioned variables. -/

section OneTransform

/-- **One transform, constraints.** `y` satisfies the transformed constraints
exactly when `y` satisfies the transform's own row and the decoded assignment
satisfies the constraints the transform was applied to. -/
theorem holds_applyTransformToConstraints {t : VarTransform} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} (hfresh : t.Fresh objs cs) (y : Assignment) :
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

/-- A transform keeps the direction of an objective. -/
@[simp] theorem isMax_applyTransformToObjective (t : VarTransform) (obj : ObjectiveFunction) :
    isMax (applyTransformToObjective t obj) = isMax obj := by
  cases t <;>
    simp only [applyTransformToObjective, applyShiftToObjective, applySplitToObjective,
      isMax_withObjective]

/-- **One transform, objective.** The objective at the decoded assignment is
the transformed objective at `y` plus a constant: the objective at the decoded
origin. `value_decode_one_origin` says what that constant is. -/
theorem value_decode_one {t : VarTransform} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {obj : ObjectiveFunction} (hobj : obj ∈ objs)
    (hfresh : t.Fresh objs cs) (y : Assignment) :
    obj.value (t.decode y)
      = (applyTransformToObjective t obj).value y + obj.value (t.decode (fun _ => 0)) := by
  cases t with
  | addUpperBound v u =>
    simp only [VarTransform.decode, applyTransformToObjective, ObjectiveFunction.value,
      evalLinear_zero]
    exact (Rat.add_zero _).symm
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

/-- What one transform drops from an objective, spelled out: a `shift` drops
`coeff * shiftBy`, a `fix` drops `coeff * value`, the other two nothing. -/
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

/-- Mapping a substitution of `v` over the objectives and the constraints:
every other mentioned variable stays, `v` goes, and the variables `F` come in
if `v` was mentioned. The common part of `shift`, `split` and `fix` in
`mentions_applyTransform`; `F` is the set of new variables, empty for `fix`. -/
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

/-! `applyTransformToObjective` at each constructor, as an equation between
functions: `simp` cannot unfold the `match` under a `List.map`. -/

/-- `addUpperBound` leaves an objective as it is. -/
theorem applyTransformToObjective_addUpperBound (v : Var) (u : SimplexNum) :
    applyTransformToObjective (.addUpperBound v u) = id := rfl

/-- `shift` on an objective is `applyShiftToObjective`. -/
theorem applyTransformToObjective_shift (v f : Var) (s : SimplexNum) :
    applyTransformToObjective (.shift v f s) = applyShiftToObjective v f s := rfl

/-- `split` on an objective is `applySplitToObjective`. -/
theorem applyTransformToObjective_split (v p n : Var) :
    applyTransformToObjective (.split v p n) = applySplitToObjective v p n := rfl

/-- `fix` on an objective erases the fixed variable. -/
theorem applyTransformToObjective_fix (v : Var) (a : SimplexNum) :
    applyTransformToObjective (.fix v a)
      = fun obj => withObjective (obj.objective.erase v) obj := rfl

/-- **One transform, mentioned variables.** The variables of the problem after
one transform, for each of the four. No hypothesis: this is exact for any
transform on any problem. An `addUpperBound` mentions its variable even if the
problem did not; a substitution brings its new variables in only if the old
one was mentioned. -/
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
      · exact Or.inr ⟨_, Or.inl rfl, TreeMap.mem_insert_self⟩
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
    have h := mentions_map_subst objs cs
      (fun obj => withObjective (obj.objective.erase v) obj) (applyFixToConstraint v a) v
      (fun _ => False)
      (fun obj w => by
        simp only [objective_withObjective, TreeMap.mem_erase, compare_eq_iff_eq, ne_eq,
          false_and, or_false]
        exact ⟨fun h => ⟨h.2, fun e => h.1 e.symm⟩, fun h => ⟨fun e => h.2 e.symm, h.1⟩⟩)
      (fun c w => by
        rw [mem_lhs_applyFixToConstraint]
        simp only [ne_eq, false_and, or_false])
      w
    simpa only [ne_eq, false_and, or_false] using h

end OneTransform

/-! ## A list of transforms

First the equations of `decode`, `transformConstraints`, `transformObjectives`,
`FreshFor` and `BoundsHold` at `[]`, `::` and `++`; then the three facts of
the previous section for a list. The `++` forms are what the induction over
the variables in `Proofs/Preprocess.lean` uses: `preprocess` puts the
transforms of one variable in front of those generated so far. -/

section ListOfTransforms

/-- No transform: nothing to undo. -/
@[simp] theorem decode_nil (y : Assignment) : decode [] y = y := rfl

/-- The head of the list is undone first. -/
@[simp] theorem decode_cons (t : VarTransform) (ts : List VarTransform) (y : Assignment) :
    decode (t :: ts) y = decode ts (t.decode y) := rfl

/-- Decoding `ts ++ ts'` undoes `ts`, then `ts'`. -/
theorem decode_append (ts ts' : List VarTransform) (y : Assignment) :
    decode (ts ++ ts') y = decode ts' (decode ts y) := by
  simp only [decode, List.foldl_append]

/-- No transform: the constraints are unchanged. -/
@[simp] theorem transformConstraints_nil (cs : List PolyConstraint) :
    transformConstraints [] cs = cs := rfl

/-- The head of the list is applied last. Not `simp`; see the module doc. -/
theorem transformConstraints_cons (t : VarTransform) (ts : List VarTransform)
    (cs : List PolyConstraint) :
    transformConstraints (t :: ts) cs
      = applyTransformToConstraints t (transformConstraints ts cs) :=
  rfl

/-- The constraints after `ts ++ ts'`: `ts'` is applied first, then `ts`. -/
theorem transformConstraints_append (ts ts' : List VarTransform) (cs : List PolyConstraint) :
    transformConstraints (ts ++ ts') cs
      = transformConstraints ts (transformConstraints ts' cs) := by
  simp only [transformConstraints, List.foldr_append]

/-- No transform: the objectives are unchanged. -/
@[simp] theorem transformObjectives_nil (objs : List ObjectiveFunction) :
    transformObjectives [] objs = objs := by
  simp only [transformObjectives, List.foldr_nil, List.map_id_fun', id_eq]

/-- The head of the list is applied last, to every objective. Not `simp`; see
the module doc. -/
theorem transformObjectives_cons (t : VarTransform) (ts : List VarTransform)
    (objs : List ObjectiveFunction) :
    transformObjectives (t :: ts) objs
      = (transformObjectives ts objs).map (applyTransformToObjective t) := by
  simp only [transformObjectives, List.foldr_cons, List.map_map, List.map_inj_left,
    Function.comp_apply, implies_true]

/-- The objectives after `ts ++ ts'`: `ts'` is applied first, then `ts`. -/
theorem transformObjectives_append (ts ts' : List VarTransform) (objs : List ObjectiveFunction) :
    transformObjectives (ts ++ ts') objs
      = transformObjectives ts (transformObjectives ts' objs) := by
  simp only [transformObjectives, List.foldr_append, List.map_map, List.map_inj_left,
    Function.comp_apply, implies_true]

/-- **One more transform, mentioned variables.** `mentions_applyTransform` for
the head of a list: the variables of the problem after `t :: ts`, from those
after `ts`. -/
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

/-- `ts ++ ts'` is fresh exactly when `ts'` is fresh for the problem and `ts`
is fresh for the problem after `ts'`. -/
theorem freshFor_append (objs : List ObjectiveFunction) (cs : List PolyConstraint)
    (ts ts' : List VarTransform) :
    FreshFor objs cs (ts ++ ts')
      ↔ FreshFor objs cs ts' ∧
        FreshFor (transformObjectives ts' objs) (transformConstraints ts' cs) ts := by
  induction ts with
  | nil => simp only [List.nil_append, FreshFor, and_true]
  | cons t ts ih =>
    simp only [List.cons_append, FreshFor, ih, transformObjectives_append,
      transformConstraints_append]
    exact and_assoc

/-- The rows of `ts ++ ts'` hold at `y` exactly when those of `ts` hold at `y`
and those of `ts'` hold at `y` decoded by `ts`. -/
theorem boundsHold_append (ts ts' : List VarTransform) (y : Assignment) :
    BoundsHold (ts ++ ts') y ↔ BoundsHold ts y ∧ BoundsHold ts' (decode ts y) := by
  induction ts generalizing y with
  | nil => simp only [List.nil_append, BoundsHold, decode_nil, true_and]
  | cons t ts ih =>
    simp only [List.cons_append, BoundsHold, ih, decode_cons]
    exact and_assoc.symm

/-- A list of transforms keeps the direction of an objective. So maximising
and minimising need not be told apart when an answer is carried back. -/
@[simp] theorem isMax_foldr_applyTransformToObjective (ts : List VarTransform)
    (obj : ObjectiveFunction) : isMax (ts.foldr applyTransformToObjective obj) = isMax obj := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [List.foldr_cons, isMax_applyTransformToObjective, ih]

/-- **A list of transforms, constraints.** `y` satisfies the transformed
constraints exactly when `y` satisfies the rows the transforms added and the
decoded assignment satisfies the original constraints. -/
theorem holds_transformConstraints {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {ts : List VarTransform} (hfresh : FreshFor objs cs ts) (y : Assignment) :
    (∀ c ∈ transformConstraints ts cs, c.Holds y)
      ↔ BoundsHold ts y ∧ ∀ c ∈ cs, c.Holds (decode ts y) := by
  induction ts generalizing y with
  | nil => simp only [transformConstraints_nil, BoundsHold, decode_nil, true_and]
  | cons t ts ih =>
    rw [transformConstraints_cons, holds_applyTransformToConstraints hfresh.2 y, ih hfresh.1]
    exact and_assoc.symm

/-- **A list of transforms, objective.** The objective at the decoded
assignment is the transformed objective at `y` plus a constant: the objective
at the decoded origin. The constant is the same for every `y`, so it cancels
in every comparison of two points. -/
theorem value_decode {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {ts : List VarTransform} (hfresh : FreshFor objs cs ts) {obj : ObjectiveFunction}
    (hobj : obj ∈ objs) (y : Assignment) :
    obj.value (decode ts y)
      = (ts.foldr applyTransformToObjective obj).value y + obj.value (decode ts (fun _ => 0)) := by
  induction ts generalizing y with
  | nil =>
    simp only [decode_nil, List.foldr_nil, ObjectiveFunction.value, evalLinear_zero]
    exact (Rat.add_zero _).symm
  | cons t ts ih =>
    have hmem : ts.foldr applyTransformToObjective obj ∈ transformObjectives ts objs :=
      List.mem_map.mpr ⟨obj, hobj, rfl⟩
    have h1 := value_decode_one hmem hfresh.2 y
    rw [decode_cons, ih hfresh.1 (t.decode y), decode_cons, ih hfresh.1 (t.decode (fun _ => 0)),
      List.foldr_cons, h1]
    grind

end ListOfTransforms

end Linear.Simplex
