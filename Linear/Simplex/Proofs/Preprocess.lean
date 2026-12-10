import Linear.Simplex.Proofs.Nonneg
import Linear.Simplex.Proofs.Transforms

/-!
# `preprocess` and `postprocess` are faithful

`twoPhaseSimplex` solves a rewritten problem: `preprocess` makes every
variable non-negative, the phases solve that, and `postprocess` maps an
optimal value map back. This file proves the rewriting faithful, for every
input:

* a feasible point of the transformed problem **decodes** to a feasible point
  of the caller's problem (`feasible_decode`);
* every feasible point of the caller's problem is, on the mentioned variables,
  the decoding of one (`exists_feasibleNonneg_decode_eq`);
* each objective differs from its transform by a constant
  (`value_decode_preprocess`);
* what `postprocess` computes on a value map is the decoding, on the mentioned
  variables (`assignmentOf_unapplyTransformsToVarMap`), and its keys are
  mentioned variables;
* so "no feasible point", "optimal" and "unbounded" for the transformed
  problem give the fields `infeasible`, `feasible`, `optimal`, `keys` and
  `unbounded` of `Sound` for the caller's problem
  (`not_feasible_of_preprocess`, `feasible_decode`, `postprocess_eq_optimal`,
  `isUnbounded_of_preprocess`), and `length_of_preprocess` is what
  `objectives` needs.

The phases are not looked at. The transformed problem is spoken of through
`FeasibleNonneg`, `IsOptimalNonneg` and `IsUnboundedNonneg` of
`Proofs/Nonneg.lean`; how the phases' own statements reach those three is the
bridge at the end of that file.

## The main theorems

Throughout, `h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts)`
is the form `twoPhaseSimplex` binds the three results in.

```
theorem feasible_decode (h) (hy : FeasibleNonneg tObjs tCs y) :
    Feasible dm objs cs (decode ts y)
theorem exists_feasibleNonneg_decode_eq (h) (hx : Feasible dm objs cs x) :
    ∃ y, FeasibleNonneg tObjs tCs y ∧ ∀ var, Mentions objs cs var → decode ts y var = x var
theorem postprocess_eq_optimal (h) (hpair : (obj, tObj) ∈ objs.zip tObjs)
    (hm : IsOptimalNonneg tObjs tCs tObj (assignmentOf m))
    (hpost : postprocess (collectAllVars objs cs) ts (.optimal m) = .optimal m') :
    IsOptimal dm objs cs obj (assignmentOf m') ∧ ∀ var ∈ m', Mentions objs cs var
```

They are about `preprocess (collectAllVars objs cs) …`, the only call there
is. For another set of variables they are false: an extra, unmentioned
variable with an empty domain makes the transformed problem infeasible while
the caller's is not, and with a mentioned variable missing a fresh id can
collide with it.

## The definitions

All auxiliary: they appear in the statements of this file only.

* `VarTransform.encode`, `encode`: the inverse direction of `decode`, used by
  one existence proof.
* `Block nf v d T off`: `T` is a list of transforms `getTransform` may produce
  for the variable `v` with domain `d`, using the `off` fresh ids from `nf`.
* `GenInv`: the invariant of the fold of `preprocess` over the variables.

## Design decisions

* **Two layers of composition.** The per-transform lemmas of
  `Proofs/Transforms.lean` are composed along a list under `FreshFor`:
  constraints and objectives. Here the per-variable blocks are composed along
  the `foldr` of `preprocess` under `GenInv`: domains, `encode`, the map
  level. The domain of a variable is a fact about its whole block
  (`[shift, addUpperBound]` gives both bounds), so this second induction is
  over variables, not transforms.
* **Ids are compared with a bound.** Freshness and distinctness of the new ids
  are never stated as such: the invariant says every mentioned id is below the
  next fresh id `nf`, and a block uses the ids `nf, …, nf + off - 1`.
* **`Block` is a relation, not a function of the domain.** The side
  conditions `l ≠ u`, `l ≠ 0` of the code are not recorded, because no proof
  needs them. So a domain can have several shapes (`[0, 0]` has `fix`, `upper`
  and `shiftUpper`); every `Block` lemma holds for all of them, and
  `block_getTransform` gives the one the code picks.
* **The non-negativity hypotheses of `GenInv` are restricted** to the handled
  variables and the fresh ids (`w ∈ vs ∨ b0 ≤ w`): an original variable that
  has not been handled yet is still free in the intermediate problem and may
  be negative. For the whole list the restriction is no restriction.
* **`GenInv.unapply` takes any assignment that agrees with the map below
  `nf`**, not `assignmentOf m` itself. That is what lets the induction pass
  through a block, which erases keys of the map. As a result
  `assignmentOf_unapplyTransformsToVarMap` holds for every map, including one
  with junk keys such as the objective variable.
* **Edge cases need no special case.** A key with coefficient 0 is mentioned,
  hence transformed like any other; an empty domain of a mentioned variable
  gives a transformed problem with no `FeasibleNonneg` point; an unmentioned
  variable is never looked at, as in `Feasible`.

## Contents

* `encode`, `Block`, `block_getTransform`, and ten facts about a block.
* `GenInv`: it holds at the start (`genInv_nil`), handling one more variable
  keeps it (`GenInv.step`), so it holds for the fold (`genInv_foldr`) and for
  `preprocess` (`preprocess_eq`, `genInv_preprocess`).
* The main theorems.
* `postprocess` and the transport of the three answers.

## Conventions

* An argument that a hypothesis determines is implicit; in particular the
  problem `objs`, `cs` of a `Block` lemma, when a hypothesis names it.
* No lemma here is `@[simp]` except `encode_nil` and `encode_cons`.
* `omega` does not see through `Var := Nat`. Facts about ids are closed by a
  named `Nat.*` lemma or by `grind`; `Rat` arithmetic by `grind` or a named
  `Rat.*` lemma.
* Inside `namespace GenInv` a field called `encode` would shadow the function
  `encode`; hence the field name `exists_decode_eq`.
-/

namespace Linear.Simplex

set_option autoImplicit false

open Std

/-! ## `encode`: from the caller's problem to the transformed one -/

/-- One transform done on an assignment of the original problem: the new
variables get the values that decode to the old one. Only the existence proof
(`GenInv.exists_decode_eq`) uses it. -/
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

/-- No transform: nothing to encode. -/
@[simp] theorem encode_nil (x : Assignment) : encode [] x = x := rfl

/-- The head of the list is encoded first. -/
@[simp] theorem encode_cons (t : VarTransform) (ts : List VarTransform) (x : Assignment) :
    encode (t :: ts) x = encode ts (t.encode x) := rfl

/-! ## The transforms of one variable

`getTransform nf v d` returns the transforms of the variable `v` with domain
`d` and the number of fresh ids they use, starting at `nf`. `Block` lists the
seven shapes of its result; the lemmas after it are each proved by going
through the seven. -/

/-- The shapes of `getTransform nf v d`: the transforms of the variable `v`
with domain `d`, and the number of fresh variables they use, starting at `nf`.
The side conditions `l ≠ u`, `l ≠ 0` of the code are not recorded: no proof
needs them. So a domain can have more than one shape (`[0, 0]` has `fix`,
`upper` and `shiftUpper`), and `block_getTransform` gives the one the code
picks. -/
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

/-- What `getTransform` returns is a block. This is the only lemma that looks
at `getTransform`; everything else is about `Block`. -/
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
        simpa only [getTransform, getTransform.boundTransforms, ↓reduceIte] using
          Block.none (nf := nf) (v := v) (d := ⟨some 0, none⟩) rfl rfl
      · simpa only [getTransform, getTransform.boundTransforms, hl, ↓reduceIte] using
          Block.shift (nf := nf) (v := v) (d := ⟨some l, none⟩) l rfl rfl
    | some u =>
      by_cases hlu : l = u
      · subst hlu
        simpa only [getTransform, ↓reduceIte] using
          Block.fix (nf := nf) (v := v) (d := ⟨some l, some l⟩) l rfl rfl
      · by_cases hl : l = 0
        · subst hl
          simpa only [getTransform, hlu, ↓reduceIte, getTransform.boundTransforms] using
            Block.upper (nf := nf) (v := v) (d := ⟨some 0, some u⟩) u rfl rfl
        · simpa only [getTransform, hlu, ↓reduceIte, getTransform.boundTransforms, hl] using
            Block.shiftUpper (nf := nf) (v := v) (d := ⟨some l, some u⟩) l u rfl rfl

section Block

variable {nf v : Var} {d : VarDomain} {T : List VarTransform} {off : Nat}

/-- A block changes the decoded assignment at its own variable only. -/
theorem Block.decode_of_ne (h : Block nf v d T off) (y : Assignment) {w : Var} (hw : w ≠ v) :
    decode T y w = y w := by
  cases h <;> simp only [decode_cons, decode_nil, VarTransform.decode, hw, ↓reduceIte]

/-- Below `nf` and away from its own variable, a block does not change which
variables are mentioned. -/
theorem Block.mentions_iff (h : Block nf v d T off) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) {w : Var} (hw : w ≠ v) (hlt : w < nf) :
    Mentions (transformObjectives T objs) (transformConstraints T cs) w ↔ Mentions objs cs w := by
  have h1 : w ≠ nf := Nat.ne_of_lt hlt
  have h2 : w ≠ nf + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt hlt)
  cases h <;>
    simp only [mentions_cons, transformObjectives_nil, transformConstraints_nil, ne_eq, hw, h1,
      h2, not_false_eq_true, and_true, or_false, or_true, or_self, false_and]

/-- After a block every mentioned variable is below the next fresh id, if that
was so before. -/
theorem Block.mentions_lt (h : Block nf v d T off) {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} (hlt : ∀ w, Mentions objs cs w → w < nf) (hv : v < nf) {w : Var}
    (hw : Mentions (transformObjectives T objs) (transformConstraints T cs) w) : w < nf + off := by
  cases h <;>
    simp only [mentions_cons, transformObjectives_nil, transformConstraints_nil, ne_eq, or_true,
      and_true] at hw <;>
    grind

/-- If the block's variable is still mentioned after the block, it was not
substituted, and its lower bound is 0. -/
theorem Block.lowerBound_of_mentions (h : Block nf v d T off) {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} (hv : v < nf)
    (hm : Mentions (transformObjectives T objs) (transformConstraints T cs) v) :
    d.lowerBound = some 0 := by
  have hne : v ≠ nf := Nat.ne_of_lt hv
  have hne' : v ≠ nf + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt hv)
  cases h <;>
    simp only [mentions_cons, transformObjectives_nil, transformConstraints_nil, ne_eq,
      not_true_eq_false, and_false, and_true, or_true, hne, hne', or_self, false_and] at hm <;>
    assumption

/-- A block is fresh for a problem that mentions only variables below `nf`. -/
theorem Block.freshFor (h : Block nf v d T off) {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} (hlt : ∀ w, Mentions objs cs w → w < nf) (hv : v < nf) :
    FreshFor objs cs T := by
  have h0 : ¬ Mentions objs cs nf := fun hm => Nat.lt_irrefl _ (hlt _ hm)
  have h1 : ¬ Mentions objs cs (nf + 1) := fun hm =>
    Nat.lt_irrefl _ (Nat.lt_trans (Nat.lt_succ_self nf) (hlt _ hm))
  have h2 : nf ≠ v := (Nat.ne_of_lt hv).symm
  have h3 : nf + 1 ≠ v := (Nat.ne_of_lt (Nat.lt_succ_of_lt hv)).symm
  cases h <;>
    simp only [FreshFor, VarTransform.Fresh, mentions_cons, transformObjectives_nil,
      transformConstraints_nil, ne_eq, Nat.left_eq_add, Nat.succ_ne_self, h0, h1, h2, h3,
      not_false_eq_true, and_self, or_self]

/-- **Decoding a block lands in the domain.** The lower bound comes from
`0 ≤ y` at the variable that carries the value (`v` itself, or the fresh
variable of a `shift`), the upper bound from the block's row. -/
theorem Block.contains_decode (h : Block nf v d T off) {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} (hv : Mentions objs cs v) {y : Assignment}
    (hb : BoundsHold T y)
    (hnn : ∀ w, Mentions (transformObjectives T objs) (transformConstraints T cs) w →
      (w = v ∨ nf ≤ w) → 0 ≤ y w) :
    d.Contains (decode T y v) := by
  cases h with
  | fix l hl hu =>
    simp only [VarDomain.Contains, hl, hu, Option.some.injEq, decode_cons, VarTransform.decode,
      decode_nil, ↓reduceIte, forall_eq', Rat.le_refl, and_self]
  | upper u hl hu =>
    have h0 := hnn v
      (by simp only [mentions_cons, transformObjectives_nil, transformConstraints_nil, or_true])
      (Or.inl rfl)
    simp only [BoundsHold, VarTransform.BoundHolds, and_true] at hb
    simp only [VarDomain.Contains, hl, hu, Option.some.injEq, decode_cons, VarTransform.decode,
      decode_nil, forall_eq', h0, hb, and_self]
  | shiftUpper l u hl hu =>
    have h0 := hnn nf
      (by simp only [mentions_cons, transformObjectives_nil, transformConstraints_nil, ne_eq,
        or_true, and_self])
      (Or.inr (Nat.le_refl _))
    simp only [BoundsHold, VarTransform.BoundHolds, VarTransform.decode, ↓reduceIte, and_true,
      true_and] at hb
    simp only [VarDomain.Contains, hl, hu, Option.some.injEq, decode_cons, VarTransform.decode,
      decode_nil, ↓reduceIte, forall_eq', hb, and_true]
    grind
  | none hl hu =>
    have h0 := hnn v
      (by simpa only [transformObjectives_nil, transformConstraints_nil] using hv) (Or.inl rfl)
    simp only [VarDomain.Contains, hl, hu, Option.some.injEq, decode_nil, forall_eq', h0,
      reduceCtorEq, false_implies, implies_true, and_self]
  | shift l hl hu =>
    have h0 := hnn nf
      (by simp only [mentions_cons, transformObjectives_nil, transformConstraints_nil, ne_eq, hv,
        and_self, or_true])
      (Or.inr (Nat.le_refl _))
    simp only [VarDomain.Contains, hl, hu, Option.some.injEq, decode_cons, VarTransform.decode,
      decode_nil, ↓reduceIte, forall_eq', reduceCtorEq, false_implies, implies_true, and_true]
    grind
  | splitUpper u hl hu =>
    simp only [BoundsHold, VarTransform.BoundHolds, VarTransform.decode, ↓reduceIte, and_true,
      true_and] at hb
    simp only [VarDomain.Contains, hl, hu, reduceCtorEq, decode_cons, VarTransform.decode,
      decode_nil, ↓reduceIte, false_implies, implies_true, Option.some.injEq, forall_eq', hb,
      and_self]
  | split hl hu =>
    simp only [VarDomain.Contains, hl, hu, reduceCtorEq, false_implies, implies_true, and_self]

/-- Encoding a block writes only the block's fresh variables. -/
theorem Block.encode_of_not_fresh (h : Block nf v d T off) (x : Assignment) {w : Var}
    (hw : w < nf ∨ nf + off ≤ w) : encode T x w = x w := by
  cases h <;> simp only [encode_cons, encode_nil, VarTransform.encode] <;> grind

/-- Encoding a block gives its fresh variables non-negative values, at an
assignment that respects the domain of the block's variable. -/
theorem Block.encode_nonneg (h : Block nf v d T off) (x : Assignment) (hx : d.Contains (x v))
    {w : Var} (h1 : nf ≤ w) (h2 : w < nf + off) : 0 ≤ encode T x w := by
  cases h with
  | fix l hl hu => exact absurd h2 (Nat.not_lt.mpr h1)
  | upper u hl hu => exact absurd h2 (Nat.not_lt.mpr h1)
  | none hl hu => exact absurd h2 (Nat.not_lt.mpr h1)
  | shiftUpper l u hl hu =>
    have hl' := hx.1 l hl
    simp only [encode_cons, encode_nil, VarTransform.encode]
    grind
  | shift l hl hu =>
    have hl' := hx.1 l hl
    simp only [encode_cons, encode_nil, VarTransform.encode]
    grind
  | splitUpper u hl hu =>
    simp only [encode_cons, encode_nil, VarTransform.encode]
    grind
  | split hl hu =>
    simp only [encode_cons, encode_nil, VarTransform.encode]
    grind

/-- **Decoding undoes encoding.** An assignment that carries the encoded values
on the block's fresh variables decodes to itself, and satisfies the block's
row. -/
theorem Block.decode_of_encode (h : Block nf v d T off) (x : Assignment) (hx : d.Contains (x v))
    (hv : v < nf) (y : Assignment) (hyv : y v = x v)
    (hy : ∀ w, nf ≤ w → w < nf + off → y w = encode T x w) :
    decode T y = y ∧ BoundsHold T y := by
  have hne : v ≠ nf := Nat.ne_of_lt hv
  have hne' : v ≠ nf + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt hv)
  cases h with
  | fix l hl hu =>
    simp only [VarDomain.Contains, hl, hu, Option.some.injEq, forall_eq'] at hx
    refine ⟨?_, by simp only [BoundsHold, VarTransform.BoundHolds, and_self]⟩
    funext w
    simp only [decode_cons, VarTransform.decode, decode_nil]
    grind
  | upper u hl hu =>
    simp only [VarDomain.Contains, hl, hu, Option.some.injEq, forall_eq'] at hx
    simp only [decode_cons, VarTransform.decode, decode_nil, BoundsHold, VarTransform.BoundHolds,
      hyv, hx, and_self]
  | shiftUpper l u hl hu =>
    simp only [VarDomain.Contains, hl, hu, Option.some.injEq, forall_eq'] at hx
    have h0 := hy nf (Nat.le_refl _) (Nat.lt_succ_self _)
    simp only [encode_cons, VarTransform.encode, encode_nil, ↓reduceIte] at h0
    refine ⟨?_, ?_⟩
    · funext w
      simp only [decode_cons, VarTransform.decode, decode_nil]
      grind
    · simp only [BoundsHold, VarTransform.BoundHolds, VarTransform.decode, ↓reduceIte, and_true,
        true_and]
      grind
  | none hl hu => exact ⟨rfl, trivial⟩
  | shift l hl hu =>
    have h0 := hy nf (Nat.le_refl _) (Nat.lt_succ_self _)
    simp only [encode_cons, VarTransform.encode, encode_nil, ↓reduceIte] at h0
    refine ⟨?_, by simp only [BoundsHold, VarTransform.BoundHolds, and_self]⟩
    funext w
    simp only [decode_cons, VarTransform.decode, decode_nil]
    grind
  | splitUpper u hl hu =>
    simp only [VarDomain.Contains, hl, hu, reduceCtorEq, false_implies, implies_true,
      Option.some.injEq, forall_eq', true_and] at hx
    have h0 := hy nf (Nat.le_refl _) (Nat.lt_add_of_pos_right (Nat.succ_pos 1))
    have h1 := hy (nf + 1) (Nat.le_succ _) (Nat.lt_succ_self _)
    simp only [encode_cons, VarTransform.encode, encode_nil, ↓reduceIte, Nat.succ_ne_self]
      at h0 h1
    refine ⟨?_, ?_⟩
    · funext w
      simp only [decode_cons, VarTransform.decode, decode_nil]
      grind
    · simp only [BoundsHold, VarTransform.BoundHolds, VarTransform.decode, ↓reduceIte, and_true,
        true_and]
      grind
  | split hl hu =>
    have h0 := hy nf (Nat.le_refl _) (Nat.lt_add_of_pos_right (Nat.succ_pos 1))
    have h1 := hy (nf + 1) (Nat.le_succ _) (Nat.lt_succ_self _)
    simp only [encode_cons, VarTransform.encode, encode_nil, ↓reduceIte, Nat.succ_ne_self]
      at h0 h1
    refine ⟨?_, by simp only [BoundsHold, VarTransform.BoundHolds, and_self]⟩
    funext w
    simp only [decode_cons, VarTransform.decode, decode_nil]
    grind

/-- **A block on a result map.** Below `nf`, what `unapplyTransformsToVarMap`
does to a map is what `decode` does to an assignment that agrees with the map
below `nf + off`. -/
theorem Block.assignmentOf_unapply (h : Block nf v d T off) (m : VarLitMap)
    (a : Assignment) (hma : ∀ u, u < nf + off → assignmentOf m u = a u) {u : Var} (hu : u < nf) :
    assignmentOf (unapplyTransformsToVarMap T m) u = decode T a u := by
  have h0 := hma u (Nat.lt_of_lt_of_le hu (Nat.le_add_right _ _))
  have hne : nf ≠ u := (Nat.ne_of_lt hu).symm
  have hne' : nf + 1 ≠ u := (Nat.ne_of_lt (Nat.lt_succ_of_lt hu)).symm
  cases h with
  | fix l hl hu' =>
    simp only [unapplyTransformsToVarMap, unapplyTransformToVarMap, List.foldl_cons,
      List.foldl_nil, assignmentOf_insert, h0, decode_cons, VarTransform.decode, decode_nil]
    grind
  | upper u' hl hu' =>
    simp only [unapplyTransformsToVarMap, unapplyTransformToVarMap, List.foldl_cons,
      List.foldl_nil, h0, decode_cons, VarTransform.decode, decode_nil]
  | shiftUpper l u' hl hu' =>
    have h1 := hma nf (Nat.lt_succ_self _)
    simp only [unapplyTransformsToVarMap, unapplyTransformToVarMap, getD_zero_eq_assignmentOf,
      List.foldl_cons, h1, List.foldl_nil, assignmentOf_insert, assignmentOf_erase, hne,
      ↓reduceIte, h0, decode_cons, VarTransform.decode, decode_nil]
    grind
  | none hl hu' =>
    simp only [unapplyTransformsToVarMap, List.foldl_nil, h0, decode_nil]
  | shift l hl hu' =>
    have h1 := hma nf (Nat.lt_succ_self _)
    simp only [unapplyTransformsToVarMap, unapplyTransformToVarMap, getD_zero_eq_assignmentOf,
      List.foldl_cons, h1, List.foldl_nil, assignmentOf_insert, assignmentOf_erase, hne,
      ↓reduceIte, h0, decode_cons, VarTransform.decode, decode_nil]
    grind
  | splitUpper u' hl hu' =>
    have h1 := hma nf (Nat.lt_add_of_pos_right (Nat.succ_pos 1))
    have h2 := hma (nf + 1) (Nat.lt_succ_self _)
    simp only [unapplyTransformsToVarMap, unapplyTransformToVarMap, getD_zero_eq_assignmentOf,
      List.foldl_cons, h1, h2, List.foldl_nil, assignmentOf_insert, assignmentOf_erase, hne,
      ↓reduceIte, hne', h0, decode_cons, VarTransform.decode, decode_nil]
    grind
  | split hl hu' =>
    have h1 := hma nf (Nat.lt_add_of_pos_right (Nat.succ_pos 1))
    have h2 := hma (nf + 1) (Nat.lt_succ_self _)
    simp only [unapplyTransformsToVarMap, unapplyTransformToVarMap, getD_zero_eq_assignmentOf,
      List.foldl_cons, h1, h2, List.foldl_nil, assignmentOf_insert, assignmentOf_erase, hne,
      ↓reduceIte, hne', h0, decode_cons, VarTransform.decode, decode_nil]
    grind

end Block

/-! ## The fold of `preprocess` over the variables

`preprocess` goes through the variables with a `foldr`, putting the block of
each variable in front of the transforms generated so far and moving the next
fresh id up. `GenInv` is what holds at each stage. -/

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

section Fold

/-- Unapplying `ts ++ ts'` unapplies `ts`, then `ts'`: the order of `decode`. -/
theorem unapplyTransformsToVarMap_append (ts ts' : List VarTransform) (m : VarLitMap) :
    unapplyTransformsToVarMap (ts ++ ts') m
      = unapplyTransformsToVarMap ts' (unapplyTransformsToVarMap ts m) := by
  simp only [unapplyTransformsToVarMap, List.foldl_append]

/-- The invariant holds before any variable is handled, for a first fresh id
above every mentioned variable. -/
theorem genInv_nil (dm : TreeMap Var VarDomain) {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {b0 : Var} (hb0 : ∀ w, Mentions objs cs w → w < b0) :
    GenInv dm objs cs b0 [] [] b0 where
  le := Nat.le_refl _
  mentions_lt := by simpa only [transformObjectives_nil, transformConstraints_nil] using hb0
  mentions_iff := fun w _ _ => by rw [transformObjectives_nil, transformConstraints_nil]
  lowerBound_of_mentions := fun v hv => absurd hv List.not_mem_nil
  fresh := trivial
  decode_of_not_mem := fun _ _ _ => rfl
  contains := fun _ _ _ v hv => absurd hv List.not_mem_nil
  exists_decode_eq := fun x _ =>
    ⟨x, trivial, fun w hw hor => by
      rw [transformObjectives_nil, transformConstraints_nil] at hw
      rcases hor with h | h
      · exact absurd h List.not_mem_nil
      · exact absurd (hb0 w hw) (Nat.not_lt.mpr h), fun _ _ => rfl, fun _ _ => rfl⟩
  unapply := fun _ _ h w hw => h w hw

/-- **The step.** Handling one more variable keeps the invariant. The variable
must be new (`hnot`: each variable has one block) and the handled variables
must be mentioned (otherwise the fresh variable of a `shift` is not mentioned,
and nothing makes it non-negative). -/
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
  · -- `mentions_lt`
    intro w hw
    rw [transformObjectives_append, transformConstraints_append] at hw
    exact hT.mentions_lt inv.mentions_lt hvnf hw
  · -- `mentions_iff`
    intro w hw hwb
    have hne : w ≠ v := fun e => hw (e ▸ List.mem_cons_self)
    have hw' : w ∉ vs := fun h => hw (List.mem_cons_of_mem _ h)
    rw [transformObjectives_append, transformConstraints_append,
      hT.mentions_iff _ _ hne (Nat.lt_of_lt_of_le hwb inv.le)]
    exact inv.mentions_iff w hw' hwb
  · -- `lowerBound_of_mentions`
    intro u hu hm
    rw [transformObjectives_append, transformConstraints_append] at hm
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hT.lowerBound_of_mentions hvnf hm
    · have hne : u ≠ v := fun e => hnot (e ▸ hu)
      have hlt : u < nf := Nat.lt_of_lt_of_le (hb0 u (hvs u hu)) inv.le
      exact inv.lowerBound_of_mentions u hu ((hT.mentions_iff _ _ hne hlt).mp hm)
  · -- `fresh`
    exact (freshFor_append objs cs T ts).mpr ⟨inv.fresh, hT.freshFor inv.mentions_lt hvnf⟩
  · -- `decode_of_not_mem`
    intro y w hw
    have hne : w ≠ v := fun e => hw (e ▸ List.mem_cons_self)
    have hw' : w ∉ vs := fun h => hw (List.mem_cons_of_mem _ h)
    rw [decode_append, inv.decode_of_not_mem _ w hw', hT.decode_of_ne y hne]
  · -- `contains`
    intro y hb hnn u hu
    rw [boundsHold_append] at hb
    rw [transformObjectives_append, transformConstraints_append] at hnn
    rw [decode_append]
    rcases List.mem_cons.mp hu with rfl | hu
    · rw [inv.decode_of_not_mem _ u hnot]
      refine hT.contains_decode hPv hb.1 ?_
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
  · -- `exists_decode_eq`: encode the block into `x` first, then use the
    -- hypothesis; the `y` it gives decodes to itself through the block.
    intro x hx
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
        have hl := hT.lowerBound_of_mentions hvnf hw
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
          exact hT.encode_nonneg x hxv hge (hT.mentions_lt inv.mentions_lt hvnf hw)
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
  · -- `unapply`
    intro m a hma w hw
    rw [unapplyTransformsToVarMap_append, decode_append]
    exact inv.unapply _ _ (fun u hu => hT.assignmentOf_unapply m a hma hu) w hw

/-- The state of the fold of `preprocess` after one more variable: the block
`getTransform` gives for it, in front of the transforms so far, and the next
fresh id moved up by what the block used. -/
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
theorem genInv_foldr (dm : TreeMap Var VarDomain) {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {b0 : Var} (hb0 : ∀ w, Mentions objs cs w → w < b0)
    {vs : List Var} (hnodup : vs.Nodup) (hvs : ∀ u ∈ vs, Mentions objs cs u) :
    GenInv dm objs cs b0 vs (vs.foldr (generateTransform dm) ([], b0)).1
      (vs.foldr (generateTransform dm) ([], b0)).2 := by
  induction vs with
  | nil => exact genInv_nil dm hb0
  | cons v vs ih =>
    rw [List.nodup_cons] at hnodup
    have ih' := ih hnodup.2 (fun u hu => hvs u (List.mem_cons_of_mem _ hu))
    rw [foldr_generateTransform_cons]
    exact ih'.step hb0 (fun u hu => hvs u (List.mem_cons_of_mem _ hu)) (hvs v List.mem_cons_self)
      hnodup.1 (block_getTransform _ v _)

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

/-- One transformed objective per objective, for any set of variables. This is
what the field `objectives` of `Sound` needs (with `List.map_fst_zip`), without
unfolding `transformObjectives`. -/
theorem length_of_preprocess {allVars : TreeSet Var} {objs : List ObjectiveFunction}
    {dm : VarDomainMap} {cs : List PolyConstraint} {tObjs : List ObjectiveFunction}
    {tCs : List PolyConstraint} {ts : List VarTransform}
    (h : preprocess allVars objs dm cs = (tObjs, tCs, ts)) : tObjs.length = objs.length := by
  obtain ⟨rfl, -, -⟩ := preprocess_eq h
  exact List.length_map _

/-- `preprocess` on the variables of the problem: its three results, and the
invariant of its fold. Every main theorem starts from this. -/
theorem genInv_preprocess {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint}
    {ts : List VarTransform}
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts)) :
    tObjs = transformObjectives ts objs ∧ tCs = transformConstraints ts cs ∧
      ∃ nf, GenInv dm.unVarDomainMap objs cs ((collectAllVars objs cs).max?.getD 0 + 1)
        (collectAllVars objs cs).toList ts nf := by
  obtain ⟨rfl, rfl, rfl⟩ := preprocess_eq h
  exact ⟨rfl, rfl, _, genInv_foldr dm.unVarDomainMap
    (fun w hw => Nat.lt_succ_of_le (le_max?_getD ((mem_collectAllVars objs cs w).mpr hw)))
    (nodup_toList_treeSet _)
    (fun u hu => (mem_collectAllVars objs cs u).mp (TreeSet.mem_toList.mp hu))⟩

end Fold

/-! ## The main theorems

About `preprocess` as `twoPhaseSimplex` calls it, with the equation that binds
its three results as the only hypothesis. -/

section Main

variable {dm : VarDomainMap} {objs : List ObjectiveFunction} {cs : List PolyConstraint}
  {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint} {ts : List VarTransform}

/-- **Decode.** A feasible point of the transformed problem decodes to a
feasible point of the caller's problem. This is the field `feasible` of
`Sound`, given a feasible point of the transformed problem. -/
theorem feasible_decode (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {y : Assignment} (hy : FeasibleNonneg tObjs tCs y) : Feasible dm objs cs (decode ts y) := by
  obtain ⟨rfl, rfl, nf, inv⟩ := genInv_preprocess h
  obtain ⟨hb, hcs⟩ := (holds_transformConstraints inv.fresh y).mp hy.1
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
  obtain ⟨rfl, rfl, nf, inv⟩ := genInv_preprocess h
  exact value_decode inv.fresh hobj y

/-- **Encode.** Every feasible point of the caller's problem is, on the
mentioned variables, the decoding of a feasible point of the transformed
problem. The two points then have the same value of every objective of the
list (`value_congr_of_mentions`). -/
theorem exists_feasibleNonneg_decode_eq
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {x : Assignment} (hx : Feasible dm objs cs x) :
    ∃ y, FeasibleNonneg tObjs tCs y ∧ ∀ var, Mentions objs cs var → decode ts y var = x var := by
  obtain ⟨rfl, rfl, nf, inv⟩ := genInv_preprocess h
  have hmem : ∀ var, Mentions objs cs var → var ∈ (collectAllVars objs cs).toList :=
    fun var hvar => TreeSet.mem_toList.mpr ((mem_collectAllVars objs cs var).mpr hvar)
  have hlt : ∀ var, Mentions objs cs var → var < (collectAllVars objs cs).max?.getD 0 + 1 :=
    fun var hvar => Nat.lt_succ_of_le (le_max?_getD ((mem_collectAllVars objs cs var).mpr hvar))
  obtain ⟨y, hb, hnn, hd, _⟩ := inv.exists_decode_eq x (fun v hv =>
    hx.2 v ((mem_collectAllVars objs cs v).mp (TreeSet.mem_toList.mp hv)))
  refine ⟨y, ⟨?_, ?_⟩, fun var hvar => hd var (hlt var hvar)⟩
  · refine (holds_transformConstraints inv.fresh y).mpr ⟨hb, fun c hc => ?_⟩
    exact (holds_congr c x (decode ts y)
      (fun var hvar => (hd var (hlt var (Or.inr ⟨c, hc, hvar⟩))).symm)).mp (hx.1 c hc)
  · intro w hw
    by_cases hwb : w < (collectAllVars objs cs).max?.getD 0 + 1
    · by_cases hwm : w ∈ (collectAllVars objs cs).toList
      · exact hnn w hw (Or.inl hwm)
      · exact absurd (hmem w ((inv.mentions_iff w hwm hwb).mp hw)) hwm
    · exact hnn w hw (Or.inr (Nat.le_of_not_lt hwb))

/-- **The map level.** On every mentioned variable, the map
`unapplyTransformsToVarMap` computes stands for the decoded assignment. It
holds for every map `m`, including one with keys that are no variable of the
transformed problem, such as the objective variable. -/
theorem assignmentOf_unapplyTransformsToVarMap
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    (m : VarLitMap) {var : Var} (hvar : Mentions objs cs var) :
    assignmentOf (unapplyTransformsToVarMap ts m) var = decode ts (assignmentOf m) var := by
  obtain ⟨rfl, rfl, nf, inv⟩ := genInv_preprocess h
  exact inv.unapply m (assignmentOf m) (fun _ _ => rfl) var
    (Nat.lt_succ_of_le (le_max?_getD ((mem_collectAllVars objs cs var).mpr hvar)))

/-- **Freshness.** A variable of the transformed problem is a variable of the
caller's problem or an id above all of them. -/
theorem mentions_of_mentions_preprocess
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {w : Var} (hw : Mentions tObjs tCs w) :
    Mentions objs cs w ∨ (collectAllVars objs cs).max?.getD 0 < w := by
  obtain ⟨rfl, rfl, nf, inv⟩ := genInv_preprocess h
  by_cases hwb : w < (collectAllVars objs cs).max?.getD 0 + 1
  · by_cases hwm : w ∈ (collectAllVars objs cs).toList
    · exact Or.inl ((mem_collectAllVars objs cs w).mp (TreeSet.mem_toList.mp hwm))
    · exact Or.inl ((inv.mentions_iff w hwm hwb).mp hw)
  · exact Or.inr (Nat.lt_of_succ_le (Nat.le_of_not_lt hwb))

/-- **Not replaced.** A variable of the caller's problem that the transformed
problem still mentions was not substituted: its lower bound is 0. -/
theorem lowerBound_of_mentions_preprocess
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {w : Var} (hw : Mentions tObjs tCs w) (hw' : Mentions objs cs w) :
    (dm.domainOf w).lowerBound = some 0 := by
  obtain ⟨rfl, rfl, nf, inv⟩ := genInv_preprocess h
  exact inv.lowerBound_of_mentions w
    (TreeSet.mem_toList.mpr ((mem_collectAllVars objs cs w).mpr hw')) hw

end Main

/-! ## `postprocess` and the transport of the answers

`twoPhaseSimplex` optimises each pair `(obj, tObj)` of `objs.zip tObjs` and
applies `postprocess` to the outcome. These theorems carry "no feasible
point", "optimal" and "unbounded" from the transformed problem to the
caller's. Maximising and minimising are not told apart: the transforms keep
the direction, and the constant is the same on both sides of a comparison. -/

section Transport

variable {dm : VarDomainMap} {objs : List ObjectiveFunction} {cs : List PolyConstraint}
  {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint} {ts : List VarTransform}

/-- A pair of a list zipped with its image under `f` is an element and its
image. About core's `List.zip`; its one use is `of_mem_zip_preprocess`. -/
theorem mem_zip_map {α β : Type} {f : α → β} {l : List α} {a : α} {b : β}
    (h : (a, b) ∈ l.zip (l.map f)) : a ∈ l ∧ b = f a := by
  induction l with
  | nil => simp only [List.map_nil, List.zip_nil_right, List.not_mem_nil] at h
  | cons x xs ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨List.mem_cons_self, rfl⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩

/-- The pairs `twoPhaseSimplex` optimises: an objective of the caller and its
transform. -/
theorem of_mem_zip_preprocess
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj tObj : ObjectiveFunction} (hpair : (obj, tObj) ∈ objs.zip tObjs) :
    obj ∈ objs ∧ tObj = ts.foldr applyTransformToObjective obj := by
  obtain ⟨rfl, -, -⟩ := preprocess_eq h
  exact mem_zip_map hpair

/-- **Infeasible.** If the transformed problem has no feasible point, neither
has the caller's. This is the field `infeasible` of `Sound`. -/
theorem not_feasible_of_preprocess
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    (hno : ∀ y, ¬ FeasibleNonneg tObjs tCs y) (x : Assignment) : ¬ Feasible dm objs cs x := by
  intro hx
  obtain ⟨y, hy, _⟩ := exists_feasibleNonneg_decode_eq h hx
  exact hno y hy

/-- **Optimal.** An optimal point of the transformed problem, for the
transform of an objective, decodes to an optimal point of the caller's problem
for that objective: decode the optimum, encode the competitor, and compare
through the constant. -/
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
  by_cases hmax : isMax obj = true <;> simp only [hmax, ↓reduceIte] at hbest ⊢ <;> grind

/-- **Unbounded.** If the transformed problem is unbounded for the transform
of an objective, the caller's problem is unbounded for that objective: a bound
is moved by the constant, and the witness is decoded. This is the field
`unbounded` of `Sound`. -/
theorem isUnbounded_of_preprocess
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj tObj : ObjectiveFunction} (hpair : (obj, tObj) ∈ objs.zip tObjs)
    (hu : IsUnboundedNonneg tObjs tCs tObj) : IsUnbounded dm objs cs obj := by
  obtain ⟨hobj, rfl⟩ := of_mem_zip_preprocess h hpair
  intro bound
  obtain ⟨y, hy, hbeat⟩ := hu (bound - obj.value (decode ts (fun _ => 0)))
  refine ⟨decode ts y, feasible_decode h hy, ?_⟩
  rw [beats_iff] at hbeat ⊢
  rw [isMax_foldr_applyTransformToObjective] at hbeat
  rw [value_decode_preprocess h hobj y]
  by_cases hmax : isMax obj = true <;> simp only [hmax, ↓reduceIte] at hbeat ⊢ <;> grind

/-- **`postprocess`, optimal.** What `twoPhaseSimplex` reports for an optimal
point of the transformed problem is optimal for the caller's problem, and its
keys are mentioned variables. `postprocess_eq_optimal` is the form to apply
when the reported outcome is already at hand. -/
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

/-- **`postprocess`, optimal, with the reported outcome as a hypothesis.** The
form the assembly applies: the outcome `twoPhaseSimplex` reports is given, not
produced. These are the fields `optimal` and `keys` of `Sound`. -/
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

/-- **`postprocess`, unbounded.** `postprocess` leaves "unbounded" as it is. -/
theorem postprocess_unbounded (vars : TreeSet Var) (ts : List VarTransform) :
    postprocess vars ts .unbounded = .unbounded := rfl

end Transport

end Linear.Simplex
