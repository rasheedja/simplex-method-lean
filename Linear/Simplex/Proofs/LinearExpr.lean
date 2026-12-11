import Linear.Simplex.SpecSanity
import Linear.Simplex.Proofs.MapLemmas

/-!
# Linear expressions: what an edit of the map does to the value

The specification talks about the value of a coefficient map,
`evalLinear expr x`, which `Spec.lean` defines as a fold. The solver never
touches that fold: it edits maps with `insert`, `erase`, `map`, `filter`,
`alter` and the `Util.lean` stand-ins. This file proves, once, how `evalLinear`
responds to each of those edits. A later proof should not unfold `evalLinear`
or a `Util` stand-in; a proof about a fold over the entries of an expression
uses `foldr_eq_add_evalLinear` or `evalLinear_eq_sum`.

## The design

`coeff expr v` is the coefficient of `v` in `expr`, 0 when `v` is not a key.
`evalLinear` depends on the map only through `coeff`
(`evalLinear_congr_coeff`), so a key with coefficient 0 and an absent key are
the same thing to every lemma here. That is the freedom the solver uses.

Every "value under an edit" lemma is proved in two steps:

1. compute `coeff` of the edited map pointwise (the `coeff_*` lemmas);
2. conclude with one of the four coefficientwise lemmas
   `evalLinear_congr_coeff`, `evalLinear_add_of_coeff`,
   `evalLinear_mul_of_coeff`, `evalLinear_single_of_coeff`.

A new edit lemma should be proved the same way. The four lemmas come from the
spine `evalLinear_eq_sum_range`: `Var` is `Nat`, so for `n` above every key
(`keyBound`) the value is a sum over `List.range n`, and several expressions
can be put over one common range.

## Contents

* Sums of rationals over a list (core has no such lemmas for `Rat`).
* `coeff`, and how to get it from a lookup `expr[v]?`.
* `coeff` of each edit.
* The spine and the four coefficientwise lemmas, with the lemmas that give the
  sign of a value from the signs of its terms.
* The value under each edit.
* The value under a change of assignment.
* `assignmentOf`.
* Folds and tests over the entries of an expression (`foldr`, `toList.all`,
  `minKey?` of a `filter`).
* Constraints and objectives: `Holds`, `NoWorse` and `Beats` read through
  `constraintKind`, `lhs`, `rhs` and `isMax`, and `Holds` under a change of
  assignment.

## Conventions

* Names follow `Std`: `coeff_insert`, `evalLinear_erase`, ... The lemmas are in
  `namespace Linear.Simplex` under plain names. Three of them share a name with
  an older, weaker lemma of `SpecSanity`: `evalLinear_empty`,
  `evalLinear_insert`, `evalLinear_congr`. Files under `Proofs/` do not
  `open SpecSanity`, so the plain name always means the lemma of this file.
* A lemma is `@[simp]` when it rewrites an edited map, or `assignmentOf` of
  one, into the unedited map, and has no hypothesis. Lemmas with a hypothesis,
  the spine, the coefficientwise lemmas and the lemmas about a change of
  assignment are not `simp`; name them.
* Arithmetic on `Rat` is closed by `grind` or by a named `Rat.*` lemma. `simp`
  has only `mul_one`, `one_mul`, `mul_zero`, `zero_mul` and `neg_neg` for
  `Rat`; it does not close `c + 0 = c`. `decide` does not evaluate `Rat`
  arithmetic.
-/

namespace Linear.Simplex

set_option autoImplicit false

universe u v w x

open Std

/-! ## Sums of rationals over a list

Core has `List.sum_cons` and `List.sum_append` and nothing else usable on
`Rat`. `SpecSanity.perm_sum_eq` (a permutation does not change the sum) belongs
with these and is used under its qualified name. -/

section Sums

variable {α : Type u}

/-- A sum of sums, split. For a sum over rows in which every row contributes
two things, such as a constant and the value of an expression. -/
theorem sum_map_add (l : List α) (f g : α → SimplexNum) :
    (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => exact (Rat.add_zero 0).symm
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; grind

/-- A constant factor comes out of a sum. -/
theorem sum_map_mul_left (l : List α) (k : SimplexNum) (f : α → SimplexNum) :
    (l.map (fun a => k * f a)).sum = k * (l.map f).sum := by
  induction l with
  | nil => exact (Rat.mul_zero k).symm
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; grind

/-- A sign comes out of a sum. `createArtificialObjectiveRow` sums negated
rows. -/
theorem sum_map_neg (l : List α) (f : α → SimplexNum) :
    (l.map (fun a => -f a)).sum = -(l.map f).sum := by
  have hfun : (fun a => -f a) = (fun a => -1 * f a) := by
    funext a
    grind
  rw [hfun, sum_map_mul_left]
  grind

/-- A sum of non-negative terms is non-negative. -/
theorem sum_map_nonneg (l : List α) (f : α → SimplexNum) (h : ∀ a ∈ l, 0 ≤ f a) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => exact Rat.le_refl
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, List.sum_cons]
    grind

/-- A sum of zeros is zero. -/
theorem sum_map_eq_zero (l : List α) (f : α → SimplexNum) (h : ∀ a ∈ l, f a = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, h a List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    exact Rat.add_zero 0

/-- A sum of non-negative terms is zero only when every term is. A zero
phase-one objective forces every artificial variable to zero this way. -/
theorem sum_map_eq_zero_iff_of_nonneg (l : List α) (f : α → SimplexNum)
    (h : ∀ a ∈ l, 0 ≤ f a) : (l.map f).sum = 0 ↔ ∀ a ∈ l, f a = 0 := by
  constructor
  · induction l with
    | nil =>
      intro _ a ha
      cases ha
    | cons b l ih =>
      intro hs a ha
      have h1 := h b List.mem_cons_self
      have h2 := sum_map_nonneg l f (fun c hc => h c (List.mem_cons_of_mem _ hc))
      simp only [List.map_cons, List.sum_cons] at hs
      rcases List.mem_cons.mp ha with rfl | ha
      · grind
      · exact ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) (by grind) a ha
  · exact sum_map_eq_zero l f

/-- A sum with one nonzero term, over a list without duplicates, is that term. -/
theorem sum_map_single [DecidableEq α] (l : List α) (hnd : l.Nodup) (w : α) (hw : w ∈ l)
    (c : SimplexNum) : (l.map (fun a => if a = w then c else 0)).sum = c := by
  induction l with
  | nil => cases hw
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons]
    by_cases ha : a = w
    · subst ha
      have hzero : (l.map (fun b => if b = a then c else 0)).sum = 0 := by
        apply sum_map_eq_zero
        intro b hb
        have hne : b ≠ a := fun e => hnd.1 (e ▸ hb)
        simp only [hne, ↓reduceIte]
      rw [hzero]
      simp only [↓reduceIte]
      exact Rat.add_zero c
    · have hw' : w ∈ l := by
        rcases List.mem_cons.mp hw with h | h
        · exact absurd h.symm ha
        · exact h
      rw [ih hnd.2 hw']
      simp only [ha, ↓reduceIte]
      exact Rat.zero_add c

/-- Summing over a longer list without duplicates gives the same value when the
extra elements contribute 0. This is what lets several expressions be summed
over one common list of variables. -/
theorem sum_map_eq_of_nodup_of_subset [DecidableEq α] (keys vars : List α) (f : α → SimplexNum)
    (hk : keys.Nodup) (hv : vars.Nodup) (hsub : ∀ k ∈ keys, k ∈ vars)
    (hz : ∀ v ∈ vars, v ∉ keys → f v = 0) : (vars.map f).sum = (keys.map f).sum := by
  have hperm := (List.filter_append_perm (fun v => decide (v ∈ keys)) vars).map f
  rw [← SpecSanity.perm_sum_eq hperm, List.map_append, List.sum_append]
  have hzero : ((vars.filter (fun v => !decide (v ∈ keys))).map f).sum = 0 := by
    apply sum_map_eq_zero
    intro v hv'
    rw [List.mem_filter] at hv'
    exact hz v hv'.1 (by
      simpa only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] using hv'.2)
  have hkeys : (vars.filter (fun v => decide (v ∈ keys))).Perm keys := by
    rw [List.perm_ext_iff_of_nodup (hv.sublist List.filter_sublist) hk]
    intro a
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsub a h, h⟩⟩
  rw [hzero, Rat.add_zero, SpecSanity.perm_sum_eq (hkeys.map f)]

end Sums

/-! ## `coeff`: the coefficient function -/

/-- The coefficient of `var` in the expression: 0 when absent. -/
def coeff (expr : VarLitMapSum) (var : Var) : SimplexNum := expr.getD var 0

/-- `coeff` as a lookup. The solver never calls `getD` on an expression; it
matches on `expr[v]?`. Prefer the two lemmas after this one when the result of
the lookup is known. -/
theorem coeff_eq_getElem?_getD (expr : VarLitMapSum) (v : Var) : coeff expr v = expr[v]?.getD 0 :=
  TreeMap.getD_eq_getD_getElem?

/-- In the `some c` branch of a match on `expr[v]?`, the coefficient is `c`. -/
theorem coeff_of_getElem?_eq_some {expr : VarLitMapSum} {v : Var} {c : SimplexNum}
    (h : expr[v]? = some c) : coeff expr v = c := by
  rw [coeff_eq_getElem?_getD, h, Option.getD_some]

/-- In the `none` branch of a match on `expr[v]?`, the coefficient is 0. -/
theorem coeff_of_getElem?_eq_none {expr : VarLitMapSum} {v : Var}
    (h : expr[v]? = none) : coeff expr v = 0 := by
  rw [coeff_eq_getElem?_getD, h, Option.getD_none]

/-- A variable that is not a key has coefficient 0. -/
theorem coeff_of_not_mem {expr : VarLitMapSum} {v : Var} (h : v ∉ expr) : coeff expr v = 0 :=
  TreeMap.getD_eq_fallback h

/-- A variable with a nonzero coefficient is a key. The converse fails: a key
may have coefficient 0. -/
theorem mem_of_coeff_ne_zero {expr : VarLitMapSum} {v : Var} (h : coeff expr v ≠ 0) : v ∈ expr :=
  Classical.byContradiction fun hv => h (coeff_of_not_mem hv)

/-- The lookup of a key, in terms of `coeff`. -/
theorem getElem?_eq_some_coeff {expr : VarLitMapSum} {v : Var} (h : v ∈ expr) :
    expr[v]? = some (coeff expr v) := by
  cases hc : expr[v]? with
  | none =>
    rw [TreeMap.mem_iff_isSome_getElem?, hc] at h
    cases h
  | some c => rw [coeff_of_getElem?_eq_some hc]

/-- The lookup of a variable with a nonzero coefficient, in terms of `coeff`:
such a variable is a key. This goes from a fact about a coefficient, such as
the `coeff row.varMapSum e < 0` of the ratio test, back to the lookup
`row.varMapSum[e]? = some c` that `pivot` matches on. -/
theorem getElem?_eq_some_coeff_of_coeff_ne_zero {expr : VarLitMapSum} {v : Var}
    (h : coeff expr v ≠ 0) : expr[v]? = some (coeff expr v) :=
  getElem?_eq_some_coeff (mem_of_coeff_ne_zero h)

/-! ## `coeff` of each edit -/

/-- The empty expression has all coefficients 0. -/
@[simp] theorem coeff_empty (v : Var) : coeff ∅ v = 0 := TreeMap.getD_emptyc

/-- `insert` sets one coefficient and leaves the others. -/
@[simp] theorem coeff_insert (expr : VarLitMapSum) (k v : Var) (c : SimplexNum) :
    coeff (expr.insert k c) v = if k = v then c else coeff expr v := by
  simp only [coeff, TreeMap.getD_insert, compare_eq_iff_eq]

/-- `erase` zeroes one coefficient and leaves the others. -/
@[simp] theorem coeff_erase (expr : VarLitMapSum) (k v : Var) :
    coeff (expr.erase k) v = if k = v then 0 else coeff expr v := by
  simp only [coeff, TreeMap.getD_erase, compare_eq_iff_eq]

/-- `map` applies the function to every coefficient, provided it sends 0 to 0.
Without `f 0 = 0` this is false at a variable that is not a key (take
`f c = c + 1` and `expr = ∅`); see `coeff_map'`. -/
theorem coeff_map (expr : VarLitMapSum) (f : SimplexNum → SimplexNum) (hf : f 0 = 0) (v : Var) :
    coeff (expr.map (fun _ c => f c)) v = f (coeff expr v) := by
  simp only [coeff_eq_getElem?_getD, TreeMap.getElem?_map]
  cases expr[v]? with
  | none => simp only [Option.map_none, Option.getD_none, hf]
  | some c => simp only [Option.map_some, Option.getD_some]

/-- `map` with any function: it is applied at the keys only. -/
theorem coeff_map' (expr : VarLitMapSum) (f : SimplexNum → SimplexNum) (v : Var) :
    coeff (expr.map (fun _ c => f c)) v = if v ∈ expr then f (coeff expr v) else 0 := by
  simp only [coeff_eq_getElem?_getD, TreeMap.getElem?_map, TreeMap.mem_iff_isSome_getElem?]
  cases expr[v]? with
  | none => simp only [Option.map_none, Option.getD_none, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte]
  | some c => simp only [Option.map_some, Option.getD_some, Option.isSome_some, ↓reduceIte]

/-- `filter` keeps a coefficient when the predicate holds of it, and zeroes it
otherwise. No membership test is needed: a variable that is not a key has
coefficient 0 on both branches. -/
@[simp] theorem coeff_filter (expr : VarLitMapSum) (p : Var → SimplexNum → Bool) (v : Var) :
    coeff (expr.filter p) v = if p v (coeff expr v) then coeff expr v else 0 := by
  simp only [coeff_eq_getElem?_getD, TreeMap.getElem?_filter']
  cases expr[v]? with
  | none => simp only [Option.filter_none, Option.getD_none, ite_self]
  | some c =>
    by_cases hp : p v c = true
    · simp only [Option.filter, Option.getD_some, hp, ↓reduceIte]
    · simp only [Option.filter, Option.getD_some, hp, Bool.false_eq_true, ↓reduceIte,
        Option.getD_none]

/-- `alter` replaces one coefficient by what the function makes of the old
lookup, and leaves the others. -/
@[simp] theorem coeff_alter (expr : VarLitMapSum) (k v : Var)
    (f : Option SimplexNum → Option SimplexNum) :
    coeff (expr.alter k f) v = if k = v then (f expr[k]?).getD 0 else coeff expr v := by
  simp only [coeff, TreeMap.getD_alter, compare_eq_iff_eq]

/-- `insertWith (· + ·)` adds to one coefficient. The solver writes the function
as `fun new old => new + old`, which is the same term. -/
@[simp] theorem coeff_insertWith_add (expr : VarLitMapSum) (k v : Var) (c : SimplexNum) :
    coeff (insertWith (· + ·) k c expr) v = coeff expr v + if k = v then c else 0 := by
  simp only [coeff_eq_getElem?_getD, getElem?_insertWith, compare_eq_iff_eq]
  by_cases h : k = v
  · subst h
    simp only [↓reduceIte, Option.getD_some]
    cases expr[k]? with
    | none => simp only [Option.elim_none, Option.getD_none]; grind
    | some old => simp only [Option.elim_some, Option.getD_some]; grind
  · simp only [h, ↓reduceIte]; grind

/-- `withoutKeys` zeroes the coefficients of the removed variables. -/
@[simp] theorem coeff_withoutKeys (expr : VarLitMapSum) (ks : TreeSet Var) (v : Var) :
    coeff (withoutKeys expr ks) v = if v ∈ ks then 0 else coeff expr v := by
  simp only [coeff_eq_getElem?_getD, getElem?_withoutKeys]
  split
  · rfl
  · rfl

/-- `restrictKeys` zeroes the coefficients of all but the kept variables. -/
@[simp] theorem coeff_restrictKeys (expr : VarLitMapSum) (ks : TreeSet Var) (v : Var) :
    coeff (restrictKeys expr ks) v = if v ∈ ks then coeff expr v else 0 := by
  simp only [coeff_eq_getElem?_getD, getElem?_restrictKeys]
  split
  · rfl
  · rfl

/-- `combineVarLitMapSums` adds coefficients. -/
@[simp] theorem coeff_combineVarLitMapSums (a b : VarLitMapSum) (v : Var) :
    coeff (combineVarLitMapSums a b) v = coeff a v + coeff b v := by
  simp only [coeff_eq_getElem?_getD, getElem?_combineVarLitMapSums]
  cases a[v]? <;> cases b[v]? <;> simp only [Option.getD_none, Option.getD_some] <;> grind

/-- The coefficients of a fold of `combineVarLitMapSums` from any starting map:
the form with the accumulator, which the induction behind `coeff_foldVarLitMap`
needs. -/
theorem coeff_foldl_combineVarLitMapSums (ms : List VarLitMap) (init : VarLitMap) (v : Var) :
    coeff (ms.foldl combineVarLitMapSums init) v = coeff init v + (ms.map (coeff · v)).sum := by
  induction ms generalizing init with
  | nil => exact (Rat.add_zero _).symm
  | cons m ms ih =>
    simp only [List.foldl_cons, ih, coeff_combineVarLitMapSums, List.map_cons, List.sum_cons]
    grind

/-- `foldVarLitMap` adds coefficients over the list. -/
@[simp] theorem coeff_foldVarLitMap (ms : List VarLitMap) (v : Var) :
    coeff (foldVarLitMap ms) v = (ms.map (coeff · v)).sum := by
  rw [foldVarLitMap, coeff_foldl_combineVarLitMapSums, coeff_empty, Rat.zero_add]

/-! ## The spine: `evalLinear` as a sum of `coeff * x`

`SpecSanity.evalLinear_eq_sum` says `evalLinear` is the sum of
`coefficient * x var` over the entries, `expr.toList`. It is exported below
under the plain name, because it is the lemma for a proof about `toList` of an
expression. The lemmas after it re-index that sum: over the keys, over any list
without duplicates that covers the keys, and over `List.range n`. -/

export SpecSanity (evalLinear_eq_sum)

/-- `evalLinear` as a sum over the keys, written with `coeff`. -/
theorem evalLinear_eq_sum_keys (expr : VarLitMapSum) (x : Assignment) :
    evalLinear expr x = (expr.keys.map (fun v => coeff expr v * x v)).sum := by
  rw [evalLinear_eq_sum, ← TreeMap.map_fst_toList_eq_keys, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  show p.2 * x p.1 = coeff expr p.1 * x p.1
  rw [coeff_of_getElem?_eq_some (TreeMap.mem_toList_iff_getElem?_eq_some.mp hp)]

/-- `evalLinear` as a sum over any list of variables that has no duplicates and
contains every key. The variables that are not keys contribute 0. -/
theorem evalLinear_eq_sum_of_nodup (expr : VarLitMapSum) (x : Assignment) (vars : List Var)
    (hv : vars.Nodup) (hsub : ∀ k, k ∈ expr → k ∈ vars) :
    evalLinear expr x = (vars.map (fun v => coeff expr v * x v)).sum := by
  rw [evalLinear_eq_sum_keys]
  symm
  apply sum_map_eq_of_nodup_of_subset _ _ _ TreeMap.nodup_keys hv
  · intro k hk
    exact hsub k (TreeMap.mem_keys.mp hk)
  · intro v _ hnot
    show coeff expr v * x v = 0
    rw [coeff_of_not_mem (fun h => hnot (TreeMap.mem_keys.mpr h)), Rat.zero_mul]

/-- A `foldl max` is at least its starting value. Auxiliary, for `lt_keyBound`. -/
theorem le_foldl_max (l : List Nat) (i : Nat) : i ≤ l.foldl max i := by
  induction l generalizing i with
  | nil => exact Nat.le_refl _
  | cons b l ih => rw [List.foldl_cons]; exact Nat.le_trans (Nat.le_max_left i b) (ih _)

/-- A `foldl max` is at least every element. Auxiliary, for `lt_keyBound`. -/
theorem le_foldl_max_of_mem (l : List Nat) (k init : Nat) (h : k ∈ l) : k ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases h
  | cons a l ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_trans (Nat.le_max_right init k) (le_foldl_max l _)
    · exact ih _ h

/-- A number above every key of the expression. `List.range n` covers the keys
of `expr` for every `n ≥ keyBound expr`, so the sum of the `keyBound`s of
several expressions gives one range that covers them all. -/
def keyBound (expr : VarLitMapSum) : Nat := expr.keys.foldl max 0 + 1

/-- Every key is below `keyBound`. -/
theorem lt_keyBound (expr : VarLitMapSum) (k : Var) (h : k ∈ expr) : k < keyBound expr :=
  Nat.lt_succ_of_le (le_foldl_max_of_mem _ k 0 (TreeMap.mem_keys.mpr h))

/-- The working form of the spine: `evalLinear` is the sum of `coeff * x` over
`0, …, n-1`, for any `n` at or above `keyBound expr`. Use it directly for a
statement about several expressions or several assignments that the
coefficientwise lemmas below do not cover. -/
theorem evalLinear_eq_sum_range (expr : VarLitMapSum) (x : Assignment) (n : Nat)
    (hn : keyBound expr ≤ n) :
    evalLinear expr x = ((List.range n).map (fun v => coeff expr v * x v)).sum :=
  evalLinear_eq_sum_of_nodup expr x _ List.nodup_range (fun k hk =>
    List.mem_range.mpr (Nat.lt_of_lt_of_le (lt_keyBound expr k hk) hn))

/-! ## The coefficientwise lemmas

`evalLinear` sees a map only through `coeff`. Each of these turns a pointwise
fact about coefficients into a fact about values; together they prove every
lemma of the next section. The last two do the same for signs: a pointwise
fact about the terms `coeff expr v * x v` gives the sign of the value. -/

/-- **The master lemma.** Expressions with the same coefficients have the same
value. A key with coefficient 0 and an absent key are not told apart. -/
theorem evalLinear_congr_coeff (a b : VarLitMapSum) (x : Assignment)
    (h : ∀ var, coeff a var = coeff b var) : evalLinear a x = evalLinear b x := by
  rw [evalLinear_eq_sum_range a x (keyBound a + keyBound b) (Nat.le_add_right ..),
    evalLinear_eq_sum_range b x (keyBound a + keyBound b) (Nat.le_add_left ..)]
  simp only [h]

/-- If the coefficients of `c` are the sums of those of `a` and `b`, its value
is the sum of their values. -/
theorem evalLinear_add_of_coeff (a b c : VarLitMapSum) (x : Assignment)
    (h : ∀ var, coeff c var = coeff a var + coeff b var) :
    evalLinear c x = evalLinear a x + evalLinear b x := by
  rw [evalLinear_eq_sum_range a x (keyBound a + keyBound b + keyBound c) (by omega),
    evalLinear_eq_sum_range b x (keyBound a + keyBound b + keyBound c) (by omega),
    evalLinear_eq_sum_range c x (keyBound a + keyBound b + keyBound c) (by omega), ← sum_map_add]
  congr 1
  apply List.map_congr_left
  intro v _
  rw [h v, Rat.add_mul]

/-- If the coefficients of `b` are `k` times those of `a`, its value is `k`
times the value of `a`. -/
theorem evalLinear_mul_of_coeff (a b : VarLitMapSum) (k : SimplexNum) (x : Assignment)
    (h : ∀ var, coeff b var = k * coeff a var) : evalLinear b x = k * evalLinear a x := by
  rw [evalLinear_eq_sum_range a x (keyBound a + keyBound b) (Nat.le_add_right ..),
    evalLinear_eq_sum_range b x (keyBound a + keyBound b) (Nat.le_add_left ..), ← sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro v _
  rw [h v, Rat.mul_assoc]

/-- If `a` has coefficient `c` at `w` and 0 elsewhere, its value is `c * x w`. -/
theorem evalLinear_single_of_coeff (a : VarLitMapSum) (w : Var) (c : SimplexNum) (x : Assignment)
    (h : ∀ var, coeff a var = if var = w then c else 0) : evalLinear a x = c * x w := by
  rw [evalLinear_eq_sum_range a x (keyBound a + (w + 1)) (Nat.le_add_right ..)]
  have hterm : (fun v => coeff a v * x v) = (fun v => if v = w then c * x w else 0) := by
    funext v
    rw [h v]
    by_cases hv : v = w
    · simp only [hv, ↓reduceIte]
    · simp only [hv, ↓reduceIte, Rat.zero_mul]
  rw [hterm]
  exact sum_map_single _ List.nodup_range w (List.mem_range.mpr (by omega)) _

/-- The empty expression has value 0. (`SpecSanity.evalLinear_empty` is the
same for any map with `isEmpty`.) -/
@[simp] theorem evalLinear_empty (x : Assignment) : evalLinear ∅ x = 0 :=
  SpecSanity.evalLinear_empty _ (by rfl) x

/-- An expression whose coefficients are all 0 has value 0, whatever its keys.
With `toList_all_eq_zero_iff` this is what `isConstantConstraint` means. -/
theorem evalLinear_eq_zero_of_coeff (expr : VarLitMapSum) (x : Assignment)
    (h : ∀ v, coeff expr v = 0) : evalLinear expr x = 0 := by
  rw [evalLinear_congr_coeff expr ∅ x (fun v => by rw [h, coeff_empty]), evalLinear_empty]

/-- The value is non-negative when every term `coeff expr v * x v` is. -/
theorem evalLinear_nonneg (expr : VarLitMapSum) (x : Assignment)
    (h : ∀ v, 0 ≤ coeff expr v * x v) : 0 ≤ evalLinear expr x := by
  rw [evalLinear_eq_sum_range expr x _ (Nat.le_refl _)]
  exact sum_map_nonneg _ _ (fun v _ => h v)

/-- The value is non-positive when every term `coeff expr v * x v` is. This is
optimality in `simplexPivot`: with no positive coefficient in the objective
row, the row's value is at most 0 at every non-negative assignment. -/
theorem evalLinear_nonpos (expr : VarLitMapSum) (x : Assignment)
    (h : ∀ v, coeff expr v * x v ≤ 0) : evalLinear expr x ≤ 0 := by
  rw [evalLinear_eq_sum_range expr x _ (Nat.le_refl _)]
  have hneg := sum_map_nonneg (List.range (keyBound expr)) (fun v => -(coeff expr v * x v))
    (fun v _ => by have := h v; grind)
  rw [sum_map_neg] at hneg
  grind

section PositiveTerm

/-- An expression with a positive value has a positive term. The
contrapositive of `evalLinear_nonpos`. In the termination proof
(`Proofs/Bland.lean`) the expression is an objective row and `x` the direction
of a ray, and the positive term names the variable the argument goes on
with. -/
theorem exists_mul_pos_of_evalLinear_pos (expr : VarLitMapSum) (x : Assignment)
    (h : 0 < evalLinear expr x) : ∃ v, 0 < coeff expr v * x v :=
  Classical.byContradiction fun hno =>
    Rat.not_le.mpr h (evalLinear_nonpos expr x fun v =>
      Rat.not_lt.mp fun hv => hno ⟨v, hv⟩)

end PositiveTerm

/-! ## The value under each edit -/

/-- The expression with one term. `applyTransformToConstraints` builds
`(∅ : VarLitMapSum).insert v 1`. -/
@[simp high] theorem evalLinear_singleton (v : Var) (c : SimplexNum) (x : Assignment) :
    evalLinear ((∅ : VarLitMapSum).insert v c) x = c * x v := by
  apply evalLinear_single_of_coeff
  intro u
  rw [coeff_insert, coeff_empty]
  by_cases h : v = u
  · subst h; simp only [↓reduceIte]
  · simp only [h, Ne.symm h, ↓reduceIte]

/-- `insert` replaces the coefficient of `v` by `c`. There is no hypothesis:
the formula covers a new key and an overwritten one.
(`SpecSanity.evalLinear_insert` is the case `v ∉ expr`.) -/
@[simp] theorem evalLinear_insert (expr : VarLitMapSum) (v : Var) (c : SimplexNum)
    (x : Assignment) :
    evalLinear (expr.insert v c) x = evalLinear expr x + (c - coeff expr v) * x v := by
  rw [← evalLinear_singleton v (c - coeff expr v) x]
  apply evalLinear_add_of_coeff
  intro u
  rw [coeff_insert, coeff_insert, coeff_empty]
  by_cases h : v = u
  · subst h; simp only [↓reduceIte]; grind
  · simp only [h, ↓reduceIte]; grind

/-- `insert` of a variable that is not a key adds one term. This is the case of
a fresh slack or artificial variable. -/
theorem evalLinear_insert_of_not_mem (expr : VarLitMapSum) (v : Var) (c : SimplexNum)
    (x : Assignment) (h : v ∉ expr) :
    evalLinear (expr.insert v c) x = evalLinear expr x + c * x v := by
  rw [evalLinear_insert, coeff_of_not_mem h]; grind

/-- `erase` removes the term of `v`. -/
@[simp] theorem evalLinear_erase (expr : VarLitMapSum) (v : Var) (x : Assignment) :
    evalLinear (expr.erase v) x = evalLinear expr x - coeff expr v * x v := by
  have hsplit : evalLinear expr x = evalLinear (expr.erase v) x
      + evalLinear ((∅ : VarLitMapSum).insert v (coeff expr v)) x := by
    apply evalLinear_add_of_coeff
    intro u
    rw [coeff_erase, coeff_insert, coeff_empty]
    by_cases h : v = u
    · subst h; simp only [↓reduceIte]; grind
    · simp only [h, ↓reduceIte]; grind
  rw [hsplit, evalLinear_singleton]; grind

/-- `erase` of a variable that is not a key changes nothing. -/
theorem evalLinear_erase_of_not_mem (expr : VarLitMapSum) (v : Var) (x : Assignment)
    (h : v ∉ expr) : evalLinear (expr.erase v) x = evalLinear expr x := by
  rw [evalLinear_erase, coeff_of_not_mem h]; grind

/-- The general `map` lemma: mapping with any function that is multiplication
by `k` multiplies the value by `k`. Use it when the solver maps with a named
function (`pivotEnteringRow` does); the lemmas after it are the instances for
the lambdas the solver writes out. -/
theorem evalLinear_map_of_linear (expr : VarLitMapSum) (f : SimplexNum → SimplexNum)
    (k : SimplexNum) (hf : ∀ c, f c = k * c) (x : Assignment) :
    evalLinear (expr.map (fun _ c => f c)) x = k * evalLinear expr x := by
  apply evalLinear_mul_of_coeff
  intro v
  rw [coeff_map _ _ (by rw [hf, Rat.mul_zero]), hf]

/-- Scaling every coefficient from the left scales the value. -/
@[simp] theorem evalLinear_map_mul_left (expr : VarLitMapSum) (k : SimplexNum) (x : Assignment) :
    evalLinear (expr.map (fun _ c => k * c)) x = k * evalLinear expr x :=
  evalLinear_map_of_linear expr _ k (fun _ => rfl) x

/-- Scaling every coefficient from the right scales the value. -/
@[simp] theorem evalLinear_map_mul_right (expr : VarLitMapSum) (k : SimplexNum) (x : Assignment) :
    evalLinear (expr.map (fun _ c => c * k)) x = evalLinear expr x * k := by
  rw [evalLinear_map_of_linear expr _ k (fun c => Rat.mul_comm c k) x, Rat.mul_comm]

/-- Dividing every coefficient divides the value. There is no `k ≠ 0`
hypothesis: in Lean `c / 0 = 0`, on both sides. -/
@[simp] theorem evalLinear_map_div (expr : VarLitMapSum) (k : SimplexNum) (x : Assignment) :
    evalLinear (expr.map (fun _ c => c / k)) x = evalLinear expr x / k := by
  rw [evalLinear_map_of_linear expr _ k⁻¹ (fun c => by rw [Rat.div_def, Rat.mul_comm]) x,
    Rat.div_def, Rat.mul_comm]

/-- Negating every coefficient negates the value. -/
@[simp] theorem evalLinear_map_neg (expr : VarLitMapSum) (x : Assignment) :
    evalLinear (expr.map (fun _ c => -c)) x = -evalLinear expr x := by
  rw [evalLinear_map_of_linear expr _ (-1) (fun c => by grind) x]; grind

/-- Negating and dividing every coefficient, as `tableauInDictionaryForm` does.
There is no `k ≠ 0` hypothesis: in Lean `c / 0 = 0`, on both sides. -/
@[simp] theorem evalLinear_map_neg_div (expr : VarLitMapSum) (k : SimplexNum) (x : Assignment) :
    evalLinear (expr.map (fun _ c => (-c) / k)) x = -evalLinear expr x / k := by
  rw [evalLinear_map_of_linear expr _ (-k⁻¹) (fun c => by rw [Rat.div_def]; grind) x,
    Rat.div_def]; grind

/-- Mapping with the identity changes nothing. `simp` rewrites `c * 1` and
`1 * c` inside a `map` lambda to `c` before the `map` lemmas above can match;
this lemma takes over from there. -/
@[simp] theorem evalLinear_map_id (expr : VarLitMapSum) (x : Assignment) :
    evalLinear (expr.map (fun _ c => c)) x = evalLinear expr x := by
  rw [evalLinear_map_of_linear expr (fun c => c) 1 (fun c => (Rat.one_mul c).symm) x, Rat.one_mul]

/-- Mapping every coefficient to 0 gives value 0. `simp` rewrites `c * 0` and
`0 * c` inside a `map` lambda to `0` before the `map` lemmas above can match;
this lemma takes over from there. -/
@[simp] theorem evalLinear_map_zero (expr : VarLitMapSum) (x : Assignment) :
    evalLinear (expr.map (fun _ _ => 0)) x = 0 := by
  rw [evalLinear_map_of_linear expr (fun _ => 0) 0 (fun c => (Rat.zero_mul c).symm) x,
    Rat.zero_mul]

/-- `combineVarLitMapSums` adds values. -/
@[simp] theorem evalLinear_combineVarLitMapSums (a b : VarLitMapSum) (x : Assignment) :
    evalLinear (combineVarLitMapSums a b) x = evalLinear a x + evalLinear b x :=
  evalLinear_add_of_coeff a b _ x (coeff_combineVarLitMapSums a b)

/-- The value of a fold of `combineVarLitMapSums` from any starting map: the
form with the accumulator, which the induction behind
`evalLinear_foldVarLitMap` needs. -/
theorem evalLinear_foldl_combineVarLitMapSums (ms : List VarLitMap) (init : VarLitMap)
    (x : Assignment) :
    evalLinear (ms.foldl combineVarLitMapSums init) x
      = evalLinear init x + (ms.map (evalLinear · x)).sum := by
  induction ms generalizing init with
  | nil => exact (Rat.add_zero _).symm
  | cons m ms ih =>
    simp only [List.foldl_cons, ih, evalLinear_combineVarLitMapSums, List.map_cons, List.sum_cons]
    grind

/-- `foldVarLitMap` adds values over the list. -/
@[simp] theorem evalLinear_foldVarLitMap (ms : List VarLitMap) (x : Assignment) :
    evalLinear (foldVarLitMap ms) x = (ms.map (evalLinear · x)).sum := by
  rw [foldVarLitMap, evalLinear_foldl_combineVarLitMapSums, evalLinear_empty, Rat.zero_add]

/-- `insertWith (· + ·)` adds one term. The solver writes the function as
`fun new old => new + old`, which is the same term. -/
@[simp] theorem evalLinear_insertWith_add (expr : VarLitMapSum) (v : Var) (c : SimplexNum)
    (x : Assignment) :
    evalLinear (insertWith (· + ·) v c expr) x = evalLinear expr x + c * x v := by
  rw [← evalLinear_singleton v c x]
  apply evalLinear_add_of_coeff
  intro u
  rw [coeff_insertWith_add, coeff_insert, coeff_empty]

/-- An expression is the part without the keys `ks` plus the part with them. -/
theorem evalLinear_withoutKeys_add_restrictKeys (expr : VarLitMapSum) (ks : TreeSet Var)
    (x : Assignment) :
    evalLinear expr x = evalLinear (withoutKeys expr ks) x + evalLinear (restrictKeys expr ks) x := by
  apply evalLinear_add_of_coeff
  intro v
  rw [coeff_withoutKeys, coeff_restrictKeys]
  by_cases h : v ∈ ks
  · simp only [h, ↓reduceIte]; grind
  · simp only [h, ↓reduceIte]; grind

/-- Removing variables whose coefficients are 0 does not change the value. -/
theorem evalLinear_withoutKeys_of_coeff_eq_zero (expr : VarLitMapSum) (ks : TreeSet Var)
    (x : Assignment) (h : ∀ v ∈ ks, coeff expr v = 0) :
    evalLinear (withoutKeys expr ks) x = evalLinear expr x := by
  apply evalLinear_congr_coeff
  intro v
  rw [coeff_withoutKeys]
  by_cases hv : v ∈ ks
  · simp only [hv, ↓reduceIte, h v hv]
  · simp only [hv, ↓reduceIte]

/-! ## The value under a change of assignment -/

/-- The value depends on the assignment only at the variables with a nonzero
coefficient. (`SpecSanity.evalLinear_congr` asks for agreement at every key;
that form is `evalLinear_congr_of_mem`.) -/
theorem evalLinear_congr (expr : VarLitMapSum) (x y : Assignment)
    (h : ∀ v, coeff expr v ≠ 0 → x v = y v) : evalLinear expr x = evalLinear expr y := by
  rw [evalLinear_eq_sum_range expr x _ (Nat.le_refl _),
    evalLinear_eq_sum_range expr y _ (Nat.le_refl _)]
  congr 1
  apply List.map_congr_left
  intro v _
  by_cases hc : coeff expr v = 0
  · rw [hc, Rat.zero_mul, Rat.zero_mul]
  · rw [h v hc]

/-- Assignments that agree at every key of the expression give the same value. -/
theorem evalLinear_congr_of_mem (expr : VarLitMapSum) (x y : Assignment)
    (h : ∀ v, v ∈ expr → x v = y v) : evalLinear expr x = evalLinear expr y :=
  evalLinear_congr expr x y (fun v hv => h v (mem_of_coeff_ne_zero hv))

/-- Every expression has value 0 at the zero assignment. -/
theorem evalLinear_zero (expr : VarLitMapSum) : evalLinear expr (fun _ => 0) = 0 := by
  rw [evalLinear_eq_sum]
  apply sum_map_eq_zero
  intro p _
  exact Rat.mul_zero _

/-- The part of an expression on the variables `ks` has value 0 when the
assignment is 0 on `ks`. -/
theorem evalLinear_restrictKeys_of_assignment_eq_zero (expr : VarLitMapSum) (ks : TreeSet Var)
    (x : Assignment) (h : ∀ v ∈ ks, x v = 0) : evalLinear (restrictKeys expr ks) x = 0 := by
  rw [evalLinear_congr (restrictKeys expr ks) x (fun _ => 0), evalLinear_zero]
  intro v hv
  apply h v
  rw [coeff_restrictKeys] at hv
  exact Classical.byContradiction fun hmem => hv (by simp only [hmem, ↓reduceIte])

/-- Removing variables that the assignment sets to 0 does not change the value.
This is how the artificial variables leave the rows after phase one. -/
theorem evalLinear_withoutKeys_of_assignment_eq_zero (expr : VarLitMapSum) (ks : TreeSet Var)
    (x : Assignment) (h : ∀ v ∈ ks, x v = 0) :
    evalLinear (withoutKeys expr ks) x = evalLinear expr x := by
  rw [evalLinear_withoutKeys_add_restrictKeys expr ks x,
    evalLinear_restrictKeys_of_assignment_eq_zero expr ks x h]
  exact (Rat.add_zero _).symm

/-- The value is linear in the assignment: moving from `x` by `t` times the
direction `d` moves the value by `t` times the value at `d`. The unboundedness
proof walks along such a ray. -/
theorem evalLinear_add_mul (expr : VarLitMapSum) (x d : Assignment) (t : SimplexNum) :
    evalLinear expr (fun v => x v + t * d v) = evalLinear expr x + t * evalLinear expr d := by
  simp only [evalLinear_eq_sum, ← sum_map_mul_left, ← sum_map_add]
  congr 1
  apply List.map_congr_left
  intro p _
  grind

/-- Changing the assignment at one variable `w` changes the value by the
coefficient of `w` times the change. -/
theorem evalLinear_update (expr : VarLitMapSum) (x : Assignment) (w : Var) (a : SimplexNum) :
    evalLinear expr (fun v => if v = w then a else x v)
      = evalLinear expr x + coeff expr w * (a - x w) := by
  rw [evalLinear_eq_sum_range expr _ (keyBound expr + (w + 1)) (Nat.le_add_right ..),
    evalLinear_eq_sum_range expr x (keyBound expr + (w + 1)) (Nat.le_add_right ..)]
  have hterm : (fun v => coeff expr v * (if v = w then a else x v))
      = (fun v => coeff expr v * x v + if v = w then coeff expr w * (a - x w) else 0) := by
    funext v
    by_cases hv : v = w
    · subst hv; simp only [↓reduceIte]; grind
    · simp only [hv, ↓reduceIte, Rat.add_zero]
  rw [hterm, sum_map_add, sum_map_single _ List.nodup_range w (List.mem_range.mpr (by omega))]

/-- Changing the assignment at a variable that is not a key changes nothing. -/
theorem evalLinear_update_of_not_mem (expr : VarLitMapSum) (x : Assignment) (w : Var)
    (a : SimplexNum) (hw : w ∉ expr) :
    evalLinear expr (fun v => if v = w then a else x v) = evalLinear expr x := by
  rw [evalLinear_update, coeff_of_not_mem hw]; grind

/-! ## `assignmentOf`

`assignmentOf m` and `coeff m` are the same function, read two ways: the value
of a variable in a result map, and the coefficient of a variable in an
expression. So every `coeff_*` lemma is also a lemma about `assignmentOf`;
the ones the solver's result maps need are restated here.
(`SpecSanity.assignmentOf_of_not_mem` is the case of an absent variable.) -/

/-- `assignmentOf` and `coeff` are the same function. Rewrite with this to use
a `coeff_*` lemma that is not restated below. -/
theorem assignmentOf_eq_coeff (m : VarLitMap) : assignmentOf m = coeff m := rfl

/-- The solver reads a result map with `getD _ 0`; that is `assignmentOf`. -/
theorem getD_zero_eq_assignmentOf (m : VarLitMap) (v : Var) : m.getD v 0 = assignmentOf m v := rfl

/-- The empty result map assigns 0 to every variable. -/
@[simp] theorem assignmentOf_empty (v : Var) : assignmentOf ∅ v = 0 := coeff_empty v

/-- `insert` on a result map sets one variable. -/
@[simp] theorem assignmentOf_insert (m : VarLitMap) (k v : Var) (c : SimplexNum) :
    assignmentOf (m.insert k c) v = if k = v then c else assignmentOf m v :=
  coeff_insert m k v c

/-- `erase` on a result map sets one variable to 0. -/
@[simp] theorem assignmentOf_erase (m : VarLitMap) (k v : Var) :
    assignmentOf (m.erase k) v = if k = v then 0 else assignmentOf m v :=
  coeff_erase m k v

/-- `restrictKeys` on a result map sets the variables outside `ks` to 0.
`postprocess` restricts the result to the original variables. -/
@[simp] theorem assignmentOf_restrictKeys (m : VarLitMap) (ks : TreeSet Var) (v : Var) :
    assignmentOf (restrictKeys m ks) v = if v ∈ ks then assignmentOf m v else 0 :=
  coeff_restrictKeys m ks v

/-- `withoutKeys` on a result map sets the variables in `ks` to 0. -/
@[simp] theorem assignmentOf_withoutKeys (m : VarLitMap) (ks : TreeSet Var) (v : Var) :
    assignmentOf (withoutKeys m ks) v = if v ∈ ks then 0 else assignmentOf m v :=
  coeff_withoutKeys m ks v

/-- `insert` on a result map, as an assignment: the shape `evalLinear_update`
takes, so that the value of an expression at the new result map can be
computed from its value at the old one. -/
theorem assignmentOf_insert_eq_update (m : VarLitMap) (k : Var) (c : SimplexNum) :
    assignmentOf (m.insert k c) = fun v => if v = k then c else assignmentOf m v := by
  funext v
  rw [assignmentOf_insert]
  by_cases h : k = v
  · subst h; simp only [↓reduceIte]
  · simp only [h, Ne.symm h, ↓reduceIte]

/-- `erase` on a result map, as an assignment: the shape `evalLinear_update`
takes. -/
theorem assignmentOf_erase_eq_update (m : VarLitMap) (k : Var) :
    assignmentOf (m.erase k) = fun v => if v = k then 0 else assignmentOf m v := by
  funext v
  rw [assignmentOf_erase]
  by_cases h : k = v
  · subst h; simp only [↓reduceIte]
  · simp only [h, Ne.symm h, ↓reduceIte]

/-! ## Folds and tests over the entries of an expression

The places where the solver goes through the entries of an expression rather
than editing it. -/

/-- A `foldr` over an expression that adds `c * g v` to some measure `val` of
the accumulator for each entry `(v, c)` adds `evalLinear expr g` in total.
`phase2ObjectiveRow` is such a fold: take `val row` to be
`row.constant + evalLinear row.varMapSum x` and `g v` the contribution of the
variable `v`. -/
theorem foldr_eq_add_evalLinear {σ : Type u} (expr : VarLitMapSum)
    (step : Var → SimplexNum → σ → σ) (init : σ) (val : σ → SimplexNum) (g : Assignment)
    (hstep : ∀ v c acc, val (step v c acc) = val acc + c * g v) :
    val (expr.foldr step init) = val init + evalLinear expr g := by
  rw [TreeMap.foldr_eq_foldr_toList, evalLinear_eq_sum]
  induction expr.toList with
  | nil => exact (Rat.add_zero _).symm
  | cons p l ih => simp only [List.foldr_cons, hstep, ih, List.map_cons, List.sum_cons]; grind

/-- A `foldr` over an expression keeps every invariant that each step keeps.
The step is given the entry it handles, so the invariant may depend on which
variables the expression has. The companion of `foldr_eq_add_evalLinear` for a
property that is not a sum: `phase2ObjectiveRow` keeps "the coefficient of `b`
is 0" this way. -/
theorem foldr_induction {σ : Type u} (expr : VarLitMapSum) (step : Var → SimplexNum → σ → σ)
    (init : σ) (P : σ → Prop) (h0 : P init)
    (hstep : ∀ v c acc, expr[v]? = some c → P acc → P (step v c acc)) :
    P (expr.foldr step init) := by
  rw [TreeMap.foldr_eq_foldr_toList]
  have key : ∀ l : List (Var × SimplexNum), (∀ p ∈ l, expr[p.1]? = some p.2) →
      P (l.foldr (fun p acc => step p.1 p.2 acc) init) := by
    intro l
    induction l with
    | nil => exact fun _ => h0
    | cons p l ih =>
      intro hl
      exact hstep p.1 p.2 _ (hl p List.mem_cons_self)
        (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
  exact key _ fun p hp => TreeMap.mem_toList_iff_getElem?_eq_some.mp hp

/-- The test of `isConstantConstraint`: every entry is 0 exactly when every
coefficient is 0. With `evalLinear_eq_zero_of_coeff`, the left-hand side of
such a constraint has value 0 at every assignment. -/
theorem toList_all_eq_zero_iff (expr : VarLitMapSum) :
    expr.toList.all (fun entry => entry.2 == 0) = true ↔ ∀ v, coeff expr v = 0 := by
  rw [List.all_eq_true]
  constructor
  · intro h v
    cases hv : expr[v]? with
    | none => exact coeff_of_getElem?_eq_none hv
    | some c =>
      rw [coeff_of_getElem?_eq_some hv]
      exact beq_iff_eq.mp (h (v, c) (TreeMap.mem_toList_iff_getElem?_eq_some.mpr hv))
  · intro h p hp
    have hc := coeff_of_getElem?_eq_some (TreeMap.mem_toList_iff_getElem?_eq_some.mp hp)
    exact beq_iff_eq.mpr (hc ▸ h p.1)

/-- The two selections of the solver are `(expr.filter p).minKey?` (the entering
variable in `simplexPivot`, the pivot column in `removeBasic`). A selected
variable is a key of the expression whose coefficient passes the test. -/
theorem minKey?_filter_eq_some (expr : VarLitMapSum) (p : Var → SimplexNum → Bool) (k : Var)
    (h : (expr.filter p).minKey? = some k) : ∃ c, expr[k]? = some c ∧ p k c = true := by
  have hk : k ∈ expr.filter p := (TreeMap.minKey?_eq_some_iff_mem_and_forall.mp h).1
  rw [TreeMap.mem_iff_isSome_getElem?, TreeMap.getElem?_filter'] at hk
  cases hc : expr[k]? with
  | none =>
    rw [hc] at hk
    cases hk
  | some c =>
    refine ⟨c, rfl, ?_⟩
    rw [hc] at hk
    cases hp : p k c with
    | true => rfl
    | false =>
      simp only [Option.filter, hp, Bool.false_eq_true, ↓reduceIte, Option.isSome_none] at hk

/-- When the selection finds nothing, no entry passes the test. In
`simplexPivot` this is optimality: with the test `c > 0`, every coefficient of
the objective row is at most 0. -/
theorem minKey?_filter_eq_none (expr : VarLitMapSum) (p : Var → SimplexNum → Bool)
    (h : (expr.filter p).minKey? = none) (k : Var) (c : SimplexNum) (hc : expr[k]? = some c) :
    p k c = false := by
  have hempty := TreeMap.minKey?_eq_none_iff.mp h
  have hk : k ∉ expr.filter p := TreeMap.isEmpty_iff_forall_not_mem.mp hempty k
  rw [TreeMap.mem_iff_isSome_getElem?, TreeMap.getElem?_filter', hc] at hk
  cases hp : p k c with
  | false => rfl
  | true =>
    exact absurd (by simp only [Option.filter, hp, ↓reduceIte, Option.isSome_some]) hk

section LeastKey

/-- The selection picks the least key that passes the test: a key whose entry
passes is not below the selected one. With the test `c > 0` this is the
entering half of Bland's rule, which the termination proof
(`Proofs/Bland.lean`) uses; the truth of an answer does not depend on it. -/
theorem le_of_minKey?_filter_eq_some (expr : VarLitMapSum) (p : Var → SimplexNum → Bool)
    (k : Var) (h : (expr.filter p).minKey? = some k) (v : Var) (c : SimplexNum)
    (hc : expr[v]? = some c) (hp : p v c = true) : k ≤ v := by
  have hv : v ∈ expr.filter p := by
    rw [TreeMap.mem_iff_isSome_getElem?, TreeMap.getElem?_filter', hc]
    simp only [Option.filter, hp, ↓reduceIte, Option.isSome_some]
  exact Nat.isLE_compare.mp ((TreeMap.minKey?_eq_some_iff_mem_and_forall.mp h).2 v hv)

end LeastKey

/-- A selected variable is a key whose coefficient passes the test: the form of
`minKey?_filter_eq_some` without the lookup. -/
theorem minKey?_filter_eq_some_coeff (expr : VarLitMapSum) (p : Var → SimplexNum → Bool) (k : Var)
    (h : (expr.filter p).minKey? = some k) : k ∈ expr ∧ p k (coeff expr k) = true := by
  obtain ⟨c, hc, hp⟩ := minKey?_filter_eq_some expr p k h
  refine ⟨mem_of_getElem?_eq_some hc, ?_⟩
  rw [coeff_of_getElem?_eq_some hc]
  exact hp

/-- When the selection finds nothing, a variable whose coefficient passes the
test has coefficient 0: the form of `minKey?_filter_eq_none` without the lookup.
It needs no case split, and covers a variable that is not a key. -/
theorem coeff_eq_zero_of_minKey?_filter_eq_none (expr : VarLitMapSum)
    (p : Var → SimplexNum → Bool) (h : (expr.filter p).minKey? = none) (v : Var)
    (hp : p v (coeff expr v) = true) : coeff expr v = 0 := by
  cases hc : expr[v]? with
  | none => exact coeff_of_getElem?_eq_none hc
  | some c =>
    rw [coeff_of_getElem?_eq_some hc] at hp
    rw [minKey?_filter_eq_none expr p h v c hc] at hp
    cases hp

/-! ## Constraints and objectives

`PolyConstraint.Holds`, `ObjectiveFunction.NoWorse` and `ObjectiveFunction.Beats`
are defined by cases on the constructor. The solver rewrites a constraint or
an objective with `withLhs`, `withRhs` and `withObjective`, which keep the
constructor and replace one part. These lemmas read the three predicates
through what those rewrites keep or replace (`constraintKind`, `lhs`, `rhs`,
`isMax`), so that a proof about a rewritten constraint or objective has no
case split on the constructor. -/

/-- Two constraints with the same relation, read at two assignments: if
`lhs - rhs` has the same value, one holds exactly when the other does. This is
the lemma for a rewrite that moves a constant between the two sides of a
constraint, as the variable transforms do; it covers `leq`, `geq` and `eq` at
once. -/
theorem holds_iff_of_sub_eq {c c' : PolyConstraint} {x y : Assignment}
    (hkind : constraintKind c' = constraintKind c)
    (h : evalLinear c'.lhs y - c'.rhs = evalLinear c.lhs x - c.rhs) : c'.Holds y ↔ c.Holds x := by
  cases c <;> cases c' <;>
    first
      | (cases hkind; done)
      | (simp only [PolyConstraint.Holds, PolyConstraint.lhs, PolyConstraint.rhs] at h ⊢
         grind)

/-- A constraint holds at two assignments that agree on its keys.
(`SpecSanity.holds_congr` is one direction of this.) -/
theorem holds_congr (c : PolyConstraint) (x y : Assignment)
    (h : ∀ var, var ∈ c.lhs → x var = y var) : c.Holds x ↔ c.Holds y :=
  ⟨SpecSanity.holds_congr c x y h, SpecSanity.holds_congr c y x (fun var hvar => (h var hvar).symm)⟩

/-- `NoWorse` read through `isMax`: a comparison of two values, in the
direction of the objective. After this rewrite a proof that only moves both
values by the same constant needs no case split on the objective. -/
theorem noWorse_iff (obj : ObjectiveFunction) (x y : Assignment) :
    obj.NoWorse x y
      ↔ if isMax obj then obj.value y ≤ obj.value x else obj.value x ≤ obj.value y := by
  cases obj <;> simp only [ObjectiveFunction.NoWorse, isMax, Bool.false_eq_true, ↓reduceIte]

/-- `Beats` read through `isMax`: a strict comparison of a value with a bound,
in the direction of the objective. The companion of `noWorse_iff` for
unboundedness. -/
theorem beats_iff (obj : ObjectiveFunction) (y : Assignment) (bound : SimplexNum) :
    obj.Beats y bound ↔ if isMax obj then bound < obj.value y else obj.value y < bound := by
  cases obj <;> simp only [ObjectiveFunction.Beats, isMax, Bool.false_eq_true, ↓reduceIte]

end Linear.Simplex
