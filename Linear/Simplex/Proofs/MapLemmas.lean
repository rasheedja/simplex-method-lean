import Linear.Simplex.Util

/-!
# Lemmas about the `Util` stand-ins

`Util.lean` defines stand-ins for the `Data.Map`, `Data.Set` and `Prelude`
functions the solver uses (`insertWith`, `withoutKeys`, `mapAccumL`, ...). This
file states what each of them does, so that no later proof has to unfold one.
There is nothing about `evalLinear` here: the value of an expression is the
subject of `Proofs/LinearExpr.lean`, which builds on this file.

Contents, one section per stand-in, after one about lookups in any map:

* Lookups and membership: from a lookup `m[k]?` that has been matched on to
  `k ∈ m` or `k ∉ m`.
* `insertWith`: lookup and membership.
* `withoutKeys`, `restrictKeys`: lookup and membership, for any key and value
  type (the solver applies them to expressions and to dictionaries).
* `keysSet`, `unions`: membership, with the forms for `unions (ss ++ tt)` and
  `unions (l.map f)` that `collectAllVars` needs.
* Sets of variables, `max?` and `toList`: every element is at most
  `max?.getD 0`, above which the solver takes its fresh variables, and the
  list of a set has no duplicates. Not about a stand-in.
* `combineVarLitMapSums`, `foldVarLitMap`: lookup and membership.
* `mapAccumL`, `mapAccumLM`: the defining equations, the length of the output,
  and for `mapAccumLM` in `Except` the inversion form a proof by induction uses
  and the introduction form that shows a run answers.
* `minimumBy`: when it is `none`, that its result is a member, and that nothing
  is below its result.
* Order and division on `Rat`: `a ≤ b / c` without the division, and the sign
  of a quotient with a positive divisor. Not about a stand-in; the ratio test
  compares quotients, and core has only the strict forms.
* Signs of a product on `Rat`: a positive number times a negative one is not
  positive, and a positive product whose first factor is not positive has two
  negative factors. Not about a stand-in; the termination proof reads the
  sign of a product of two coefficients, and `grind` does not decide it.
* `signum`: the three values, and what equal signs say about a quotient.

Conventions:

* Lookup lemmas are named `getElem?_<function>`, membership lemmas
  `mem_<function>`, as in `Std`. A `getElem_<function>` lemma is the same
  lookup written `m[k]`, for a key known to be present.
* A lemma is `@[simp]` when it has no hypothesis and rewrites an application
  of a stand-in into a statement about its arguments (for `unions`, about
  `unions` of smaller lists). Lemmas whose right-hand side is a `match` or
  repeats a recursive call are not `simp`; name them. The `getElem_*` lemmas
  are `simp` too: their one hypothesis is the membership proof that `m[k]`
  carries, not a side condition. They are needed because core's `getElem?_pos`
  turns `m[k]?` into `some m[k]` as soon as `simp` can prove `k ∈ m`.
* The bodies of `insertWith` and `combineVarLitMapSums` contain anonymous
  `fun | none => _ | some _ => _` matchers. Two such matchers that look the same
  are different terms, so `rw` with a statement that repeats the body does not
  fire. Use the lemmas here instead of unfolding.
-/

namespace Linear.Simplex

set_option autoImplicit false

universe u v w x

open Std

/-! ## Lookups and membership

Not about a stand-in. The solver matches on a lookup `m[k]?`, and the
statements about its maps speak of membership `k ∈ m`. These two lemmas go
from a branch of such a match to the membership fact, for any map: an
expression, a dictionary or a result map. `Std` has the equivalence
`TreeMap.mem_iff_isSome_getElem?` and, from `k ∉ m` to the lookup,
`TreeMap.getElem?_eq_none`. -/

section Lookups

variable {α : Type u} {β : Type v} {cmp : α → α → Ordering} [TransCmp cmp]

/-- A key whose lookup succeeds is a member: in the `some b` branch of a match
on `m[k]?`, the key is present. For a dictionary `d[v]? = some row` this says
`v` is basic; for an expression `expr[v]? = some c` it says `v` is a key. -/
theorem mem_of_getElem?_eq_some {m : TreeMap α β cmp} {k : α} {b : β} (h : m[k]? = some b) :
    k ∈ m :=
  TreeMap.mem_iff_isSome_getElem?.mpr (by rw [h]; rfl)

/-- A key whose lookup fails is not a member: in the `none` branch of a match
on `m[k]?`, the key is absent. For a dictionary this says `k` is not basic. -/
theorem not_mem_of_getElem?_eq_none {m : TreeMap α β cmp} {k : α} (h : m[k]? = none) :
    k ∉ m := by
  intro hm
  rw [TreeMap.mem_iff_isSome_getElem?, h] at hm
  exact Bool.false_ne_true hm

end Lookups

/-! ## `insertWith` -/

section InsertWith

variable {α : Type u} {β : Type v} {cmp : α → α → Ordering} [TransCmp cmp]

/-- Lookup in `insertWith f k new m` at any key: at `k` the new value, or
`f new old` if `k` was present with value `old`; elsewhere unchanged. The
general form, for a proof that has to split on whether the keys agree. -/
@[simp] theorem getElem?_insertWith (f : β → β → β) (k k' : α) (new : β) (m : TreeMap α β cmp) :
    (insertWith f k new m)[k']?
      = if cmp k k' = .eq then some (m[k]?.elim new (f new)) else m[k']? := by
  rw [insertWith, TreeMap.getElem?_alter]
  split
  · cases m[k]? <;> rfl
  · rfl

/-- Lookup at the inserted key: the key is always present afterwards, with the
new value, or with `f new old` if it was present with value `old`. -/
@[simp] theorem getElem?_insertWith_self (f : β → β → β) (k : α) (new : β) (m : TreeMap α β cmp) :
    (insertWith f k new m)[k]? = some (m[k]?.elim new (f new)) := by
  simp only [getElem?_insertWith, ReflCmp.compare_self, ↓reduceIte]

/-- Lookup at another key: `insertWith` changes one key only. -/
theorem getElem?_insertWith_of_ne (f : β → β → β) (k k' : α) (new : β) (m : TreeMap α β cmp)
    (h : cmp k k' ≠ .eq) : (insertWith f k new m)[k']? = m[k']? := by
  simp only [getElem?_insertWith, h, ↓reduceIte]

/-- Lookup at the inserted key, written `m[k]`: the companion of
`getElem?_insertWith_self` for a goal in which `simp` has already used that the
inserted key is present. -/
@[simp] theorem getElem_insertWith_self (f : β → β → β) (k : α) (new : β) (m : TreeMap α β cmp)
    (h : k ∈ insertWith f k new m) : (insertWith f k new m)[k] = m[k]?.elim new (f new) := by
  apply Option.some.inj
  rw [← TreeMap.getElem?_eq_some_getElem h, getElem?_insertWith_self]

/-- The keys after `insertWith` are the old keys and the inserted one. -/
@[simp] theorem mem_insertWith (f : β → β → β) (k k' : α) (new : β) (m : TreeMap α β cmp) :
    k' ∈ insertWith f k new m ↔ cmp k k' = .eq ∨ k' ∈ m := by
  rw [TreeMap.mem_iff_isSome_getElem?, getElem?_insertWith, TreeMap.mem_iff_isSome_getElem?]
  by_cases h : cmp k k' = .eq
  · simp only [h, ↓reduceIte, Option.isSome_some, true_or]
  · simp only [h, ↓reduceIte, false_or]

/-- The inserted key is present afterwards. -/
theorem mem_insertWith_self (f : β → β → β) (k : α) (new : β) (m : TreeMap α β cmp) :
    k ∈ insertWith f k new m :=
  (mem_insertWith f k k new m).mpr (Or.inl ReflCmp.compare_self)

end InsertWith

/-! ## `withoutKeys` and `restrictKeys`

Stated for any key type, value type and comparator: the solver removes and
keeps keys of expressions (`VarLitMapSum`), of dictionaries (`Dict`) and of
result maps (`VarLitMap`). -/

section Keys

variable {α : Type u} {β : Type v} {cmp : α → α → Ordering} [TransCmp cmp] [LawfulEqCmp cmp]

/-- Lookup in `withoutKeys m ks`: gone if the key is in `ks`, unchanged otherwise. -/
@[simp] theorem getElem?_withoutKeys (m : TreeMap α β cmp) (ks : TreeSet α cmp) (k : α) :
    (withoutKeys m ks)[k]? = if k ∈ ks then none else m[k]? := by
  simp only [withoutKeys, TreeMap.getElem?_filter', TreeSet.mem_iff_contains]
  cases ks.contains k <;> cases m[k]? <;> rfl

/-- The keys of `withoutKeys m ks` are the keys of `m` that are not in `ks`. -/
@[simp] theorem mem_withoutKeys (m : TreeMap α β cmp) (ks : TreeSet α cmp) (k : α) :
    k ∈ withoutKeys m ks ↔ k ∈ m ∧ k ∉ ks := by
  rw [TreeMap.mem_iff_isSome_getElem?, getElem?_withoutKeys, TreeMap.mem_iff_isSome_getElem?]
  by_cases h : k ∈ ks
  · simp only [h, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, not_true_eq_false, and_false]
  · simp only [h, ↓reduceIte, not_false_eq_true, and_true]

/-- Lookup of a key of `withoutKeys m ks`, written `m[k]`: the value it has in
`m`. The companion of `getElem?_withoutKeys` for a goal in which `simp` has
already used that the key is present. -/
@[simp] theorem getElem_withoutKeys (m : TreeMap α β cmp) (ks : TreeSet α cmp) (k : α)
    (h : k ∈ withoutKeys m ks) :
    (withoutKeys m ks)[k] = m[k]'((mem_withoutKeys m ks k).mp h).1 := by
  apply Option.some.inj
  rw [← TreeMap.getElem?_eq_some_getElem h, getElem?_withoutKeys,
    ← TreeMap.getElem?_eq_some_getElem]
  simp only [((mem_withoutKeys m ks k).mp h).2, ↓reduceIte]

/-- Lookup in `restrictKeys m ks`: unchanged if the key is in `ks`, gone otherwise. -/
@[simp] theorem getElem?_restrictKeys (m : TreeMap α β cmp) (ks : TreeSet α cmp) (k : α) :
    (restrictKeys m ks)[k]? = if k ∈ ks then m[k]? else none := by
  simp only [restrictKeys, TreeMap.getElem?_filter', TreeSet.mem_iff_contains]
  cases ks.contains k <;> cases m[k]? <;> rfl

/-- The keys of `restrictKeys m ks` are the keys of `m` that are in `ks`. -/
@[simp] theorem mem_restrictKeys (m : TreeMap α β cmp) (ks : TreeSet α cmp) (k : α) :
    k ∈ restrictKeys m ks ↔ k ∈ m ∧ k ∈ ks := by
  rw [TreeMap.mem_iff_isSome_getElem?, getElem?_restrictKeys, TreeMap.mem_iff_isSome_getElem?]
  by_cases h : k ∈ ks
  · simp only [h, ↓reduceIte, and_true]
  · simp only [h, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, and_false]

/-- Lookup of a key of `restrictKeys m ks`, written `m[k]`: the value it has in
`m`. The companion of `getElem?_restrictKeys` for a goal in which `simp` has
already used that the key is present. -/
@[simp] theorem getElem_restrictKeys (m : TreeMap α β cmp) (ks : TreeSet α cmp) (k : α)
    (h : k ∈ restrictKeys m ks) :
    (restrictKeys m ks)[k] = m[k]'((mem_restrictKeys m ks k).mp h).1 := by
  apply Option.some.inj
  rw [← TreeMap.getElem?_eq_some_getElem h, getElem?_restrictKeys,
    ← TreeMap.getElem?_eq_some_getElem]
  simp only [((mem_restrictKeys m ks k).mp h).2, ↓reduceIte]

end Keys

/-! ## `keysSet` and `unions` -/

/-- A set built from a list of variables holds exactly the variables of the
list. `Std` states this with `List.contains`; the solver builds the set of
artificial variables this way, and the statements about it speak of
membership in the list. -/
theorem mem_ofList_iff {l : List Var} {a : Var} :
    a ∈ (TreeSet.ofList l : TreeSet Var) ↔ a ∈ l := by
  rw [TreeSet.mem_ofList]
  exact List.contains_iff_mem

/-- `keysSet m` holds exactly the keys of `m`. -/
@[simp] theorem mem_keysSet {β : Type v} (m : TreeMap Var β) (k : Var) : k ∈ keysSet m ↔ k ∈ m := by
  simp only [keysSet, TreeSet.mem_ofList, TreeMap.contains_keys, TreeMap.mem_iff_contains]

/-- A variable is in `unions ss` exactly when one of the sets has it. This is
how `collectAllVars` is read: a variable is collected when some objective or
some constraint has it as a key. -/
@[simp] theorem mem_unions (ss : List (TreeSet Var compare)) (k : Var) :
    k ∈ unions ss ↔ ∃ s ∈ ss, k ∈ s := by
  have key : ∀ (acc : TreeSet Var compare),
      k ∈ ss.foldl (fun acc s => acc ∪ s) acc ↔ k ∈ acc ∨ ∃ s ∈ ss, k ∈ s := by
    induction ss with
    | nil =>
      intro acc
      simp only [List.foldl_nil, List.not_mem_nil, false_and, exists_false, or_false]
    | cons s ss ih =>
      intro acc
      rw [List.foldl_cons, ih, TreeSet.mem_union_iff]
      simp only [List.mem_cons, exists_eq_or_imp, or_assoc]
  rw [unions, key]
  simp only [TreeSet.not_mem_emptyc, false_or]

/-- `unions` of two lists put together. `collectAllVars` joins the key sets of
the objectives and those of the constraints this way. -/
@[simp high] theorem mem_unions_append (ss tt : List (TreeSet Var compare)) (k : Var) :
    k ∈ unions (ss ++ tt) ↔ k ∈ unions ss ∨ k ∈ unions tt := by
  simp only [mem_unions, List.mem_append, or_and_right, exists_or]

/-- `unions` of a mapped list, without the intermediate set: the solver always
builds the list of sets with `List.map`. -/
@[simp high] theorem mem_unions_map {γ : Type u} (l : List γ) (f : γ → TreeSet Var compare)
    (k : Var) : k ∈ unions (l.map f) ↔ ∃ a ∈ l, k ∈ f a := by
  rw [mem_unions]
  constructor
  · rintro ⟨s, hs, hk⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
    exact ⟨a, ha, hk⟩
  · rintro ⟨a, ha, hk⟩
    exact ⟨f a, List.mem_map_of_mem ha, hk⟩

/-! ## Sets of variables: `max?` and `toList`

Not about a stand-in. `preprocess` and phase one take their first fresh
variable one above `max?.getD 0` of a set of variables, and `preprocess` goes
through the set as the list `toList`. These two lemmas say what the solver
relies on there: no variable of the set is a fresh one, and no variable is
handled twice. -/

/-- Every element of a set of variables is at most `max?.getD 0`. The solver
takes its first fresh variable one above this number, so every variable of the
set is below every fresh one (`Nat.lt_succ_of_le`). The default 0 is never
compared with anything: an empty set has no element. -/
theorem le_max?_getD {s : TreeSet Var} {w : Var} (hw : w ∈ s) : w ≤ s.max?.getD 0 := by
  cases h : s.max? with
  | none =>
    exact absurd hw (TreeSet.isEmpty_iff_forall_not_mem.mp (TreeSet.max?_eq_none_iff.mp h) w)
  | some km =>
    rw [Option.getD_some]
    exact Nat.isLE_compare.mp ((TreeSet.max?_eq_some_iff_mem_and_forall.mp h).2 w hw)

/-- The list of a set of variables has no duplicates, so a fold over it meets
each variable once. `Std` has this as `TreeSet.distinct_toList`, with
`compare a b = .eq` in place of `a = b`. -/
theorem nodup_toList_treeSet (s : TreeSet Var) : s.toList.Nodup :=
  List.nodup_iff_pairwise_ne.mpr
    (TreeSet.distinct_toList.imp (fun hab e => hab (compare_eq_iff_eq.mpr e)))

/-! ## `combineVarLitMapSums` and `foldVarLitMap` -/

/-- Lookup in the fold of `alter` that `combineVarLitMapSums` is, over a list
with distinct keys. An auxiliary step for `getElem?_combineVarLitMapSums`; use
that lemma instead. -/
theorem getElem?_foldl_alter_add (l : List (Var × SimplexNum)) (a : VarLitMap) (k : Var)
    (hd : l.Pairwise (fun p q => ¬ compare p.1 q.1 = .eq)) :
    (l.foldl
        (fun acc p => acc.alter p.1 (fun | none => some p.2 | some old => some (old + p.2))) a)[k]?
      = match a[k]?, l.find? (compare ·.1 k == .eq) with
        | x, none => x
        | none, some p => some p.2
        | some x, some p => some (x + p.2) := by
  induction l generalizing a with
  | nil => simp only [List.foldl_nil, List.find?_nil]
  | cons p l ih =>
    rw [List.pairwise_cons] at hd
    rw [List.foldl_cons, ih _ hd.2, TreeMap.getElem?_alter, List.find?_cons]
    by_cases h : compare p.1 k = .eq
    · have hk : p.1 = k := compare_eq_iff_eq.mp h
      have hnone : l.find? (compare ·.1 k == .eq) = none := by
        rw [List.find?_eq_none]
        intro q hq
        have h2 : p.1 ≠ q.1 := fun e => hd.1 q hq (compare_eq_iff_eq.mpr e)
        have h3 : q.1 ≠ k := fun e => h2 (hk.trans e.symm)
        simpa only [beq_iff_eq, LawfulEqCmp.compare_eq_iff_eq, ne_eq] using h3
      simp only [h, hnone, ↓reduceIte]
      subst hk
      cases a[p.1]? <;> rfl
    · have hb : (compare p.1 k == .eq) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq, h, not_false_eq_true]
      simp only [h, hb, ↓reduceIte]

/-- Lookup in `combineVarLitMapSums a b`: the value of `a`, the value of `b`, or
their sum when both have the key. To reason about coefficients rather than
entries, use `coeff_combineVarLitMapSums` in `Proofs/LinearExpr.lean`. -/
theorem getElem?_combineVarLitMapSums (a b : VarLitMapSum) (k : Var) :
    (combineVarLitMapSums a b)[k]?
      = match a[k]?, b[k]? with
        | x, none => x
        | none, some y => some y
        | some x, some y => some (x + y) := by
  rw [combineVarLitMapSums, TreeMap.foldl_eq_foldl_toList]
  -- `rw` does not see through the anonymous matcher, so chain with `trans`.
  refine (getElem?_foldl_alter_add _ _ _ TreeMap.distinct_keys_toList).trans ?_
  cases hb : b[k]? with
  | none =>
    have hfind : b.toList.find? (compare ·.1 k == .eq) = none := by
      rw [TreeMap.find?_toList_eq_none_iff_not_mem, TreeMap.mem_iff_isSome_getElem?, hb]
      exact Bool.false_ne_true
    rw [hfind]
  | some y =>
    have hfind : b.toList.find? (compare ·.1 k == .eq) = some (k, y) := by
      rw [TreeMap.find?_toList_eq_some_iff_getKey?_eq_some_and_getElem?_eq_some]
      refine ⟨?_, hb⟩
      have hk : k ∈ b := by rw [TreeMap.mem_iff_isSome_getElem?, hb]; rfl
      simp only [TreeMap.getKey?_eq_some_iff, TreeMap.getKey_eq, hk, exists_const]
    rw [hfind]
    cases a[k]? <;> rfl

/-- The keys of `combineVarLitMapSums a b` are the keys of `a` and of `b`. A key
whose two coefficients cancel is still a key, with coefficient 0. -/
@[simp] theorem mem_combineVarLitMapSums (a b : VarLitMapSum) (k : Var) :
    k ∈ combineVarLitMapSums a b ↔ k ∈ a ∨ k ∈ b := by
  simp only [TreeMap.mem_iff_isSome_getElem?, getElem?_combineVarLitMapSums]
  cases a[k]? with
  | none =>
    cases b[k]? with
    | none => simp only [Option.isSome_none, Bool.false_eq_true, or_self]
    | some y => simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true, or_true]
  | some x =>
    cases b[k]? with
    | none => simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true, or_false]
    | some y => simp only [Option.isSome_some, or_self]

/-- The keys of a fold of `combineVarLitMapSums` from any starting map: the form
with the accumulator, which the induction behind `mem_foldVarLitMap` needs. -/
theorem mem_foldl_combineVarLitMapSums (ms : List VarLitMap) (init : VarLitMap) (k : Var) :
    k ∈ ms.foldl combineVarLitMapSums init ↔ k ∈ init ∨ ∃ m ∈ ms, k ∈ m := by
  induction ms generalizing init with
  | nil => simp only [List.foldl_nil, List.not_mem_nil, false_and, exists_false, or_false]
  | cons m ms ih =>
    rw [List.foldl_cons, ih, mem_combineVarLitMapSums]
    simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

/-- The keys of `foldVarLitMap ms` are the keys of the maps in `ms`. -/
@[simp] theorem mem_foldVarLitMap (ms : List VarLitMap) (k : Var) :
    k ∈ foldVarLitMap ms ↔ ∃ m ∈ ms, k ∈ m := by
  rw [foldVarLitMap, mem_foldl_combineVarLitMapSums]
  simp only [TreeMap.not_mem_emptyc, false_or]

/-! ## `mapAccumL` -/

section MapAccumL

variable {σ : Type u} {α : Type v} {β : Type w}

/-- `mapAccumL` on the empty list: the state is returned unchanged. -/
@[simp] theorem mapAccumL_nil (f : σ → α → σ × β) (s : σ) : mapAccumL f s [] = (s, []) := rfl

/-- `mapAccumL` on `x :: xs`: step on `x`, then run on `xs` from the new state.
Written with projections so that it can be rewritten with and split on. -/
theorem mapAccumL_cons (f : σ → α → σ × β) (s : σ) (x : α) (xs : List α) :
    mapAccumL f s (x :: xs)
      = ((mapAccumL f (f s x).1 xs).1, (f s x).2 :: (mapAccumL f (f s x).1 xs).2) := rfl

/-- `mapAccumL` produces one output per input. -/
@[simp] theorem length_mapAccumL (f : σ → α → σ × β) (s : σ) (xs : List α) :
    (mapAccumL f s xs).2.length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => rw [mapAccumL_cons, List.length_cons, List.length_cons, ih]

/-- `mapAccumL` over `xs ++ ys`: run on `xs`, then on `ys` from the state `xs`
left. This is the step of an invariant proof that goes through the list from
the left (`simplifySystem`, `systemInStandardForm`). -/
theorem mapAccumL_append (f : σ → α → σ × β) (s : σ) (xs ys : List α) :
    mapAccumL f s (xs ++ ys)
      = ((mapAccumL f (mapAccumL f s xs).1 ys).1,
         (mapAccumL f s xs).2 ++ (mapAccumL f (mapAccumL f s xs).1 ys).2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append, mapAccumL_cons, ih, mapAccumL_cons, List.cons_append]

/-- Every output of `mapAccumL` is the output of the step at some input, from
some state. This is for a property of the outputs that holds whatever the
state is: it then needs no invariant of the run (`simplifySystem` emits only
constraints that follow from the input, from any state). -/
theorem mem_mapAccumL_snd (f : σ → α → σ × β) (s : σ) (xs : List α) (y : β)
    (h : y ∈ (mapAccumL f s xs).2) : ∃ s' x, x ∈ xs ∧ y = (f s' x).2 := by
  induction xs generalizing s with
  | nil => exact absurd h List.not_mem_nil
  | cons x xs ih =>
    rw [mapAccumL_cons, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨s, x, List.mem_cons_self, h⟩
    · obtain ⟨s', x', hx, hy⟩ := ih _ h
      exact ⟨s', x', List.mem_cons_of_mem _ hx, hy⟩

end MapAccumL

/-! ## `mapAccumLM` in `Except` -/

section MapAccumLM

variable {ε : Type u} {σ : Type v} {α : Type w} {β : Type x}

/-- `mapAccumLM` on the empty list succeeds and returns the state unchanged. -/
@[simp] theorem mapAccumLM_nil (f : σ → α → Except ε (σ × β)) (s : σ) :
    mapAccumLM f s [] = .ok (s, []) := rfl

/-- `mapAccumLM` on `x :: xs`: the first failure is the result; otherwise step
on `x`, run on `xs` from the new state, and put the outputs together. For a
proof that the run succeeded, `mapAccumLM_cons_eq_ok` is easier to use. -/
theorem mapAccumLM_cons (f : σ → α → Except ε (σ × β)) (s : σ) (x : α) (xs : List α) :
    mapAccumLM f s (x :: xs)
      = match f s x with
        | .error e => .error e
        | .ok (s', y) =>
          match mapAccumLM f s' xs with
          | .error e => .error e
          | .ok (s'', ys) => .ok (s'', y :: ys) := by
  rw [mapAccumLM]
  cases f s x with
  | error e => rfl
  | ok p =>
    obtain ⟨s', y⟩ := p
    show (mapAccumLM f s' xs >>= fun q => pure (q.1, y :: q.2))
      = (match mapAccumLM f s' xs with
        | .error e => .error e
        | .ok (s'', ys) => .ok (s'', y :: ys))
    cases mapAccumLM f s' xs <;> rfl

/-- A successful `mapAccumLM` on the empty list returned the starting state and
no outputs. The base case of an induction over a successful run. -/
theorem mapAccumLM_nil_eq_ok (f : σ → α → Except ε (σ × β)) (s s' : σ) (ys : List β) :
    mapAccumLM f s [] = .ok (s', ys) ↔ s' = s ∧ ys = [] := by
  rw [mapAccumLM_nil]
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- A successful `mapAccumLM` on `x :: xs`, taken apart: the step on `x`
succeeded, the run on `xs` from the new state succeeded, and the outputs are
the step's output followed by the run's. The inductive case of an induction
over a successful run (`systemWithArtificialVars`). -/
theorem mapAccumLM_cons_eq_ok (f : σ → α → Except ε (σ × β)) (s s'' : σ) (x : α)
    (xs : List α) (ys : List β) :
    mapAccumLM f s (x :: xs) = .ok (s'', ys) ↔
      ∃ s' y ys', f s x = .ok (s', y) ∧ mapAccumLM f s' xs = .ok (s'', ys') ∧ ys = y :: ys' := by
  simp only [mapAccumLM, bind, Except.bind, pure, Except.pure]
  cases hf : f s x with
  | error e =>
    constructor
    · intro h; cases h
    · rintro ⟨_, _, _, hab, _, _⟩; cases hab
  | ok p =>
    obtain ⟨s', y⟩ := p
    cases hr : mapAccumLM f s' xs with
    | error e =>
      simp only [hr]
      constructor
      · intro h; cases h
      · rintro ⟨_, _, _, hab, hrest, _⟩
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
      · rintro ⟨_, _, _, hab, hrest, rfl⟩
        cases hab
        rw [hr] at hrest
        cases hrest
        rfl

/-- A successful `mapAccumLM` produced one output per input. -/
theorem length_of_mapAccumLM_eq_ok (f : σ → α → Except ε (σ × β)) (s s' : σ)
    (xs : List α) (ys : List β) (h : mapAccumLM f s xs = .ok (s', ys)) : ys.length = xs.length := by
  induction xs generalizing s ys with
  | nil =>
    obtain ⟨_, rfl⟩ := (mapAccumLM_nil_eq_ok f s s' ys).mp h
    rfl
  | cons x xs ih =>
    obtain ⟨t, y, ys', _, hrest, rfl⟩ := (mapAccumLM_cons_eq_ok f s s' x xs ys).mp h
    rw [List.length_cons, List.length_cons, ih t ys' hrest]

/-- Introduction: if from every state that satisfies `P` the step answers on
every input and keeps `P`, then `mapAccumLM` answers, and its final state
satisfies `P`. This is how a proof shows that `systemWithArtificialVars` does
not throw. When the step answers or not according to the input alone, as
`toTableauRow` does, take `P` to be `fun _ => True` and use `x ∈ xs`. -/
theorem mapAccumLM_eq_ok_of_forall {f : σ → α → Except ε (σ × β)} (P : σ → Prop)
    {xs : List α} {s : σ} (h0 : P s)
    (hstep : ∀ s x, x ∈ xs → P s → ∃ s' y, f s x = .ok (s', y) ∧ P s') :
    ∃ s' ys, mapAccumLM f s xs = .ok (s', ys) ∧ P s' := by
  induction xs generalizing s with
  | nil => exact ⟨s, [], mapAccumLM_nil f s, h0⟩
  | cons x xs ih =>
    obtain ⟨s', y, hy, hP⟩ := hstep s x List.mem_cons_self h0
    obtain ⟨s'', ys, hys, hP'⟩ :=
      ih hP (fun s x' hx' => hstep s x' (List.mem_cons_of_mem _ hx'))
    exact ⟨s'', y :: ys,
      (mapAccumLM_cons_eq_ok f s s'' x xs (y :: ys)).mpr ⟨s', y, ys, hy, hys, rfl⟩, hP'⟩

end MapAccumLM

/-! ## `minimumBy` -/

section MinimumBy

variable {α : Type u}

/-- `minimumBy` of the empty list is `none`. -/
@[simp] theorem minimumBy_nil (lt : α → α → Bool) : minimumBy lt [] = none := rfl

/-- `minimumBy` of a non-empty list is the fold that keeps the best element so
far. Only the lemmas of this section should need it. -/
theorem minimumBy_cons (lt : α → α → Bool) (x : α) (xs : List α) :
    minimumBy lt (x :: xs) = some (xs.foldl (fun best y => if lt y best then y else best) x) := rfl

/-- `minimumBy` fails only on the empty list. In the ratio test: no result
means no row limits the entering variable. -/
@[simp] theorem minimumBy_eq_none_iff (lt : α → α → Bool) (xs : List α) :
    minimumBy lt xs = none ↔ xs = [] := by
  cases xs with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons x xs =>
    rw [minimumBy_cons]
    exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

/-- The fold inside `minimumBy` returns its starting element or a list element.
An auxiliary step for `minimumBy_mem`. -/
theorem foldl_minimumBy_mem (lt : α → α → Bool) (ys : List α) (b : α) :
    ys.foldl (fun best y => if lt y best then y else best) b ∈ b :: ys := by
  induction ys generalizing b with
  | nil => exact List.mem_singleton.mpr rfl
  | cons z zs ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp (ih (if lt z b then z else b)) with h | h
    · rw [h]
      split
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

/-- The result of `minimumBy` is an element of the list. -/
theorem minimumBy_mem (lt : α → α → Bool) (xs : List α) (m : α)
    (h : minimumBy lt xs = some m) : m ∈ xs := by
  cases xs with
  | nil => cases h
  | cons y ys =>
    rw [minimumBy_cons, Option.some.injEq] at h
    subst h
    exact foldl_minimumBy_mem lt ys y

/-- The invariant of the fold inside `minimumBy`: nothing seen so far is below
the best element so far. An auxiliary step for `minimumBy_not_lt`. -/
theorem foldl_minimumBy_not_lt (lt : α → α → Bool) (hirr : ∀ a, lt a a = false)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (ys seen : List α) (b : α) (hb : ∀ z ∈ seen, lt z b = false) (hbs : b ∈ seen) :
    ∀ z ∈ seen ++ ys, lt z (ys.foldl (fun best y => if lt y best then y else best) b) = false := by
  induction ys generalizing b seen with
  | nil =>
    intro z hz
    rw [List.append_nil] at hz
    exact hb z hz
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
          | true =>
            have hzb := htrans z y b hzy hyb
            rw [hb z hz] at hzb
            cases hzb
        · exact hirr _
      · simp only [hyb]
        rcases hz with hz | rfl
        · exact hb z hz
        · exact Bool.not_eq_true _ ▸ hyb
    have hmem : (if lt y b = true then y else b) ∈ seen ++ [y] := by
      split
      · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
      · exact List.mem_append_left _ hbs
    intro z hz
    refine ih (seen ++ [y]) _ step hmem z ?_
    rw [List.append_assoc]
    exact hz

/-- No element of the list is below the result of `minimumBy`, for an `lt` that
is irreflexive and transitive. Both hypotheses are needed, and `lt` need not be
total. With the order of `simplexPivot.ratioTest` this says the chosen ratio is
the smallest. -/
theorem minimumBy_not_lt (lt : α → α → Bool) (hirr : ∀ a, lt a a = false)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (xs : List α) (m : α) (h : minimumBy lt xs = some m) : ∀ y ∈ xs, lt y m = false := by
  cases xs with
  | nil => cases h
  | cons x xs =>
    rw [minimumBy_cons, Option.some.injEq] at h
    subst h
    intro y hy
    refine foldl_minimumBy_not_lt lt hirr htrans xs [x] x ?_ List.mem_cons_self y hy
    intro z hz
    rw [List.mem_singleton.mp hz]
    exact hirr x

end MinimumBy

/-! ## Order and division on `Rat`

Not about a stand-in. The ratio test of `simplexPivot` compares quotients
`constant / (-coeff)` with a positive divisor, and `toTableauRow` reads the
sign of a quotient. Core has the strict forms `Rat.lt_div_iff` and
`Rat.div_lt_iff`, no `≤` form, and no lemma for the sign of a quotient. -/

section RatOrder

/-- `a ≤ b / c` for a positive divisor, without the division: the `≤` form of
core's `Rat.lt_div_iff`. It turns "the step is at most the ratio of this row"
into an inequality between products, which `grind` can use. -/
theorem le_div_iff_mul_le {a b c : SimplexNum} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  rw [← Rat.not_lt, ← Rat.not_lt, Rat.div_lt_iff hc]

/-- A non-negative number divided by a positive one is non-negative. Every
ratio of the ratio test is such a quotient, so the step of a pivot is never
negative. -/
theorem div_nonneg_of_pos {a b : SimplexNum} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

end RatOrder

/-! ## Signs of a product on `Rat`

Not about a stand-in. The termination proof (`Proofs/Bland.lean`) reads the
sign of a product `coefficient * coefficient` twice. `grind` does not decide
the sign of a product on `Rat`; these two lemmas are all that proof needs. -/

section RatMulSign

/-- A product of a positive and a negative number is not positive. -/
theorem not_mul_pos_of_pos_of_neg {a b : SimplexNum} (ha : 0 < a) (hb : b < 0) :
    ¬ 0 < a * b :=
  fun h => Rat.not_lt.mpr (Rat.le_of_lt hb) ((Rat.mul_pos_iff_of_pos_left ha).mp h)

/-- If a product is positive and its first factor is not, both factors are
negative. -/
theorem neg_of_mul_pos_of_nonpos {a b : SimplexNum} (h : 0 < a * b) (ha : a ≤ 0) :
    a < 0 ∧ b < 0 := by
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, Rat.zero_mul] at h
    exact Rat.lt_irrefl h
  have hneg : a < 0 := by grind
  refine ⟨hneg, Rat.not_le.mp fun hb => ?_⟩
  have h' := Rat.mul_nonneg (by grind : (0 : SimplexNum) ≤ -a) hb
  rw [Rat.neg_mul] at h'
  grind

end RatMulSign

/-! ## `signum` -/

/-- `signum q` is 0 exactly when `q` is. -/
@[simp] theorem signum_eq_zero_iff (q : SimplexNum) : signum q = 0 ↔ q = 0 := by
  unfold signum; grind

/-- `signum q` is 1 exactly when `q` is positive. -/
@[simp] theorem signum_eq_one_iff (q : SimplexNum) : signum q = 1 ↔ 0 < q := by
  unfold signum; grind

/-- `signum q` is -1 exactly when `q` is negative. -/
@[simp] theorem signum_eq_neg_one_iff (q : SimplexNum) : signum q = -1 ↔ q < 0 := by
  unfold signum; grind

/-- Two numbers have the same `signum` exactly when both are negative, both are
zero or both are positive. -/
theorem signum_eq_signum_iff (a b : SimplexNum) :
    signum a = signum b ↔ (a < 0 ∧ b < 0) ∨ (a = 0 ∧ b = 0) ∨ (0 < a ∧ 0 < b) := by
  unfold signum; grind

/-- The test of `toTableauRow`, read as a fact about the dictionary: when the
test `r ≠ 0 ∧ signum c ≠ signum r` fails, the row's basic variable is kept, and
its dictionary constant `r / c` is non-negative. It holds for every `c`,
including 0 (in Lean `r / 0 = 0`). -/
theorem div_nonneg_of_signum_eq (c r : SimplexNum) (h : ¬(r ≠ 0 ∧ signum c ≠ signum r)) :
    0 ≤ r / c := by
  have h' : r = 0 ∨ signum c = signum r := by
    by_cases hr : r = 0
    · exact Or.inl hr
    · exact Or.inr (Classical.byContradiction fun hs => h ⟨hr, hs⟩)
  rw [Rat.div_def]
  rcases h' with rfl | hs
  · rw [Rat.zero_mul]; exact Rat.le_refl
  · rcases (signum_eq_signum_iff c r).mp hs with ⟨hc, hr⟩ | ⟨rfl, rfl⟩ | ⟨hc, hr⟩
    · have hc' : 0 < (-c)⁻¹ := Rat.inv_pos.mpr (by grind)
      have hr' : 0 < -r := by grind
      have hpos := Rat.mul_pos hr' hc'
      have e : -r * (-c)⁻¹ = r * c⁻¹ := by grind
      rw [e] at hpos
      exact Rat.le_of_lt hpos
    · rw [Rat.zero_mul]; exact Rat.le_refl
    · exact Rat.le_of_lt (Rat.mul_pos hr (Rat.inv_pos.mpr hc))

end Linear.Simplex
