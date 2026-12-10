import Linear.Simplex.Util

/-!
Reviewer scratch (round 1): one small lemma about each of `insertWith`,
`withoutKeys`, `mapAccumL` and `combineVarLitMapSums`, to see how the shapes
in `Util.lean` behave under `simp`. Run from the worktree root:

    nix develop -c lake env lean docs/process/port-algorithm/review-scratch/Prove.lean
-/

open Linear.Simplex Std

#check @withoutKeys
#check @restrictKeys
#check @mapAccumL
#check @minimumBy
#print axioms simplifySystem

/-! ## `insertWith` -/

theorem getElem?_insertWith_self {α β} {cmp : α → α → Ordering} [TransCmp cmp]
    (f : β → β → β) (k : α) (v : β) (m : TreeMap α β cmp) :
    (insertWith f k v m)[k]? = some (match m[k]? with | none => v | some old => f v old) := by
  simp only [insertWith, TreeMap.getElem?_alter_self]
  cases m[k]? <;> rfl

theorem getElem?_insertWith_of_ne {α β} {cmp : α → α → Ordering} [TransCmp cmp]
    (f : β → β → β) (k k' : α) (v : β) (m : TreeMap α β cmp) (h : cmp k k' ≠ .eq) :
    (insertWith f k v m)[k']? = m[k']? := by
  simp [insertWith, TreeMap.getElem?_alter, h]

theorem mem_insertWith {α β} {cmp : α → α → Ordering} [TransCmp cmp]
    (f : β → β → β) (k k' : α) (v : β) (m : TreeMap α β cmp) :
    k' ∈ insertWith f k v m ↔ cmp k k' = .eq ∨ k' ∈ m := by
  simp only [insertWith, TreeMap.mem_alter]
  by_cases h : cmp k k' = .eq
  · simp [h]; cases m[k]? <;> simp
  · simp [h]

/-! ## `withoutKeys` -/

theorem getElem?_withoutKeys {α β} {cmp : α → α → Ordering} [TransCmp cmp] [LawfulEqCmp cmp]
    (m : TreeMap α β cmp) (ks : TreeSet α cmp) (k : α) :
    (withoutKeys m ks)[k]? = if k ∈ ks then none else m[k]? := by
  simp only [withoutKeys, TreeMap.getElem?_filter', TreeSet.mem_iff_contains]
  cases ks.contains k <;> cases m[k]? <;> simp [Option.filter]

theorem mem_withoutKeys {α β} {cmp : α → α → Ordering} [TransCmp cmp] [LawfulEqCmp cmp]
    (m : TreeMap α β cmp) (ks : TreeSet α cmp) (k : α) :
    k ∈ withoutKeys m ks ↔ k ∈ m ∧ k ∉ ks := by
  rw [TreeMap.mem_iff_isSome_getElem?, getElem?_withoutKeys, TreeMap.mem_iff_isSome_getElem?]
  by_cases h : k ∈ ks <;> simp [h]

/-! ## `mapAccumL` -/

theorem mapAccumL_nil {σ α β} (f : σ → α → σ × β) (s : σ) :
    mapAccumL f s [] = (s, []) := rfl

theorem mapAccumL_cons {σ α β} (f : σ → α → σ × β) (s : σ) (x : α) (xs : List α) :
    mapAccumL f s (x :: xs)
      = ((mapAccumL f (f s x).1 xs).1, (f s x).2 :: (mapAccumL f (f s x).1 xs).2) := rfl

theorem length_mapAccumL {σ α β} (f : σ → α → σ × β) (s : σ) (xs : List α) :
    (mapAccumL f s xs).2.length = xs.length := by
  induction xs generalizing s with
  | nil => simp [mapAccumL]
  | cons x xs ih => simp [mapAccumL, ih]

theorem mapAccumL_append {σ α β} (f : σ → α → σ × β) (s : σ) (xs ys : List α) :
    mapAccumL f s (xs ++ ys)
      = ((mapAccumL f (mapAccumL f s xs).1 ys).1,
         (mapAccumL f s xs).2 ++ (mapAccumL f (mapAccumL f s xs).1 ys).2) := by
  induction xs generalizing s with
  | nil => simp [mapAccumL]
  | cons x xs ih => simp [mapAccumL, ih]

/-! ## `combineVarLitMapSums` -/

/-- The fold inside `combineVarLitMapSums`, over a list with distinct keys. -/
theorem getElem?_foldl_alter (l : List (Var × SimplexNum)) (a : VarLitMap) (k : Var)
    (hd : l.Pairwise (fun p q => ¬ compare p.1 q.1 = .eq)) :
    (l.foldl
        (fun acc p => acc.alter p.1 (fun | none => some p.2 | some old => some (old + p.2))) a)[k]?
      = match a[k]?, l.find? (compare ·.1 k == .eq) with
        | x, none => x
        | none, some p => some p.2
        | some x, some p => some (x + p.2) := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    rw [List.pairwise_cons] at hd
    rw [List.foldl_cons, ih _ hd.2, TreeMap.getElem?_alter, List.find?_cons]
    by_cases h : compare p.1 k = .eq
    · have hk : p.1 = k := by simpa using h
      have hnone : l.find? (compare ·.1 k == .eq) = none := by
        rw [List.find?_eq_none]
        intro q hq
        have h2 : p.1 ≠ q.1 := by simpa using hd.1 q hq
        have h3 : q.1 ≠ k := fun e => h2 (hk.trans e.symm)
        simpa using h3
      simp only [h, hnone, ↓reduceIte]
      subst hk
      cases a[p.1]? <;> rfl
    · have hb : (compare p.1 k == .eq) = false := by simp [h]
      simp only [h, hb, ↓reduceIte]

theorem getElem?_combineVarLitMapSums (a b : VarLitMapSum) (k : Var) :
    (combineVarLitMapSums a b)[k]?
      = match a[k]?, b[k]? with
        | x, none => x
        | none, some y => some y
        | some x, some y => some (x + y) := by
  rw [combineVarLitMapSums, TreeMap.foldl_eq_foldl_toList]
  -- `rw [getElem?_foldl_alter ...]` does not fire here: see the note below.
  refine (getElem?_foldl_alter _ _ _ TreeMap.distinct_keys_toList).trans ?_
  cases hb : b[k]? with
  | none =>
    have : b.toList.find? (compare ·.1 k == .eq) = none := by
      rw [TreeMap.find?_toList_eq_none_iff_not_mem, TreeMap.mem_iff_isSome_getElem?, hb]; simp
    rw [this]
  | some y =>
    have : b.toList.find? (compare ·.1 k == .eq) = some (k, y) := by
      rw [TreeMap.find?_toList_eq_some_iff_getKey?_eq_some_and_getElem?_eq_some]
      refine ⟨?_, hb⟩
      have hk : k ∈ b := by rw [TreeMap.mem_iff_isSome_getElem?, hb]; rfl
      simp [TreeMap.getKey?_eq_some_iff, hk]
    rw [this]
    cases a[k]? <;> rfl

/-! The `rw` that does not fire. `combineVarLitMapSums` and the lemma above each
write `fun | none => some v | some old => some (old + v)`, and each occurrence
elaborates to its own auxiliary matcher, so the two terms are definitionally
but not syntactically equal. `refine (...).trans ?_` (above) gets through. -/

set_option pp.match false in
#print combineVarLitMapSums
set_option pp.match false in
#print insertWith

example (a b : VarLitMapSum) (k : Var) :
    (combineVarLitMapSums a b)[k]?
      = match a[k]?, b.toList.find? (compare ·.1 k == .eq) with
        | x, none => x
        | none, some p => some p.2
        | some x, some p => some (x + p.2) := by
  rw [combineVarLitMapSums, TreeMap.foldl_eq_foldl_toList]
  fail_if_success rw [getElem?_foldl_alter _ _ _ TreeMap.distinct_keys_toList]
  exact getElem?_foldl_alter _ _ _ TreeMap.distinct_keys_toList

/-! ## `simplifySystem`, through `mapAccumL` -/

theorem mem_mapAccumL_snd {σ α β} (f : σ → α → σ × β) (s : σ) (xs : List α) (y : β)
    (h : y ∈ (mapAccumL f s xs).2) : ∃ s' x, x ∈ xs ∧ y = (f s' x).2 := by
  induction xs generalizing s with
  | nil => simp [mapAccumL] at h
  | cons x xs ih =>
    simp only [mapAccumL, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨s, x, by simp, h⟩
    · obtain ⟨s', x', hx, hy⟩ := ih _ h
      exact ⟨s', x', by simp [hx], hy⟩

/-- Every constraint `simplifySystem` returns is an input constraint, or the
`eq` of an input constraint's two sides. -/
theorem mem_simplifySystem (cs : List PolyConstraint) (c : PolyConstraint)
    (h : c ∈ simplifySystem cs) : ∃ c' ∈ cs, c = c' ∨ c = .eq c'.lhs c'.rhs := by
  simp only [simplifySystem, List.mem_flatten] at h
  obtain ⟨l, hl, hc⟩ := h
  obtain ⟨seen, c', hc', rfl⟩ := mem_mapAccumL_snd _ _ _ _ hl
  refine ⟨c', hc', ?_⟩
  simp only [simplifySystem.emitAtKey, simplifySystem.emitted,
    simplifySystem.firstOccurrence] at hc
  split at hc
  · simp at hc
  · split at hc
    · split at hc
      · exact Or.inr (by simpa using hc)
      · exact Or.inl (by simpa using hc)
    · split at hc
      · exact Or.inl (by simpa using hc)
      · simp at hc

#print axioms getElem?_combineVarLitMapSums
#print axioms mem_simplifySystem

/-! ## Would a matcher-free body be easier? (comparison only; the plan fixes the bodies)

Same functions with `Option.elim` in place of the anonymous `fun | none | some`. -/

def insertWith' {α β} {cmp : α → α → Ordering} (f : β → β → β) (k : α) (new : β)
    (m : TreeMap α β cmp) : TreeMap α β cmp :=
  m.alter k (fun old? => some (old?.elim new (f new)))

def combine' (a b : VarLitMapSum) : VarLitMapSum :=
  b.foldl (fun acc k v => acc.alter k (fun old? => some (old?.elim v (· + v)))) a

-- The two bodies are the same function.
example {α β} {cmp : α → α → Ordering} (f : β → β → β) (k : α) (new : β) (m : TreeMap α β cmp) :
    insertWith' f k new m = insertWith f k new m := by
  unfold insertWith' insertWith
  congr 1
  funext o
  cases o <;> rfl

theorem mem_insertWith' {α β} {cmp : α → α → Ordering} [TransCmp cmp]
    (f : β → β → β) (k k' : α) (v : β) (m : TreeMap α β cmp) :
    k' ∈ insertWith' f k v m ↔ cmp k k' = .eq ∨ k' ∈ m := by
  simp only [insertWith', TreeMap.mem_alter]
  by_cases h : cmp k k' = .eq <;> simp [h]

theorem getElem?_insertWith'_self {α β} {cmp : α → α → Ordering} [TransCmp cmp]
    (f : β → β → β) (k : α) (v : β) (m : TreeMap α β cmp) :
    (insertWith' f k v m)[k]? = some (m[k]?.elim v (f v)) := by
  simp [insertWith']

-- Restated with the same lambda, `rw` now fires: no auxiliary matcher is involved.
theorem getElem?_foldl_alter' (l : List (Var × SimplexNum)) (a : VarLitMap) (k : Var)
    (hd : l.Pairwise (fun p q => ¬ compare p.1 q.1 = .eq)) :
    (l.foldl (fun acc p => acc.alter p.1 (fun old? => some (old?.elim p.2 (· + p.2)))) a)[k]?
      = match a[k]?, l.find? (compare ·.1 k == .eq) with
        | x, none => x
        | none, some p => some p.2
        | some x, some p => some (x + p.2) := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    rw [List.pairwise_cons] at hd
    rw [List.foldl_cons, ih _ hd.2, TreeMap.getElem?_alter, List.find?_cons]
    by_cases h : compare p.1 k = .eq
    · have hk : p.1 = k := by simpa using h
      have hnone : l.find? (compare ·.1 k == .eq) = none := by
        rw [List.find?_eq_none]
        intro q hq
        have h2 : p.1 ≠ q.1 := by simpa using hd.1 q hq
        have h3 : q.1 ≠ k := fun e => h2 (hk.trans e.symm)
        simpa using h3
      simp only [h, hnone, ↓reduceIte]
      subst hk
      cases a[p.1]? <;> rfl
    · have hb : (compare p.1 k == .eq) = false := by simp [h]
      simp only [h, hb, ↓reduceIte]

example (a b : VarLitMapSum) (k : Var) :
    (combine' a b)[k]?
      = match a[k]?, b.toList.find? (compare ·.1 k == .eq) with
        | x, none => x
        | none, some p => some p.2
        | some x, some p => some (x + p.2) := by
  rw [combine', TreeMap.foldl_eq_foldl_toList,
    getElem?_foldl_alter' _ _ _ TreeMap.distinct_keys_toList]
