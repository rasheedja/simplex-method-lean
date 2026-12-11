import Linear.Simplex.Solver.TwoPhase
import Linear.Simplex.Proofs.LinearExpr

/-!
# `simplifySystem` and the constant constraints keep the solutions

Before phase one builds a tableau, the solver rewrites the constraint list
three times:

* `simplifySystem` merges the constraints that share a left-hand side and a
  right-hand side;
* `contradictingConstantConstraints` collects the constant constraints that
  cannot hold, and `findFeasibleSolutionReserving` answers "infeasible" when
  there is one;
* `runPhaseOne` drops the remaining constant constraints
  (`variableConstraints`).

This file proves that none of the three changes which assignments satisfy the
system. A later proof cites these theorems and does not look inside
`simplifySystem`.

## The main theorems

```
theorem simplifySystem_holds_iff (constraints : List PolyConstraint) (x : Assignment) :
    (∀ c ∈ simplifySystem constraints, c.Holds x) ↔ (∀ c ∈ constraints, c.Holds x)

theorem not_holds_of_contradictingConstantConstraints_ne_nil {constraints : List PolyConstraint}
    (h : contradictingConstantConstraints constraints ≠ []) (x : Assignment) :
    ¬ ∀ c ∈ constraints, c.Holds x

theorem variableConstraints_holds_iff {constraints : List PolyConstraint}
    (h : contradictingConstantConstraints constraints = []) (x : Assignment) :
    (∀ c ∈ (simplifySystem constraints).filter (fun c => !isConstantConstraint c), c.Holds x)
      ↔ (∀ c ∈ constraints, c.Holds x)
```

All three hold for every assignment `x`: there is no sign condition. The two
hypotheses are what the two branches of `findFeasibleSolutionReserving` give.

`simplifySystem` also introduces nothing: a constraint of the output has the
left-hand side and the right-hand side of an input constraint
(`lhs_rhs_of_mem_simplifySystem`). The left-hand sides are equal as maps, so a
key with coefficient 0 is kept, and every key of a surviving constraint is a
key of an input constraint (`mem_lhs_of_mem_variableConstraints`). That is the
form the fresh-id argument of phase one needs.

## How the proofs are organised

Throughout, the *key* of a constraint is `constraintKey c`, its left-hand side
as a list with its right-hand side, and its *kind* is `constraintKind c`, its
relation. `simplifySystem` works in two passes. The first,
`simplifySystem.summaries`, stores a `RelationSummary` for each key. The
second, a `mapAccumL` of `simplifySystem.emitAtKey`, emits constraints while
it counts, per key, the constraints of the summary's relation seen so far.

1. **Relations and keys.** `RelationKind.Rel` is the relation a kind stands
   for, and `holds_iff_rel` reads `Holds` through the kind, the value of the
   left-hand side and the right-hand side. Two constraints with one key agree
   on the last two. So within one key there are three statements, and any two
   different ones together are the equation.
2. **The summaries** (`SummaryOf`, `exists_summaryOf_of_mem`). The summary of
   a key names the relation of *some* constraint of the key, and its flag is
   set exactly when the key has a constraint of another relation. Nothing is
   proved about "the first" constraint, nor about `firstKindCount`.
3. **The emission** (`of_mem_emitted`, `exists_firstOccurrence_mem`). What is
   emitted at a constraint is the constraint itself, or its equation when the
   summary says the key's constraints together are the equation. And for each
   key, `simplifySystem.firstOccurrence` of some constraint of the summary's
   relation is emitted. The only fact about the counts is that the count of a
   key is 0 until that constraint is reached.
4. **The solutions.** `simplifySystem_holds_iff` is two implications.
   `holds_of_mem_simplifySystem` needs no invariant of the `mapAccumL`: each
   emitted constraint is justified where it is emitted, whatever the counts
   are. `holds_of_simplifySystem_holds` needs one emitted constraint per key.
5. **The members** of the output, and then the constant constraints.

Not proved, because nothing needs it: anything about `firstKindCount` or
`simplifySystem.repeatsFirstKind`, any count other than 0, and the default of
`getD` in `simplifySystem.emitAtKey` (every key of the input has a summary).

## Conventions

* No lemma here is `@[simp]`; they are used by name.
* As in `Proofs/Pivot.lean`: an argument that a hypothesis determines is
  implicit.
* A filter is taken apart with `mem_variableConstraints` and
  `mem_contradictingConstantConstraints`, not with `List.mem_filter`.
* `RelationKind.Rel`, `SummaryOf` and `SummariesInv` are definitions for the
  proofs of this file. No main theorem mentions them, and a later file should
  not either.
-/

namespace Linear.Simplex

set_option autoImplicit false

open Std

/-! ## Relations: what a constraint says, through its kind -/

section Relations

/-- The relation a `RelationKind` stands for. `simplifySystem` decides by the
kind alone, so the proofs about it read a constraint as "this relation,
between the value of the left-hand side and the right-hand side"
(`holds_iff_rel`). For the proofs of this file only. -/
def RelationKind.Rel : RelationKind → SimplexNum → SimplexNum → Prop
  | .relationLeq, a, b => a ≤ b
  | .relationGeq, a, b => a ≥ b
  | .relationEq, a, b => a = b

/-- `Holds` through the three things `simplifySystem` looks at: the kind, the
left-hand side and the right-hand side. After this rewrite a proof no longer
splits on the constructor of the constraint. -/
theorem holds_iff_rel (c : PolyConstraint) (x : Assignment) :
    c.Holds x ↔ (constraintKind c).Rel (evalLinear c.lhs x) c.rhs := by
  cases c <;> exact Iff.rfl

/-- An equation implies each of the three relations. This is why a key's
constraints may be replaced by their equation once the equation is known. -/
theorem RelationKind.rel_of_eq (k : RelationKind) {a b : SimplexNum} (h : a = b) : k.Rel a b := by
  subst h
  cases k
  · exact Rat.le_refl
  · exact Rat.le_refl
  · rfl

/-- Two different relations between the same two numbers are together the
equation. This is why `simplifySystem` may emit an `eq` for a key that carries
two relations. -/
theorem RelationKind.eq_of_rel_of_rel {k k' : RelationKind} (hne : k ≠ k') {a b : SimplexNum}
    (h : k.Rel a b) (h' : k'.Rel a b) : a = b := by
  cases k <;> cases k'
  · exact absurd rfl hne
  · exact Rat.le_antisymm h h'
  · exact h'
  · exact Rat.le_antisymm h' h
  · exact absurd rfl hne
  · exact h'
  · exact h
  · exact h
  · exact absurd rfl hne

end Relations

/-! ## Keys: what two constraints with one key share

`constraintKey c` is `(c.lhs.toList, c.rhs)`. Two left-hand sides with the
same list need not be the same tree, but they have the same value at every
assignment. -/

section Keys

/-- Constraints with one key have the same right-hand side. -/
theorem rhs_eq_of_constraintKey_eq {c c' : PolyConstraint}
    (h : constraintKey c = constraintKey c') : c.rhs = c'.rhs :=
  (Prod.mk.inj h).2

/-- Constraints with one key have left-hand sides of the same value, at every
assignment. The left-hand sides themselves may differ as trees. -/
theorem evalLinear_eq_of_constraintKey_eq {c c' : PolyConstraint}
    (h : constraintKey c = constraintKey c') (x : Assignment) :
    evalLinear c.lhs x = evalLinear c'.lhs x := by
  have hl : c.lhs.toList = c'.lhs.toList := (Prod.mk.inj h).1
  rw [evalLinear_eq_sum, evalLinear_eq_sum, hl]

/-- Constraints with one key and one kind say the same. So a constraint that
`simplifySystem` does not emit is still accounted for by an emitted one of its
key and kind. -/
theorem holds_iff_of_constraintKey_eq_of_constraintKind_eq {c d : PolyConstraint}
    (hkey : constraintKey c = constraintKey d) (hkind : constraintKind c = constraintKind d)
    (x : Assignment) : c.Holds x ↔ d.Holds x := by
  rw [holds_iff_rel, holds_iff_rel, hkind, evalLinear_eq_of_constraintKey_eq hkey x,
    rhs_eq_of_constraintKey_eq hkey]

/-- If the equation of a constraint holds, every constraint with its key
holds, whatever its kind. -/
theorem holds_of_constraintKey_eq_of_eq_holds {c d : PolyConstraint}
    (hkey : constraintKey c = constraintKey d) {x : Assignment}
    (h : (PolyConstraint.eq c.lhs c.rhs).Holds x) : d.Holds x := by
  rw [holds_iff_rel, ← evalLinear_eq_of_constraintKey_eq hkey x, ← rhs_eq_of_constraintKey_eq hkey]
  exact RelationKind.rel_of_eq _ h

/-- If two constraints with one key and different kinds both hold, the
equation of either holds. -/
theorem eq_holds_of_constraintKey_eq_of_constraintKind_ne {c d : PolyConstraint}
    (hkey : constraintKey d = constraintKey c) (hkind : constraintKind d ≠ constraintKind c)
    {x : Assignment} (hc : c.Holds x) (hd : d.Holds x) :
    (PolyConstraint.eq c.lhs c.rhs).Holds x := by
  rw [holds_iff_rel] at hc hd
  rw [evalLinear_eq_of_constraintKey_eq hkey x, rhs_eq_of_constraintKey_eq hkey] at hd
  exact RelationKind.eq_of_rel_of_rel hkind hd hc

end Keys

/-! ## The summaries: what the summary of a key says about the list

`simplifySystem.summaries` folds `insertWith mergeRelationSummary` over the
constraints. The invariant of that fold is about witnesses: the summary's
relation is the relation of *some* constraint of the key, not of the first
one. That is all the later sections use. -/

section Summaries

/-- A new summary has no other relation yet. -/
theorem singleRelationSummary_otherKindPresent (kind : RelationKind) :
    (singleRelationSummary kind).otherKindPresent = false := rfl

/-- Merging keeps the relation of the older summary. -/
theorem mergeRelationSummary_firstKind (new older : RelationSummary) :
    (mergeRelationSummary new older).firstKind = older.firstKind := rfl

/-- After a merge the flag is set when it was set before, or when the new
summary has another relation than the older one. -/
theorem mergeRelationSummary_otherKindPresent (new older : RelationSummary) :
    (mergeRelationSummary new older).otherKindPresent = true ↔
      older.otherKindPresent = true ∨ new.firstKind ≠ older.firstKind := by
  simp only [mergeRelationSummary, Bool.or_eq_true, bne_iff_ne]

/-- What the summary `s` stored at key `k` says about the constraints `cs`.
`firstKindCount` is not mentioned: no proof needs it. For the proofs of this
file only. -/
structure SummaryOf (cs : List PolyConstraint) (k : ConstraintKey) (s : RelationSummary) :
    Prop where
  /-- Some constraint carries the key with the summary's relation. -/
  first : ∃ c ∈ cs, constraintKey c = k ∧ constraintKind c = s.firstKind
  /-- If the flag is set, some constraint carries the key with another relation. -/
  other : s.otherKindPresent = true →
    ∃ c ∈ cs, constraintKey c = k ∧ constraintKind c ≠ s.firstKind
  /-- A constraint carrying the key has the summary's relation, or the flag is set. -/
  all : ∀ c ∈ cs, constraintKey c = k →
    constraintKind c = s.firstKind ∨ s.otherKindPresent = true

/-- The summary of a key stays right when a constraint with another key is
added to the list. -/
theorem SummaryOf.append_of_ne {pre : List PolyConstraint} {k : ConstraintKey}
    {s : RelationSummary} (h : SummaryOf pre k s) {c : PolyConstraint}
    (hc : constraintKey c ≠ k) : SummaryOf (pre ++ [c]) k s := by
  obtain ⟨⟨c₀, hc₀, hk₀, hkind₀⟩, hother, hall⟩ := h
  refine ⟨⟨c₀, List.mem_append_left _ hc₀, hk₀, hkind₀⟩, fun hf => ?_, fun c' hc' hk' => ?_⟩
  · obtain ⟨c₁, hc₁, hk₁, hkind₁⟩ := hother hf
    exact ⟨c₁, List.mem_append_left _ hc₁, hk₁, hkind₁⟩
  · rcases List.mem_append.mp hc' with hc' | hc'
    · exact hall c' hc' hk'
    · rw [List.mem_singleton.mp hc'] at hk'
      exact absurd hk' hc

/-- The summary made for the first constraint of a key is right for the list
up to that constraint. -/
theorem summaryOf_singleRelationSummary {pre : List PolyConstraint} {c : PolyConstraint}
    (hnew : ∀ c' ∈ pre, constraintKey c' ≠ constraintKey c) :
    SummaryOf (pre ++ [c]) (constraintKey c) (singleRelationSummary (constraintKind c)) := by
  refine ⟨⟨c, List.mem_append_right _ (List.mem_singleton_self c), rfl, rfl⟩, fun hf => ?_,
    fun c' hc' hk' => ?_⟩
  · rw [singleRelationSummary_otherKindPresent] at hf
    exact absurd hf Bool.false_ne_true
  · rcases List.mem_append.mp hc' with hc' | hc'
    · exact absurd hk' (hnew c' hc')
    · rw [List.mem_singleton.mp hc']
      exact Or.inl rfl

/-- The summary of a key, merged with a further constraint of the key, is
right for the list with that constraint added. -/
theorem SummaryOf.append_merge {pre : List PolyConstraint} {c : PolyConstraint}
    {older : RelationSummary} (h : SummaryOf pre (constraintKey c) older) :
    SummaryOf (pre ++ [c]) (constraintKey c)
      (mergeRelationSummary (singleRelationSummary (constraintKind c)) older) := by
  obtain ⟨⟨c₀, hc₀, hk₀, hkind₀⟩, hother, hall⟩ := h
  refine ⟨⟨c₀, List.mem_append_left _ hc₀, hk₀, hkind₀⟩, fun hf => ?_, fun c' hc' hk' => ?_⟩
  · rcases (mergeRelationSummary_otherKindPresent _ _).mp hf with hf | hf
    · obtain ⟨c₁, hc₁, hk₁, hkind₁⟩ := hother hf
      exact ⟨c₁, List.mem_append_left _ hc₁, hk₁, hkind₁⟩
    · exact ⟨c, List.mem_append_right _ (List.mem_singleton_self c), rfl, hf⟩
  · rw [mergeRelationSummary_otherKindPresent, mergeRelationSummary_firstKind]
    rcases List.mem_append.mp hc' with hc' | hc'
    · rcases hall c' hc' hk' with h₁ | h₁
      · exact Or.inl h₁
      · exact Or.inr (Or.inl h₁)
    · rw [List.mem_singleton.mp hc']
      by_cases hkind : constraintKind c = older.firstKind
      · exact Or.inl hkind
      · exact Or.inr (Or.inr hkind)

/-- The invariant of the fold in `simplifySystem.summaries`: every stored
summary is right for the constraints folded so far, and every one of those
constraints has a summary. -/
def SummariesInv (m : TreeMap ConstraintKey RelationSummary) (cs : List PolyConstraint) : Prop :=
  (∀ k s, m[k]? = some s → SummaryOf cs k s) ∧ (∀ c ∈ cs, constraintKey c ∈ m)

/-- One step of the fold in `simplifySystem.summaries` keeps the invariant. -/
theorem summariesInv_step {m : TreeMap ConstraintKey RelationSummary} {pre : List PolyConstraint}
    (h : SummariesInv m pre) (c : PolyConstraint) :
    SummariesInv
      (insertWith mergeRelationSummary (constraintKey c)
        (singleRelationSummary (constraintKind c)) m)
      (pre ++ [c]) := by
  obtain ⟨hsum, hmem⟩ := h
  refine ⟨fun k s hs => ?_, fun c' hc' => ?_⟩
  · rw [getElem?_insertWith] at hs
    by_cases hk : compare (constraintKey c) k = .eq
    · rw [ite_eq_left hk] at hs
      obtain rfl : constraintKey c = k := LawfulEqCmp.eq_of_compare hk
      cases hold : m[constraintKey c]? with
      | none =>
        rw [hold] at hs
        obtain rfl := Option.some.inj hs
        exact summaryOf_singleRelationSummary fun c' hc' hk' =>
          not_mem_of_getElem?_eq_none hold (hk' ▸ hmem c' hc')
      | some older =>
        rw [hold] at hs
        obtain rfl := Option.some.inj hs
        exact (hsum _ _ hold).append_merge
    · rw [ite_eq_right hk] at hs
      exact (hsum k s hs).append_of_ne fun e => hk (e ▸ ReflCmp.compare_self)
  · rw [mem_insertWith]
    rcases List.mem_append.mp hc' with hc' | hc'
    · exact Or.inr (hmem c' hc')
    · rw [List.mem_singleton.mp hc']
      exact Or.inl ReflCmp.compare_self

/-- The fold of `simplifySystem.summaries` from any map that satisfies the
invariant: the form with the accumulator, which the induction needs. -/
theorem summariesInv_foldl (cs : List PolyConstraint) {m : TreeMap ConstraintKey RelationSummary}
    {pre : List PolyConstraint} (h : SummariesInv m pre) :
    SummariesInv
      (cs.foldl
        (fun acc constraint =>
          insertWith mergeRelationSummary (constraintKey constraint)
            (singleRelationSummary (constraintKind constraint)) acc) m)
      (pre ++ cs) := by
  induction cs generalizing m pre with
  | nil =>
    rw [List.foldl_nil, List.append_nil]
    exact h
  | cons c cs ih =>
    rw [List.foldl_cons, List.append_cons]
    exact ih (summariesInv_step h c)

/-- The summaries describe the list they were built from. -/
theorem summariesInv_summaries (cs : List PolyConstraint) :
    SummariesInv (simplifySystem.summaries cs) cs :=
  summariesInv_foldl cs (pre := [])
    ⟨fun _ _ hs => (by rw [TreeMap.getElem?_emptyc] at hs; cases hs),
      fun _ hc => absurd hc List.not_mem_nil⟩

/-- Every constraint of the list has a summary at its key, and the summary is
right for the list. This is the form the later sections use; they do not
mention `SummariesInv`. -/
theorem exists_summaryOf_of_mem {cs : List PolyConstraint} {c : PolyConstraint} (hc : c ∈ cs) :
    ∃ s, (simplifySystem.summaries cs)[constraintKey c]? = some s ∧
      SummaryOf cs (constraintKey c) s := by
  obtain ⟨hsum, hmem⟩ := summariesInv_summaries cs
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (TreeMap.mem_iff_isSome_getElem?.mp (hmem c hc))
  exact ⟨s, hs, hsum _ _ hs⟩

end Summaries

/-! ## The emission: what `emitAtKey` emits, and what it counts

`simplifySystem.emitAtKey summaries seen c` looks up the summary of the key of
`c` and the count `seen` has for that key. It emits
`simplifySystem.emitted summary count c`, and raises the count when `c` has
the summary's relation. -/

section Emission

/-- The first constraint of a key is emitted as its equation when the summary
has a second relation or its relation is `eq`. In both cases the key's
constraints together are that equation. -/
theorem firstOccurrence_eq_eq {s : RelationSummary} {c : PolyConstraint}
    (h : s.otherKindPresent = true ∨ s.firstKind = .relationEq) :
    simplifySystem.firstOccurrence s c = .eq c.lhs c.rhs := by
  have hcond : (s.otherKindPresent || s.firstKind == .relationEq) = true := by
    rw [Bool.or_eq_true, beq_iff_eq]
    exact h
  unfold simplifySystem.firstOccurrence
  rw [ite_eq_left hcond]

/-- Otherwise the first constraint of a key is emitted as it is. -/
theorem firstOccurrence_eq_self {s : RelationSummary} {c : PolyConstraint}
    (h : ¬(s.otherKindPresent = true ∨ s.firstKind = .relationEq)) :
    simplifySystem.firstOccurrence s c = c := by
  have hcond : ¬(s.otherKindPresent || s.firstKind == .relationEq) = true := by
    rw [Bool.or_eq_true, beq_iff_eq]
    exact h
  unfold simplifySystem.firstOccurrence
  rw [ite_eq_right hcond]

/-- What `emitted` can emit: only for a constraint of the summary's relation,
and then the constraint itself or, if the summary says so, its equation. It
holds for every count, so the proof that the output follows from the input
needs nothing about the counts. -/
theorem of_mem_emitted {s : RelationSummary} {n : Nat} {c e : PolyConstraint}
    (h : e ∈ simplifySystem.emitted s n c) :
    constraintKind c = s.firstKind ∧
      (e = c ∨
        (e = .eq c.lhs c.rhs ∧ (s.otherKindPresent = true ∨ s.firstKind = .relationEq))) := by
  unfold simplifySystem.emitted at h
  split at h
  · exact absurd h List.not_mem_nil
  · rename_i hkind
    refine ⟨Decidable.of_not_not fun hne => hkind (bne_iff_ne.mpr hne), ?_⟩
    split at h
    · rw [List.mem_singleton] at h
      by_cases hcond : s.otherKindPresent = true ∨ s.firstKind = .relationEq
      · exact Or.inr ⟨h.trans (firstOccurrence_eq_eq hcond), hcond⟩
      · exact Or.inl (h.trans (firstOccurrence_eq_self hcond))
    · split at h
      · exact Or.inl (List.mem_singleton.mp h)
      · exact absurd h List.not_mem_nil

/-- At count 0, a constraint of the summary's relation is emitted as
`firstOccurrence`. -/
theorem emitted_zero {s : RelationSummary} {c : PolyConstraint}
    (h : constraintKind c = s.firstKind) :
    simplifySystem.emitted s 0 c = [simplifySystem.firstOccurrence s c] := by
  have hkind : ¬(constraintKind c != s.firstKind) = true := fun hne => bne_iff_ne.mp hne h
  have hzero : ((0 : Nat) == 0) = true := rfl
  unfold simplifySystem.emitted
  rw [ite_eq_right hkind, ite_eq_left hzero]

/-- The summary `emitAtKey` uses, when the key has one: the default of `getD`
plays no part. -/
theorem getD_summaries_of_getElem?_eq_some {summaries : TreeMap ConstraintKey RelationSummary}
    {k : ConstraintKey} {s : RelationSummary} (h : summaries[k]? = some s) (d : RelationSummary) :
    summaries.getD k d = s := by
  rw [TreeMap.getD_eq_getD_getElem?, h, Option.getD_some]

/-- What `emitAtKey` emits, by definition. -/
theorem emitAtKey_snd (summaries : TreeMap ConstraintKey RelationSummary)
    (seen : TreeMap ConstraintKey Nat) (c : PolyConstraint) :
    (simplifySystem.emitAtKey summaries seen c).2
      = simplifySystem.emitted
          (summaries.getD (constraintKey c) (singleRelationSummary (constraintKind c)))
          (seen.getD (constraintKey c) 0) c := rfl

/-- The counts after `emitAtKey`, by definition: the count of the constraint's
key goes up by one when the constraint has the summary's relation. -/
theorem emitAtKey_fst (summaries : TreeMap ConstraintKey RelationSummary)
    (seen : TreeMap ConstraintKey Nat) (c : PolyConstraint) :
    (simplifySystem.emitAtKey summaries seen c).1
      = if constraintKind c
            == (summaries.getD (constraintKey c)
                (singleRelationSummary (constraintKind c))).firstKind
          then seen.insert (constraintKey c) (seen.getD (constraintKey c) 0 + 1)
          else seen := rfl

/-- What `emitAtKey` emits at a constraint whose key has the summary `s`. -/
theorem emitAtKey_snd_of_getElem?_eq_some {summaries : TreeMap ConstraintKey RelationSummary}
    {seen : TreeMap ConstraintKey Nat} {c : PolyConstraint} {s : RelationSummary}
    (hs : summaries[constraintKey c]? = some s) :
    (simplifySystem.emitAtKey summaries seen c).2
      = simplifySystem.emitted s (seen.getD (constraintKey c) 0) c := by
  rw [emitAtKey_snd, getD_summaries_of_getElem?_eq_some hs]

/-- A constraint that does not have the relation of its key's summary changes
no count. -/
theorem emitAtKey_fst_of_constraintKind_ne {summaries : TreeMap ConstraintKey RelationSummary}
    {seen : TreeMap ConstraintKey Nat} {c : PolyConstraint} {s : RelationSummary}
    (hs : summaries[constraintKey c]? = some s) (hkind : constraintKind c ≠ s.firstKind) :
    (simplifySystem.emitAtKey summaries seen c).1 = seen := by
  have hcond : ¬(constraintKind c == s.firstKind) = true := fun h => hkind (beq_iff_eq.mp h)
  rw [emitAtKey_fst, getD_summaries_of_getElem?_eq_some hs, ite_eq_right hcond]

/-- `emitAtKey` changes the count of the constraint's own key only. -/
theorem getD_emitAtKey_fst_of_ne {summaries : TreeMap ConstraintKey RelationSummary}
    {seen : TreeMap ConstraintKey Nat} {c : PolyConstraint} {k : ConstraintKey}
    (hk : constraintKey c ≠ k) (d : Nat) :
    (simplifySystem.emitAtKey summaries seen c).1.getD k d = seen.getD k d := by
  have hne : ¬compare (constraintKey c) k = .eq := fun e => hk (LawfulEqCmp.eq_of_compare e)
  rw [emitAtKey_fst]
  split
  · rw [TreeMap.getD_insert, ite_eq_right hne]
  · rfl

/-- **What is emitted follows from the input.** If every constraint of the
list holds, so does everything `emitAtKey` emits at a constraint of the list,
from any state `seen`. -/
theorem holds_of_mem_emitAtKey {cs : List PolyConstraint} {x : Assignment}
    (hcs : ∀ c ∈ cs, c.Holds x) {seen : TreeMap ConstraintKey Nat} {c e : PolyConstraint}
    (hc : c ∈ cs) (he : e ∈ (simplifySystem.emitAtKey (simplifySystem.summaries cs) seen c).2) :
    e.Holds x := by
  obtain ⟨s, hs, hsum⟩ := exists_summaryOf_of_mem hc
  rw [emitAtKey_snd_of_getElem?_eq_some hs] at he
  obtain ⟨hkind, he | ⟨he, hother | hfirst⟩⟩ := of_mem_emitted he
  · rw [he]
    exact hcs c hc
  · -- the key has a constraint `d` of another relation: the two give the equation
    obtain ⟨d, hd, hkey, hne⟩ := hsum.other hother
    rw [he]
    exact eq_holds_of_constraintKey_eq_of_constraintKind_ne hkey (hkind ▸ hne) (hcs c hc)
      (hcs d hd)
  · -- `c` is an equation already
    have h := hcs c hc
    rw [holds_iff_rel, hkind, hfirst] at h
    rw [he]
    exact h

/-- **Every key's constraint is emitted.** From a state that has not counted
the key `k` yet, a run over a list with a constraint of `k` and the summary's
relation emits `firstOccurrence` of such a constraint. The count of `k` stays
0 until that constraint is reached, because `emitAtKey` raises a count only at
the constraint's own key and only for the summary's relation. -/
theorem exists_firstOccurrence_mem {summaries : TreeMap ConstraintKey RelationSummary}
    {k : ConstraintKey} {s : RelationSummary} (hs : summaries[k]? = some s)
    {cs : List PolyConstraint} {seen : TreeMap ConstraintKey Nat} (hseen : seen.getD k 0 = 0)
    (hex : ∃ c ∈ cs, constraintKey c = k ∧ constraintKind c = s.firstKind) :
    ∃ c ∈ cs, constraintKey c = k ∧ constraintKind c = s.firstKind ∧
      simplifySystem.firstOccurrence s c
        ∈ (mapAccumL (simplifySystem.emitAtKey summaries) seen cs).2.flatten := by
  induction cs generalizing seen with
  | nil =>
    obtain ⟨c, hc, _⟩ := hex
    exact absurd hc List.not_mem_nil
  | cons c cs ih =>
    rw [mapAccumL_cons, List.flatten_cons]
    by_cases hc : constraintKey c = k ∧ constraintKind c = s.firstKind
    · -- the head is the constraint: it is emitted at count 0
      obtain ⟨hk, hkind⟩ := hc
      refine ⟨c, List.mem_cons_self, hk, hkind, List.mem_append_left _ ?_⟩
      subst hk
      rw [emitAtKey_snd_of_getElem?_eq_some hs, hseen, emitted_zero hkind]
      exact List.mem_singleton_self _
    · -- the head is not: the count of `k` is still 0 after it
      have hseen' : (simplifySystem.emitAtKey summaries seen c).1.getD k 0 = 0 := by
        by_cases hk : constraintKey c = k
        · subst hk
          rw [emitAtKey_fst_of_constraintKind_ne hs fun hkind => hc ⟨rfl, hkind⟩]
          exact hseen
        · rw [getD_emitAtKey_fst_of_ne hk]
          exact hseen
      obtain ⟨c₀, hc₀, hk₀, hkind₀⟩ := hex
      rcases List.mem_cons.mp hc₀ with heq | hc₀
      · exact absurd ⟨heq ▸ hk₀, heq ▸ hkind₀⟩ hc
      · obtain ⟨c₁, hc₁, hk₁, hkind₁, hmem⟩ := ih hseen' ⟨c₀, hc₀, hk₀, hkind₀⟩
        exact ⟨c₁, List.mem_cons_of_mem _ hc₁, hk₁, hkind₁, List.mem_append_right _ hmem⟩

end Emission

/-! ## The solutions: `simplifySystem` keeps them -/

section Solutions

/-- If every constraint of the system holds, so does every constraint of the
simplified system. -/
theorem holds_of_mem_simplifySystem {constraints : List PolyConstraint} {x : Assignment}
    (h : ∀ c ∈ constraints, c.Holds x) {e : PolyConstraint} (he : e ∈ simplifySystem constraints) :
    e.Holds x := by
  unfold simplifySystem at he
  obtain ⟨l, hl, hel⟩ := List.mem_flatten.mp he
  obtain ⟨seen, c, hc, rfl⟩ := mem_mapAccumL_snd _ _ _ _ hl
  exact holds_of_mem_emitAtKey h hc hel

/-- If every constraint of the simplified system holds, so does every
constraint of the system: the constraint emitted for its key implies it. -/
theorem holds_of_simplifySystem_holds {constraints : List PolyConstraint} {x : Assignment}
    (h : ∀ c ∈ simplifySystem constraints, c.Holds x) {d : PolyConstraint} (hd : d ∈ constraints) :
    d.Holds x := by
  obtain ⟨s, hs, hfirst, -, hall⟩ := exists_summaryOf_of_mem hd
  obtain ⟨c₀, -, hk₀, hkind₀, hemit⟩ :=
    exists_firstOccurrence_mem hs (seen := ∅) TreeMap.getD_emptyc hfirst
  have hc₀ : (simplifySystem.firstOccurrence s c₀).Holds x := h _ hemit
  by_cases hcond : s.otherKindPresent = true ∨ s.firstKind = .relationEq
  · -- the emitted constraint is the equation of the key
    rw [firstOccurrence_eq_eq hcond] at hc₀
    exact holds_of_constraintKey_eq_of_eq_holds hk₀ hc₀
  · -- the key has one relation only, and the emitted constraint has it
    rw [firstOccurrence_eq_self hcond] at hc₀
    rcases hall d hd rfl with hkind | hother
    · exact (holds_iff_of_constraintKey_eq_of_constraintKind_eq hk₀ (hkind₀.trans hkind.symm)
        x).mp hc₀
    · exact absurd (Or.inl hother) hcond

/-- **`simplifySystem` keeps the solutions.** An assignment satisfies the
simplified system exactly when it satisfies the system. This is for every
assignment: no sign condition. -/
theorem simplifySystem_holds_iff (constraints : List PolyConstraint) (x : Assignment) :
    (∀ c ∈ simplifySystem constraints, c.Holds x) ↔ (∀ c ∈ constraints, c.Holds x) :=
  ⟨fun h _ hd => holds_of_simplifySystem_holds h hd, fun h _ he => holds_of_mem_simplifySystem h he⟩

end Solutions

/-! ## The members: `simplifySystem` introduces nothing -/

section Members

/-- Every constraint `simplifySystem` returns is an input constraint, or the
`eq` of an input constraint's two sides. Only this direction holds: an input
constraint need not be returned. `lhs_rhs_of_mem_simplifySystem` is the form
for a proof that does not care about the relation. -/
theorem mem_simplifySystem {constraints : List PolyConstraint} {c : PolyConstraint}
    (h : c ∈ simplifySystem constraints) :
    ∃ c' ∈ constraints, c = c' ∨ c = .eq c'.lhs c'.rhs := by
  unfold simplifySystem at h
  obtain ⟨l, hl, hc⟩ := List.mem_flatten.mp h
  obtain ⟨seen, c', hc', rfl⟩ := mem_mapAccumL_snd _ _ _ _ hl
  rw [emitAtKey_snd] at hc
  obtain ⟨-, he | ⟨he, -⟩⟩ := of_mem_emitted hc
  · exact ⟨c', hc', Or.inl he⟩
  · exact ⟨c', hc', Or.inr he⟩

/-- **`simplifySystem` introduces nothing.** Every constraint it returns has
the left-hand side and the right-hand side of an input constraint. The
left-hand sides are equal as maps, so they have the same keys, keys with
coefficient 0 included. -/
theorem lhs_rhs_of_mem_simplifySystem {constraints : List PolyConstraint} {c : PolyConstraint}
    (h : c ∈ simplifySystem constraints) :
    ∃ c' ∈ constraints, c.lhs = c'.lhs ∧ c.rhs = c'.rhs := by
  obtain ⟨c', hc', he | he⟩ := mem_simplifySystem h
  · exact ⟨c', hc', he ▸ rfl, he ▸ rfl⟩
  · exact ⟨c', hc', he ▸ rfl, he ▸ rfl⟩

end Members

/-! ## Constant constraints

A constraint is constant when every coefficient of its left-hand side is 0.
Its left-hand side then has value 0 at every assignment, so whether it holds
does not depend on the assignment, and `isContradiction` decides it. -/

section Constants

/-- What `isConstantConstraint` tests: every coefficient of the left-hand side
is 0. A key with coefficient 0 is allowed. -/
theorem isConstantConstraint_iff (c : PolyConstraint) :
    isConstantConstraint c = true ↔ ∀ v, coeff c.lhs v = 0 :=
  toList_all_eq_zero_iff c.lhs

/-- The left-hand side of a constant constraint has value 0 at every
assignment. -/
theorem evalLinear_lhs_of_isConstantConstraint {c : PolyConstraint}
    (h : isConstantConstraint c = true) (x : Assignment) : evalLinear c.lhs x = 0 :=
  evalLinear_eq_zero_of_coeff _ _ ((isConstantConstraint_iff c).mp h)

/-- A constant constraint says that its relation holds between 0 and its
right-hand side. The right side does not mention the assignment. -/
theorem holds_iff_of_isConstantConstraint {c : PolyConstraint}
    (h : isConstantConstraint c = true) (x : Assignment) :
    c.Holds x ↔ (constraintKind c).Rel 0 c.rhs := by
  rw [holds_iff_rel, evalLinear_lhs_of_isConstantConstraint h]

/-- What `isContradiction` tests, for any constraint: its relation fails
between 0 and its right-hand side. -/
theorem isContradiction_iff_not_rel (c : PolyConstraint) :
    isContradiction c = true ↔ ¬(constraintKind c).Rel 0 c.rhs := by
  cases c with
  | leq l r => exact decide_eq_true_iff.trans Rat.not_le.symm
  | geq l r => exact decide_eq_true_iff.trans Rat.not_le.symm
  | eq l r => exact bne_iff_ne

/-- **A constant constraint is a contradiction exactly when it does not
hold**, at any assignment. -/
theorem isContradiction_iff_not_holds {c : PolyConstraint} (h : isConstantConstraint c = true)
    (x : Assignment) : isContradiction c = true ↔ ¬c.Holds x := by
  rw [isContradiction_iff_not_rel, holds_iff_of_isConstantConstraint h]

/-- A constant constraint that is not a contradiction holds, at every
assignment. This is why the constant constraints that
`contradictingConstantConstraints` does not report can be dropped. -/
theorem holds_iff_isContradiction_eq_false {c : PolyConstraint}
    (h : isConstantConstraint c = true) (x : Assignment) :
    c.Holds x ↔ isContradiction c = false := by
  rw [Bool.eq_false_iff, ne_eq, isContradiction_iff_not_holds h x, Classical.not_not]

/-- The members of `contradictingConstantConstraints`: the constraints of the
simplified system that are constant and cannot hold. -/
theorem mem_contradictingConstantConstraints {constraints : List PolyConstraint}
    {c : PolyConstraint} :
    c ∈ contradictingConstantConstraints constraints ↔
      c ∈ simplifySystem constraints ∧ isConstantConstraint c = true ∧
        isContradiction c = true := by
  rw [contradictingConstantConstraints, List.mem_filter, List.mem_filter, and_assoc]

/-- **A contradiction means no solution.** If `contradictingConstantConstraints`
finds a constraint, no assignment satisfies the system. This is the branch of
`findFeasibleSolutionReserving` that answers "infeasible" without running
phase one; there the hypothesis is `heq ▸ List.cons_ne_nil _ _`. -/
theorem not_holds_of_contradictingConstantConstraints_ne_nil {constraints : List PolyConstraint}
    (h : contradictingConstantConstraints constraints ≠ []) (x : Assignment) :
    ¬∀ c ∈ constraints, c.Holds x := by
  intro hall
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨hmem, hconst, hcontra⟩ := mem_contradictingConstantConstraints.mp hc
  exact (isContradiction_iff_not_holds hconst x).mp hcontra (holds_of_mem_simplifySystem hall hmem)

end Constants

/-! ## The variable constraints: what `runPhaseOne` keeps

`runPhaseOne` works on
`(simplifySystem constraints).filter (fun c => !isConstantConstraint c)`, its
`variableConstraints`. The theorems of this section are stated on that term.
It occurs in `runPhaseOne fuel reservedVars constraints` after
`unfold runPhaseOne; dsimp only` or `simp only [runPhaseOne]`, which reduce
the `let`s; it does not occur after `unfold runPhaseOne` alone. -/

section VariableConstraints

/-- The members of `variableConstraints`: the constraints of the simplified
system that are not constant. -/
theorem mem_variableConstraints {constraints : List PolyConstraint} {c : PolyConstraint} :
    c ∈ (simplifySystem constraints).filter (fun c => !isConstantConstraint c) ↔
      c ∈ simplifySystem constraints ∧ isConstantConstraint c = false := by
  simp only [List.mem_filter, Bool.not_eq_true']

/-- **Dropping the constant constraints keeps the solutions**, when none of
them is a contradiction. An assignment satisfies the constraints `runPhaseOne`
keeps exactly when it satisfies the system. The hypothesis is the `[]` branch
of the match in `findFeasibleSolutionReserving`. The filter is the term
`runPhaseOne` uses, once its `let`s are reduced: rewrite with this theorem
after `unfold runPhaseOne; dsimp only` or `simp only [runPhaseOne]`, not after
`unfold runPhaseOne` alone. -/
theorem variableConstraints_holds_iff {constraints : List PolyConstraint}
    (h : contradictingConstantConstraints constraints = []) (x : Assignment) :
    (∀ c ∈ (simplifySystem constraints).filter (fun c => !isConstantConstraint c), c.Holds x)
      ↔ (∀ c ∈ constraints, c.Holds x) := by
  refine Iff.trans ⟨fun hv c hc => ?_, fun hall c hc => hall c (mem_variableConstraints.mp hc).1⟩
    (simplifySystem_holds_iff constraints x)
  cases hconst : isConstantConstraint c with
  | false => exact hv c (mem_variableConstraints.mpr ⟨hc, hconst⟩)
  | true =>
    -- a constant constraint that failed would be in `contradictingConstantConstraints`
    rw [holds_iff_isContradiction_eq_false hconst x, Bool.eq_false_iff]
    intro hcontra
    have hmem := mem_contradictingConstantConstraints.mpr ⟨hc, hconst, hcontra⟩
    rw [h] at hmem
    exact List.not_mem_nil hmem

/-- Every constraint `runPhaseOne` keeps has a variable with a nonzero
coefficient. No later proof is known to need this; it is kept because its
proof is three lines. -/
theorem exists_coeff_ne_zero_of_mem_variableConstraints {constraints : List PolyConstraint}
    {c : PolyConstraint}
    (h : c ∈ (simplifySystem constraints).filter (fun c => !isConstantConstraint c)) :
    ∃ v, coeff c.lhs v ≠ 0 := by
  have hconst : ¬isConstantConstraint c = true :=
    Bool.eq_false_iff.mp (mem_variableConstraints.mp h).2
  rw [isConstantConstraint_iff] at hconst
  exact Classical.not_forall.mp hconst

/-- A key of a constraint `runPhaseOne` keeps is a key of an input constraint,
a key with coefficient 0 included. This is the form for the fresh-id argument
of phase one: `runPhaseOne` allocates slack variables above the largest
variable of the input, and `evalLinear_insert_of_not_mem` asks that the new
variable is not a key of the row. The conclusion is the second disjunct of
`Mentions objs constraints v`, for any `objs`. -/
theorem mem_lhs_of_mem_variableConstraints {constraints : List PolyConstraint}
    {c : PolyConstraint} {v : Var}
    (h : c ∈ (simplifySystem constraints).filter (fun c => !isConstantConstraint c))
    (hv : v ∈ c.lhs) : ∃ c' ∈ constraints, v ∈ c'.lhs := by
  obtain ⟨c', hc', hl, -⟩ := lhs_rhs_of_mem_simplifySystem (mem_variableConstraints.mp h).1
  exact ⟨c', hc', hl ▸ hv⟩

end VariableConstraints

end Linear.Simplex
