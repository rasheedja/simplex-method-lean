import Linear.Simplex.Solver.TwoPhase
import Linear.Simplex.Proofs.LinearExpr

/-!
Plan-review scratch (round 1): items 1 to 6 of the plan, proved. Run from the
worktree root:

    nix develop -c lake env lean docs/process/proof-simplify-system/scratch/Prove.lean

The proofs use bare `simp` and `simpa` in places (no `grind`). They are
evidence that the statements hold and that the route works, not proofs in the
style the plan's rules ask for. Output: `prove.out`.
-/

namespace Linear.Simplex

set_option autoImplicit false

open Std

/-! ## What a relation says, and what a key fixes -/

/-- The relation a `RelationKind` stands for. -/
def RelationKind.Rel : RelationKind → SimplexNum → SimplexNum → Prop
  | .relationLeq, a, b => a ≤ b
  | .relationGeq, a, b => a ≥ b
  | .relationEq, a, b => a = b

/-- `Holds` through the three things `simplifySystem` looks at: the kind, the
left-hand side and the right-hand side. -/
theorem holds_iff_rel (c : PolyConstraint) (x : Assignment) :
    c.Holds x ↔ (constraintKind c).Rel (evalLinear c.lhs x) c.rhs := by
  cases c <;> exact Iff.rfl

/-- An equation implies each of the three relations. -/
theorem RelationKind.rel_of_eq (k : RelationKind) {a b : SimplexNum} (h : a = b) : k.Rel a b := by
  subst h
  cases k
  · exact Rat.le_refl
  · exact Rat.le_refl
  · rfl

/-- Two different relations together are the equation. -/
theorem RelationKind.eq_of_rel_of_rel {k k' : RelationKind} (hne : k ≠ k') {a b : SimplexNum}
    (h : k.Rel a b) (h' : k'.Rel a b) : a = b := by
  cases k <;> cases k' <;> simp only [RelationKind.Rel, ne_eq, not_true_eq_false] at h h' hne
  · exact Rat.le_antisymm h h'
  · exact h'
  · exact Rat.le_antisymm h' h
  · exact h'
  · exact h
  · exact h

/-- Constraints with one key have the same value and the same right-hand side. -/
theorem evalLinear_eq_of_constraintKey_eq {c c' : PolyConstraint} (x : Assignment)
    (h : constraintKey c = constraintKey c') :
    evalLinear c.lhs x = evalLinear c'.lhs x ∧ c.rhs = c'.rhs := by
  simp only [constraintKey, Prod.mk.injEq] at h
  rw [evalLinear_eq_sum, evalLinear_eq_sum, h.1]
  exact ⟨rfl, h.2⟩

/-- Same key and same kind: the same statement. -/
theorem holds_iff_of_key_eq_of_kind_eq {c d : PolyConstraint} (x : Assignment)
    (hkey : constraintKey c = constraintKey d) (hkind : constraintKind c = constraintKind d) :
    c.Holds x ↔ d.Holds x := by
  obtain ⟨he, hr⟩ := evalLinear_eq_of_constraintKey_eq x hkey
  rw [holds_iff_rel, holds_iff_rel, hkind, he, hr]

/-- Same key, and the equation of one holds: the other holds. -/
theorem holds_of_key_eq_of_eq_holds {c d : PolyConstraint} (x : Assignment)
    (hkey : constraintKey c = constraintKey d) (h : (PolyConstraint.eq c.lhs c.rhs).Holds x) :
    d.Holds x := by
  obtain ⟨he, hr⟩ := evalLinear_eq_of_constraintKey_eq x hkey
  rw [holds_iff_rel]
  exact RelationKind.rel_of_eq _ (he ▸ hr ▸ h)

/-- Same key, different kinds, both hold: the equation holds. -/
theorem eq_holds_of_key_eq_of_kind_ne {c d : PolyConstraint} (x : Assignment)
    (hkey : constraintKey d = constraintKey c) (hkind : constraintKind d ≠ constraintKind c)
    (hc : c.Holds x) (hd : d.Holds x) : (PolyConstraint.eq c.lhs c.rhs).Holds x := by
  obtain ⟨he, hr⟩ := evalLinear_eq_of_constraintKey_eq x hkey
  rw [holds_iff_rel] at hc hd
  rw [he, hr] at hd
  exact RelationKind.eq_of_rel_of_rel hkind hd hc

/-! ## `summaries`: what the summary of a key says about the list -/

/-- What the summary `s` stored at key `k` says about the constraints `cs`.
`firstKindCount` is not mentioned: nothing below needs it. -/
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

/-- The invariant of the fold in `summaries`. -/
def SummariesInv (m : TreeMap ConstraintKey RelationSummary) (cs : List PolyConstraint) : Prop :=
  (∀ k s, m[k]? = some s → SummaryOf cs k s) ∧ (∀ c ∈ cs, constraintKey c ∈ m)

theorem summariesInv_step (m : TreeMap ConstraintKey RelationSummary) (pre : List PolyConstraint)
    (c : PolyConstraint) (h : SummariesInv m pre) :
    SummariesInv
      (insertWith mergeRelationSummary (constraintKey c) (singleRelationSummary (constraintKind c)) m)
      (pre ++ [c]) := by
  obtain ⟨hsum, hmem⟩ := h
  refine ⟨?_, ?_⟩
  · intro k s hs
    rw [getElem?_insertWith] at hs
    by_cases hk : compare (constraintKey c) k = .eq
    · have hck : constraintKey c = k := LawfulEqCmp.eq_of_compare hk
      simp only [hk, ↓reduceIte] at hs
      cases hold : m[constraintKey c]? with
      | none =>
        rw [hold] at hs
        have hs' : s = singleRelationSummary (constraintKind c) := (Option.some.inj hs).symm
        subst hs'
        have hnone : ∀ c' ∈ pre, constraintKey c' ≠ k := by
          intro c' hc' hk'
          have := hmem c' hc'
          rw [hk', ← hck] at this
          exact not_mem_of_getElem?_eq_none hold this
        refine ⟨⟨c, by simp, hck, rfl⟩, ?_, ?_⟩
        · intro hf
          simp [singleRelationSummary] at hf
        · intro c' hc' hk'
          rcases List.mem_append.mp hc' with hc' | hc'
          · exact absurd hk' (hnone c' hc')
          · have : c' = c := by simpa using hc'
            subst this
            exact Or.inl rfl
      | some old =>
        rw [hold] at hs
        have hs' : s = mergeRelationSummary (singleRelationSummary (constraintKind c)) old :=
          (Option.some.inj hs).symm
        subst hs'
        obtain ⟨hfirst, hother, hall⟩ := hsum _ _ (hck ▸ hold)
        refine ⟨?_, ?_, ?_⟩
        · obtain ⟨c0, hc0, hk0, hkind0⟩ := hfirst
          exact ⟨c0, List.mem_append_left _ hc0, hk0, hkind0⟩
        · intro hf
          simp only [mergeRelationSummary, singleRelationSummary, Bool.or_eq_true, bne_iff_ne] at hf
          rcases hf with hf | hf
          · obtain ⟨c0, hc0, hk0, hkind0⟩ := hother hf
            exact ⟨c0, List.mem_append_left _ hc0, hk0, hkind0⟩
          · exact ⟨c, by simp, hck, hf⟩
        · intro c' hc' hk'
          simp only [mergeRelationSummary, singleRelationSummary, Bool.or_eq_true, bne_iff_ne]
          rcases List.mem_append.mp hc' with hc' | hc'
          · rcases hall c' hc' hk' with h1 | h1
            · exact Or.inl h1
            · exact Or.inr (Or.inl h1)
          · have : c' = c := by simpa using hc'
            subst this
            by_cases hkind : constraintKind c' = old.firstKind
            · exact Or.inl hkind
            · exact Or.inr (Or.inr hkind)
    · simp only [hk, ↓reduceIte] at hs
      have hck : constraintKey c ≠ k := fun e => hk (e ▸ ReflCmp.compare_self)
      obtain ⟨hfirst, hother, hall⟩ := hsum k s hs
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨c0, hc0, hk0, hkind0⟩ := hfirst
        exact ⟨c0, List.mem_append_left _ hc0, hk0, hkind0⟩
      · intro hf
        obtain ⟨c0, hc0, hk0, hkind0⟩ := hother hf
        exact ⟨c0, List.mem_append_left _ hc0, hk0, hkind0⟩
      · intro c' hc' hk'
        rcases List.mem_append.mp hc' with hc' | hc'
        · exact hall c' hc' hk'
        · have : c' = c := by simpa using hc'
          subst this
          exact absurd hk' hck
  · intro c' hc'
    rw [mem_insertWith]
    rcases List.mem_append.mp hc' with hc' | hc'
    · exact Or.inr (hmem c' hc')
    · have : c' = c := by simpa using hc'
      subst this
      exact Or.inl ReflCmp.compare_self

/-- The summaries describe the list they were built from. -/
theorem summariesInv_summaries (cs : List PolyConstraint) :
    SummariesInv (simplifySystem.summaries cs) cs := by
  have key : ∀ (cs pre : List PolyConstraint) (m : TreeMap ConstraintKey RelationSummary),
      SummariesInv m pre →
      SummariesInv
        (cs.foldl
          (fun acc constraint =>
            insertWith mergeRelationSummary (constraintKey constraint)
              (singleRelationSummary (constraintKind constraint)) acc) m)
        (pre ++ cs) := by
    intro cs
    induction cs with
    | nil => intro pre m h; simpa using h
    | cons c cs ih =>
      intro pre m h
      have := ih (pre ++ [c]) _ (summariesInv_step m pre c h)
      simpa using this
  have h0 : SummariesInv (∅ : TreeMap ConstraintKey RelationSummary) [] :=
    ⟨fun k s hs => by simp at hs, fun c hc => by simp at hc⟩
  simpa [simplifySystem.summaries] using key cs [] ∅ h0

/-! ## `emitted` and `emitAtKey` -/

/-- What `emitted` can emit: only for a constraint of the summary's relation,
and then the constraint itself or, if the summary says so, its equation. -/
theorem of_mem_emitted {s : RelationSummary} {n : Nat} {c e : PolyConstraint}
    (h : e ∈ simplifySystem.emitted s n c) :
    constraintKind c = s.firstKind ∧
      (e = c ∨ (e = .eq c.lhs c.rhs ∧ (s.otherKindPresent = true ∨ s.firstKind = .relationEq))) := by
  simp only [simplifySystem.emitted, simplifySystem.firstOccurrence] at h
  split at h
  · simp at h
  · rename_i hkind
    have hkind' : constraintKind c = s.firstKind := by simpa using hkind
    refine ⟨hkind', ?_⟩
    split at h
    · split at h
      · rename_i hcond
        refine Or.inr ⟨by simpa using h, ?_⟩
        simpa using hcond
      · exact Or.inl (by simpa using h)
    · split at h
      · exact Or.inl (by simpa using h)
      · simp at h

/-- The first constraint of the summary's relation is emitted as `firstOccurrence`. -/
theorem emitted_zero {s : RelationSummary} {c : PolyConstraint}
    (h : constraintKind c = s.firstKind) :
    simplifySystem.emitted s 0 c = [simplifySystem.firstOccurrence s c] := by
  simp [simplifySystem.emitted, h]

/-- The summary `emitAtKey` uses, when the key has one. -/
theorem getD_summaries_of_getElem? {summaries : TreeMap ConstraintKey RelationSummary}
    {k : ConstraintKey} {s d : RelationSummary} (h : summaries[k]? = some s) :
    summaries.getD k d = s := by
  rw [TreeMap.getD_eq_getD_getElem?, h, Option.getD_some]

/-! ## Direction 1: what is emitted follows from the input -/

theorem holds_of_mem_emitAtKey (cs : List PolyConstraint) (x : Assignment)
    (hcs : ∀ c ∈ cs, c.Holds x) (seen : TreeMap ConstraintKey Nat) (c e : PolyConstraint)
    (hc : c ∈ cs) (he : e ∈ (simplifySystem.emitAtKey (simplifySystem.summaries cs) seen c).2) :
    e.Holds x := by
  simp only [simplifySystem.emitAtKey] at he
  obtain ⟨hkind, he | ⟨he, hcond⟩⟩ := of_mem_emitted he
  · exact he ▸ hcs c hc
  · subst he
    obtain ⟨s, hs⟩ : ∃ s, (simplifySystem.summaries cs)[constraintKey c]? = some s := by
      have := (summariesInv_summaries cs).2 c hc
      rw [TreeMap.mem_iff_isSome_getElem?] at this
      exact Option.isSome_iff_exists.mp this
    rw [getD_summaries_of_getElem? hs] at hkind hcond
    rcases hcond with hother | hfirst
    · obtain ⟨d, hd, hkey, hne⟩ := ((summariesInv_summaries cs).1 _ _ hs).other hother
      exact eq_holds_of_key_eq_of_kind_ne x hkey (hkind ▸ hne) (hcs c hc) (hcs d hd)
    · have := hcs c hc
      rw [holds_iff_rel, hkind, hfirst] at this
      exact this

theorem mem_mapAccumL_snd {σ α β : Type} (f : σ → α → σ × β) (s : σ) (xs : List α) (y : β)
    (h : y ∈ (mapAccumL f s xs).2) : ∃ s' x, x ∈ xs ∧ y = (f s' x).2 := by
  induction xs generalizing s with
  | nil => simp at h
  | cons x xs ih =>
    rw [mapAccumL_cons, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨s, x, by simp, h⟩
    · obtain ⟨s', x', hx, hy⟩ := ih _ h
      exact ⟨s', x', by simp [hx], hy⟩

/-! ## Direction 2: every key's first constraint is emitted -/

/-- From a state that has not counted the key `k` yet, a run over a list with a
constraint of `k` and the summary's relation emits `firstOccurrence` of one. -/
theorem exists_firstOccurrence_mem (summaries : TreeMap ConstraintKey RelationSummary)
    (k : ConstraintKey) (s : RelationSummary) (hs : summaries[k]? = some s)
    (cs : List PolyConstraint) (seen : TreeMap ConstraintKey Nat) (hseen : seen.getD k 0 = 0)
    (hex : ∃ c ∈ cs, constraintKey c = k ∧ constraintKind c = s.firstKind) :
    ∃ c ∈ cs, constraintKey c = k ∧ constraintKind c = s.firstKind ∧
      simplifySystem.firstOccurrence s c
        ∈ (mapAccumL (simplifySystem.emitAtKey summaries) seen cs).2.flatten := by
  induction cs generalizing seen with
  | nil => simp at hex
  | cons c cs ih =>
    rw [mapAccumL_cons, List.flatten_cons]
    by_cases hc : constraintKey c = k ∧ constraintKind c = s.firstKind
    · refine ⟨c, by simp, hc.1, hc.2, List.mem_append_left _ ?_⟩
      simp only [simplifySystem.emitAtKey]
      rw [hc.1, getD_summaries_of_getElem? hs, hseen, emitted_zero hc.2]
      simp
    · have hseen' : (simplifySystem.emitAtKey summaries seen c).1.getD k 0 = 0 := by
        simp only [simplifySystem.emitAtKey]
        split
        · rename_i hkind
          by_cases hk : constraintKey c = k
          · rw [hk, getD_summaries_of_getElem? hs] at hkind
            exact absurd ⟨hk, by simpa using hkind⟩ hc
          · rw [TreeMap.getD_insert]
            have : compare (constraintKey c) k ≠ .eq := fun e => hk (LawfulEqCmp.eq_of_compare e)
            simp only [this, ↓reduceIte]
            exact hseen
        · exact hseen
      obtain ⟨c0, hc0, hk0, hkind0⟩ := hex
      have hc0' : c0 ∈ cs := by
        rcases List.mem_cons.mp hc0 with h | h
        · exact absurd ⟨h ▸ hk0, h ▸ hkind0⟩ hc
        · exact h
      obtain ⟨c1, hc1, hk1, hkind1, hmem⟩ := ih _ hseen' ⟨c0, hc0', hk0, hkind0⟩
      exact ⟨c1, List.mem_cons_of_mem _ hc1, hk1, hkind1, List.mem_append_right _ hmem⟩

/-! ## Item 1 -/

/-- **Item 1.** `simplifySystem` keeps the solutions. -/
theorem simplifySystem_holds_iff (constraints : List PolyConstraint) (x : Assignment) :
    (∀ c ∈ simplifySystem constraints, c.Holds x) ↔ (∀ c ∈ constraints, c.Holds x) := by
  constructor
  · intro h d hd
    obtain ⟨hsum, hmem⟩ := summariesInv_summaries constraints
    obtain ⟨s, hs⟩ : ∃ s, (simplifySystem.summaries constraints)[constraintKey d]? = some s := by
      have := hmem d hd
      rw [TreeMap.mem_iff_isSome_getElem?] at this
      exact Option.isSome_iff_exists.mp this
    obtain ⟨hfirst, -, hall⟩ := hsum _ _ hs
    obtain ⟨c0, -, hk0, hkind0, hemit⟩ :=
      exists_firstOccurrence_mem _ _ s hs constraints ∅ (by simp) hfirst
    have hc0 := h _ hemit
    simp only [simplifySystem.firstOccurrence] at hc0
    split at hc0
    · exact holds_of_key_eq_of_eq_holds x hk0 hc0
    · rename_i hcond
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hcond
      rcases hall d hd rfl with hkind | hother
      · exact (holds_iff_of_key_eq_of_kind_eq x hk0 (hkind0.trans hkind.symm)).mp hc0
      · rw [hcond.1] at hother
        exact absurd hother (by simp)
  · intro h e he
    simp only [simplifySystem, List.mem_flatten] at he
    obtain ⟨l, hl, hel⟩ := he
    obtain ⟨seen, c, hc, rfl⟩ := mem_mapAccumL_snd _ _ _ _ hl
    exact holds_of_mem_emitAtKey constraints x h seen c e hc hel

/-! ## Item 2 -/

/-- Every constraint `simplifySystem` returns is an input constraint, or the
`eq` of an input constraint's two sides. -/
theorem mem_simplifySystem (cs : List PolyConstraint) (c : PolyConstraint)
    (h : c ∈ simplifySystem cs) : ∃ c' ∈ cs, c = c' ∨ c = .eq c'.lhs c'.rhs := by
  simp only [simplifySystem, List.mem_flatten] at h
  obtain ⟨l, hl, hc⟩ := h
  obtain ⟨seen, c', hc', rfl⟩ := mem_mapAccumL_snd _ _ _ _ hl
  simp only [simplifySystem.emitAtKey] at hc
  obtain ⟨-, he | ⟨he, -⟩⟩ := of_mem_emitted hc
  · exact ⟨c', hc', Or.inl he⟩
  · exact ⟨c', hc', Or.inr he⟩

/-- **Item 2**, as the plan states it. -/
theorem lhs_rhs_of_mem_simplifySystem {constraints : List PolyConstraint} {c : PolyConstraint}
    (h : c ∈ simplifySystem constraints) :
    ∃ c' ∈ constraints, c.lhs = c'.lhs ∧ c.rhs = c'.rhs := by
  obtain ⟨c', hc', he | he⟩ := mem_simplifySystem _ _ h
  · exact ⟨c', hc', he ▸ rfl, he ▸ rfl⟩
  · exact ⟨c', hc', he ▸ rfl, he ▸ rfl⟩

/-! ## Item 3 -/

/-- **Item 3a.** -/
theorem isConstantConstraint_iff (c : PolyConstraint) :
    isConstantConstraint c = true ↔ ∀ v, coeff c.lhs v = 0 :=
  toList_all_eq_zero_iff c.lhs

theorem evalLinear_lhs_of_isConstantConstraint {c : PolyConstraint}
    (h : isConstantConstraint c = true) (x : Assignment) : evalLinear c.lhs x = 0 :=
  evalLinear_eq_zero_of_coeff _ _ ((isConstantConstraint_iff c).mp h)

/-- **Item 3b.** -/
theorem isContradiction_iff_not_holds {c : PolyConstraint} (h : isConstantConstraint c = true)
    (x : Assignment) : isContradiction c = true ↔ ¬ c.Holds x := by
  have h0 := evalLinear_lhs_of_isConstantConstraint h x
  cases c with
  | leq l r =>
    simp only [PolyConstraint.lhs] at h0
    simp only [isContradiction, PolyConstraint.Holds, h0, decide_eq_true_eq, Rat.not_le]
  | geq l r =>
    simp only [PolyConstraint.lhs] at h0
    simp only [isContradiction, PolyConstraint.Holds, h0, decide_eq_true_eq, ge_iff_le, Rat.not_le]
  | eq l r =>
    simp only [PolyConstraint.lhs] at h0
    simp only [isContradiction, PolyConstraint.Holds, h0, bne_iff_ne, ne_eq]

/-! ## Item 4 -/

/-- **Item 4.** -/
theorem not_holds_of_contradictingConstantConstraints_ne_nil {constraints : List PolyConstraint}
    (h : contradictingConstantConstraints constraints ≠ []) (x : Assignment) :
    ¬ ∀ c ∈ constraints, c.Holds x := by
  intro hall
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ h
  simp only [contradictingConstantConstraints, List.mem_filter] at hc
  obtain ⟨⟨hmem, hconst⟩, hcontra⟩ := hc
  exact (isContradiction_iff_not_holds hconst x).mp hcontra
    ((simplifySystem_holds_iff constraints x).mpr hall c hmem)

/-! ## Item 5 -/

/-- **Item 5.** -/
theorem variableConstraints_holds_iff {constraints : List PolyConstraint}
    (h : contradictingConstantConstraints constraints = []) (x : Assignment) :
    (∀ c ∈ (simplifySystem constraints).filter (fun c => !isConstantConstraint c), c.Holds x)
      ↔ (∀ c ∈ constraints, c.Holds x) := by
  refine Iff.trans ?_ (simplifySystem_holds_iff constraints x)
  constructor
  · intro hv c hc
    cases hconst : isConstantConstraint c with
    | false => exact hv c (List.mem_filter.mpr ⟨hc, by simp [hconst]⟩)
    | true =>
      apply Classical.byContradiction
      intro hnot
      have hmem : c ∈ contradictingConstantConstraints constraints := by
        simp only [contradictingConstantConstraints, List.mem_filter]
        exact ⟨⟨hc, hconst⟩, (isContradiction_iff_not_holds hconst x).mpr hnot⟩
      rw [h] at hmem
      simp at hmem
  · intro hall c hc
    exact hall c (List.mem_filter.mp hc).1

/-! ## Item 6 -/

/-- **Item 6.** -/
theorem exists_coeff_ne_zero_of_mem_variableConstraints {constraints : List PolyConstraint}
    {c : PolyConstraint}
    (h : c ∈ (simplifySystem constraints).filter (fun c => !isConstantConstraint c)) :
    ∃ v, coeff c.lhs v ≠ 0 := by
  have hconst : ¬ isConstantConstraint c = true := by simpa using (List.mem_filter.mp h).2
  rw [isConstantConstraint_iff] at hconst
  exact Classical.not_forall.mp hconst

/-! ## Coverage: the variables of the surviving constraints -/

/-- `collectAllVars` is `Mentions`. Here only to show that the chain to
`maxVar` closes: the planner brief of `proof/transforms` assigns this lemma to
that branch, so it should not be proved on this one as well. -/
theorem mem_collectAllVars (objs : List ObjectiveFunction) (constraints : List PolyConstraint)
    (v : Var) : v ∈ collectAllVars objs constraints ↔ Mentions objs constraints v := by
  simp only [collectAllVars, Mentions, mem_unions_append, mem_unions_map, mem_keysSet]

/-- A key of a surviving constraint is a key of an input constraint. -/
theorem mem_lhs_of_mem_variableConstraints {constraints : List PolyConstraint}
    {c : PolyConstraint} {v : Var}
    (h : c ∈ (simplifySystem constraints).filter (fun c => !isConstantConstraint c))
    (hv : v ∈ c.lhs) : ∃ c' ∈ constraints, v ∈ c'.lhs := by
  obtain ⟨c', hc', hl, -⟩ := lhs_rhs_of_mem_simplifySystem (List.mem_filter.mp h).1
  exact ⟨c', hc', hl ▸ hv⟩

/-- The form the fresh-id argument of `runPhaseOne` uses. -/
theorem mem_collectAllVars_of_mem_variableConstraints {constraints : List PolyConstraint}
    {c : PolyConstraint} {v : Var} (objs : List ObjectiveFunction)
    (h : c ∈ (simplifySystem constraints).filter (fun c => !isConstantConstraint c))
    (hv : v ∈ c.lhs) : v ∈ collectAllVars objs constraints :=
  (mem_collectAllVars _ _ _).mpr (Or.inr (mem_lhs_of_mem_variableConstraints h hv))

/-! ## The call sites

Whether the filter of item 5 is the term `runPhaseOne` uses is checked in
`Filter.lean`. -/

set_option linter.unusedVariables false in
-- The two branches of `findFeasibleSolutionReserving` give the hypotheses of
-- items 4 and 5 in these forms.
example (fuel : Nat) (reservedVars : TreeSet Var) (cs : List PolyConstraint)
    (r : Option FeasibleSystem) (h : findFeasibleSolutionReserving fuel reservedVars cs = .ok r) :
    True := by
  unfold findFeasibleSolutionReserving at h
  split at h
  · rename_i hd tl heq
    have : ∀ x, ¬ ∀ c ∈ cs, c.Holds x :=
      not_holds_of_contradictingConstantConstraints_ne_nil (heq ▸ List.cons_ne_nil _ _)
    trivial
  · rename_i heq
    have : ∀ x, (∀ c ∈ (simplifySystem cs).filter (fun c => !isConstantConstraint c), c.Holds x)
        ↔ (∀ c ∈ cs, c.Holds x) := variableConstraints_holds_iff heq
    trivial

#print axioms simplifySystem_holds_iff
#print axioms lhs_rhs_of_mem_simplifySystem
#print axioms isConstantConstraint_iff
#print axioms isContradiction_iff_not_holds
#print axioms not_holds_of_contradictingConstantConstraints_ne_nil
#print axioms variableConstraints_holds_iff
#print axioms exists_coeff_ne_zero_of_mem_variableConstraints
#print axioms mem_collectAllVars_of_mem_variableConstraints

end Linear.Simplex
