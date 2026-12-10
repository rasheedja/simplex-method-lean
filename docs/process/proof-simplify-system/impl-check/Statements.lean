import Linear

/-!
Every statement of `plan.md` (Revision 2) and of `plan-review-round1.md`,
restated here as the plan and the review write it and closed with the library
theorem. The library differs from those texts in which arguments are implicit,
and in one split (`evalLinear_eq_of_constraintKey_eq`); this file checks that
each written statement still follows in one step.

    nix develop -c lake env lean docs/process/proof-simplify-system/impl-check/Statements.lean

The expected result is exit 0 and no output.
-/

set_option autoImplicit false

open Linear.Simplex Std

namespace SimplifySystemStatements

/-! ## The plan, items 1 to 6, with the binders of Revision 2 -/

-- Item 1.
example (constraints : List PolyConstraint) (x : Assignment) :
    (∀ c ∈ simplifySystem constraints, c.Holds x) ↔ (∀ c ∈ constraints, c.Holds x) :=
  simplifySystem_holds_iff constraints x

-- Item 2, the disjunction (`review-scratch` and `scratch/Prove.lean` form).
example (cs : List PolyConstraint) (c : PolyConstraint) (h : c ∈ simplifySystem cs) :
    ∃ c' ∈ cs, c = c' ∨ c = .eq c'.lhs c'.rhs :=
  mem_simplifySystem h

-- Item 2, as the plan states it. The equality of left-hand sides is equality of maps.
example (constraints : List PolyConstraint) (c : PolyConstraint) :
    c ∈ simplifySystem constraints → ∃ c' ∈ constraints, c.lhs = c'.lhs ∧ c.rhs = c'.rhs :=
  lhs_rhs_of_mem_simplifySystem

-- Item 2, the corollary of review point 5.
example {constraints : List PolyConstraint} {c : PolyConstraint} {v : Var}
    (h : c ∈ (simplifySystem constraints).filter (fun c => !isConstantConstraint c))
    (hv : v ∈ c.lhs) : ∃ c' ∈ constraints, v ∈ c'.lhs :=
  mem_lhs_of_mem_variableConstraints h hv

-- Item 3, first part.
example (c : PolyConstraint) : isConstantConstraint c = true ↔ ∀ v, coeff c.lhs v = 0 :=
  isConstantConstraint_iff c

example (c : PolyConstraint) (h : isConstantConstraint c = true) (x : Assignment) :
    evalLinear c.lhs x = 0 :=
  evalLinear_lhs_of_isConstantConstraint h x

-- Item 3, second part: for every `x`.
example (c : PolyConstraint) (h : isConstantConstraint c = true) :
    ∀ x : Assignment, isContradiction c = true ↔ ¬ c.Holds x :=
  isContradiction_iff_not_holds h

-- Item 4.
example {constraints : List PolyConstraint}
    (h : contradictingConstantConstraints constraints ≠ []) (x : Assignment) :
    ¬ ∀ c ∈ constraints, c.Holds x :=
  not_holds_of_contradictingConstantConstraints_ne_nil h x

-- Item 5.
example {constraints : List PolyConstraint}
    (h : contradictingConstantConstraints constraints = []) (x : Assignment) :
    (∀ c ∈ (simplifySystem constraints).filter (fun c => !isConstantConstraint c), c.Holds x)
      ↔ (∀ c ∈ constraints, c.Holds x) :=
  variableConstraints_holds_iff h x

-- Item 6.
example {constraints : List PolyConstraint} {c : PolyConstraint}
    (h : c ∈ (simplifySystem constraints).filter (fun c => !isConstantConstraint c)) :
    ∃ v, coeff c.lhs v ≠ 0 :=
  exists_coeff_ne_zero_of_mem_variableConstraints h

/-! ## The review's route (point 3) -/

-- `RelationKind.Rel`, by cases.
example (a b : SimplexNum) : RelationKind.relationLeq.Rel a b ↔ a ≤ b := Iff.rfl
example (a b : SimplexNum) : RelationKind.relationGeq.Rel a b ↔ a ≥ b := Iff.rfl
example (a b : SimplexNum) : RelationKind.relationEq.Rel a b ↔ a = b := Iff.rfl

example (c : PolyConstraint) (x : Assignment) :
    c.Holds x ↔ (constraintKind c).Rel (evalLinear c.lhs x) c.rhs :=
  holds_iff_rel c x

example (k : RelationKind) {a b : SimplexNum} (h : a = b) : k.Rel a b :=
  RelationKind.rel_of_eq k h

example {k k' : RelationKind} (hne : k ≠ k') {a b : SimplexNum} (h : k.Rel a b)
    (h' : k'.Rel a b) : a = b :=
  RelationKind.eq_of_rel_of_rel hne h h'

-- `SummaryOf`: the three fields, as the review writes them.
example (cs : List PolyConstraint) (k : ConstraintKey) (s : RelationSummary) :
    SummaryOf cs k s ↔
      (∃ c ∈ cs, constraintKey c = k ∧ constraintKind c = s.firstKind) ∧
      (s.otherKindPresent = true →
        ∃ c ∈ cs, constraintKey c = k ∧ constraintKind c ≠ s.firstKind) ∧
      (∀ c ∈ cs, constraintKey c = k →
        constraintKind c = s.firstKind ∨ s.otherKindPresent = true) :=
  ⟨fun h => ⟨h.first, h.other, h.all⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

-- `SummariesInv`: the definition.
example (m : TreeMap ConstraintKey RelationSummary) (cs : List PolyConstraint) :
    SummariesInv m cs ↔
      (∀ k s, m[k]? = some s → SummaryOf cs k s) ∧ (∀ c ∈ cs, constraintKey c ∈ m) :=
  Iff.rfl

example (m : TreeMap ConstraintKey RelationSummary) (pre : List PolyConstraint)
    (c : PolyConstraint) (h : SummariesInv m pre) :
    SummariesInv
      (insertWith mergeRelationSummary (constraintKey c)
        (singleRelationSummary (constraintKind c)) m)
      (pre ++ [c]) :=
  summariesInv_step h c

example (cs : List PolyConstraint) : SummariesInv (simplifySystem.summaries cs) cs :=
  summariesInv_summaries cs

example {s : RelationSummary} {n : Nat} {c e : PolyConstraint}
    (h : e ∈ simplifySystem.emitted s n c) :
    constraintKind c = s.firstKind ∧
      (e = c ∨
        (e = .eq c.lhs c.rhs ∧ (s.otherKindPresent = true ∨ s.firstKind = .relationEq))) :=
  of_mem_emitted h

example (summaries : TreeMap ConstraintKey RelationSummary) (k : ConstraintKey)
    (s : RelationSummary) (hs : summaries[k]? = some s) (cs : List PolyConstraint)
    (seen : TreeMap ConstraintKey Nat) (hseen : seen.getD k 0 = 0)
    (hex : ∃ c ∈ cs, constraintKey c = k ∧ constraintKind c = s.firstKind) :
    ∃ c ∈ cs, constraintKey c = k ∧ constraintKind c = s.firstKind ∧
      simplifySystem.firstOccurrence s c
        ∈ (mapAccumL (simplifySystem.emitAtKey summaries) seen cs).2.flatten :=
  exists_firstOccurrence_mem hs hseen hex

/-! ## The review's pieces (point 4) -/

-- The conjunction of `scratch/Prove.lean`; the library has it as two lemmas.
example {c c' : PolyConstraint} (x : Assignment) (h : constraintKey c = constraintKey c') :
    evalLinear c.lhs x = evalLinear c'.lhs x ∧ c.rhs = c'.rhs :=
  ⟨evalLinear_eq_of_constraintKey_eq h x, rhs_eq_of_constraintKey_eq h⟩

example {σ α β : Type} (f : σ → α → σ × β) (s : σ) (xs : List α) (y : β)
    (h : y ∈ (mapAccumL f s xs).2) : ∃ s' x, x ∈ xs ∧ y = (f s' x).2 :=
  mem_mapAccumL_snd f s xs y h

end SimplifySystemStatements
