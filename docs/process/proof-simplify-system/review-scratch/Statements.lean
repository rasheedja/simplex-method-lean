import Linear

/-!
Review scratch (round 1): every agreed statement, restated here from `plan.md`
(Revision 2) and `plan-review-round1.md`, and closed with the library theorem.
A library theorem with an added hypothesis or a weaker conclusion would not
close its statement. Run from the worktree root, after `lake build`:

    nix develop -c lake env lean docs/process/proof-simplify-system/review-scratch/Statements.lean

Expected: no errors, and the `#print axioms` lines at the end.
-/

set_option autoImplicit false

open Linear.Simplex Std

namespace ReviewStatements

universe u v w

/-! ## Items 1 to 6 -/

-- Item 1.
example (constraints : List PolyConstraint) (x : Assignment) :
    (∀ c ∈ simplifySystem constraints, c.Holds x) ↔ (∀ c ∈ constraints, c.Holds x) :=
  simplifySystem_holds_iff constraints x

-- Item 2, the disjunction.
example (cs : List PolyConstraint) (c : PolyConstraint) (h : c ∈ simplifySystem cs) :
    ∃ c' ∈ cs, c = c' ∨ c = .eq c'.lhs c'.rhs :=
  mem_simplifySystem h

-- Item 2, as the plan states it.
example (constraints : List PolyConstraint) (c : PolyConstraint) :
    c ∈ simplifySystem constraints → ∃ c' ∈ constraints, c.lhs = c'.lhs ∧ c.rhs = c'.rhs :=
  lhs_rhs_of_mem_simplifySystem

-- Item 2: the equality of left-hand sides is equality of maps. The type of the
-- equation is written out; a statement about `toList` or `coeff` would not
-- close this.
example (constraints : List PolyConstraint) (c : PolyConstraint)
    (h : c ∈ simplifySystem constraints) :
    ∃ c' ∈ constraints, @Eq (Std.TreeMap Nat Rat compare) c.lhs c'.lhs ∧ @Eq Rat c.rhs c'.rhs :=
  lhs_rhs_of_mem_simplifySystem h

-- Item 3, first part.
example (c : PolyConstraint) : isConstantConstraint c = true ↔ ∀ v, coeff c.lhs v = 0 :=
  isConstantConstraint_iff c

-- Item 3, "and then `evalLinear c.lhs x = 0` for every `x`".
example (c : PolyConstraint) (h : isConstantConstraint c = true) (x : Assignment) :
    evalLinear c.lhs x = 0 :=
  evalLinear_lhs_of_isConstantConstraint h x

-- Item 3, second part.
example (c : PolyConstraint) (h : isConstantConstraint c = true) (x : Assignment) :
    isContradiction c = true ↔ ¬ c.Holds x :=
  isContradiction_iff_not_holds h x

-- Item 4, with the binder of Revision 2.
example {constraints : List PolyConstraint}
    (h : contradictingConstantConstraints constraints ≠ []) (x : Assignment) :
    ¬ ∀ c ∈ constraints, c.Holds x :=
  not_holds_of_contradictingConstantConstraints_ne_nil h x

-- Item 5, with the binder of Revision 2.
example {constraints : List PolyConstraint}
    (h : contradictingConstantConstraints constraints = []) (x : Assignment) :
    (∀ c ∈ (simplifySystem constraints).filter (fun c => !isConstantConstraint c), c.Holds x)
      ↔ (∀ c ∈ constraints, c.Holds x) :=
  variableConstraints_holds_iff h x

-- Item 6.
example (constraints : List PolyConstraint) (c : PolyConstraint)
    (h : c ∈ (simplifySystem constraints).filter (fun c => !isConstantConstraint c)) :
    ∃ v, coeff c.lhs v ≠ 0 :=
  exists_coeff_ne_zero_of_mem_variableConstraints h

-- The corollary of plan-review point 5.
example {constraints : List PolyConstraint} {c : PolyConstraint} {v : Var}
    (h : c ∈ (simplifySystem constraints).filter (fun c => !isConstantConstraint c))
    (hv : v ∈ c.lhs) : ∃ c' ∈ constraints, v ∈ c'.lhs :=
  mem_lhs_of_mem_variableConstraints h hv

/-! ## The two lemmas that replace `evalLinear_eq_of_constraintKey_eq`

The agreed fact is the conjunction (`scratch/Prove.lean`). -/

example {c c' : PolyConstraint} (x : Assignment) (h : constraintKey c = constraintKey c') :
    evalLinear c.lhs x = evalLinear c'.lhs x ∧ c.rhs = c'.rhs :=
  ⟨evalLinear_eq_of_constraintKey_eq h x, rhs_eq_of_constraintKey_eq h⟩

/-! ## The route (Revision 2, point 3): definitions

The three definitions are the agreed ones, so the lemmas stated with them say
what was agreed. -/

example (a b : SimplexNum) : RelationKind.relationLeq.Rel a b = (a ≤ b) := rfl
example (a b : SimplexNum) : RelationKind.relationGeq.Rel a b = (a ≥ b) := rfl
example (a b : SimplexNum) : RelationKind.relationEq.Rel a b = (a = b) := rfl

example (cs : List PolyConstraint) (k : ConstraintKey) (s : RelationSummary) :
    SummaryOf cs k s ↔
      (∃ c ∈ cs, constraintKey c = k ∧ constraintKind c = s.firstKind) ∧
      (s.otherKindPresent = true →
        ∃ c ∈ cs, constraintKey c = k ∧ constraintKind c ≠ s.firstKind) ∧
      (∀ c ∈ cs, constraintKey c = k →
        constraintKind c = s.firstKind ∨ s.otherKindPresent = true) :=
  ⟨fun h => ⟨h.first, h.other, h.all⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

example (m : Std.TreeMap ConstraintKey RelationSummary) (cs : List PolyConstraint) :
    SummariesInv m cs
      = ((∀ k s, m[k]? = some s → SummaryOf cs k s) ∧ (∀ c ∈ cs, constraintKey c ∈ m)) := rfl

/-! ## The route: lemmas, with the binders of `plan-review-round1.md` -/

example (c : PolyConstraint) (x : Assignment) :
    c.Holds x ↔ (constraintKind c).Rel (evalLinear c.lhs x) c.rhs :=
  holds_iff_rel c x

example (k : RelationKind) {a b : SimplexNum} (h : a = b) : k.Rel a b :=
  RelationKind.rel_of_eq k h

example {k k' : RelationKind} (hne : k ≠ k') {a b : SimplexNum}
    (h : k.Rel a b) (h' : k'.Rel a b) : a = b :=
  RelationKind.eq_of_rel_of_rel hne h h'

example (m : Std.TreeMap ConstraintKey RelationSummary)
    (pre : List PolyConstraint) (c : PolyConstraint) (h : SummariesInv m pre) :
    SummariesInv
      (insertWith mergeRelationSummary (constraintKey c) (singleRelationSummary (constraintKind c)) m)
      (pre ++ [c]) :=
  summariesInv_step h c

example (cs : List PolyConstraint) : SummariesInv (simplifySystem.summaries cs) cs :=
  summariesInv_summaries cs

example {s : RelationSummary} {n : Nat} {c e : PolyConstraint}
    (h : e ∈ simplifySystem.emitted s n c) :
    constraintKind c = s.firstKind ∧
      (e = c ∨ (e = .eq c.lhs c.rhs ∧ (s.otherKindPresent = true ∨ s.firstKind = .relationEq))) :=
  of_mem_emitted h

example (summaries : Std.TreeMap ConstraintKey RelationSummary)
    (k : ConstraintKey) (s : RelationSummary) (hs : summaries[k]? = some s)
    (cs : List PolyConstraint) (seen : Std.TreeMap ConstraintKey Nat) (hseen : seen.getD k 0 = 0)
    (hex : ∃ c ∈ cs, constraintKey c = k ∧ constraintKind c = s.firstKind) :
    ∃ c ∈ cs, constraintKey c = k ∧ constraintKind c = s.firstKind ∧
      simplifySystem.firstOccurrence s c
        ∈ (mapAccumL (simplifySystem.emitAtKey summaries) seen cs).2.flatten :=
  exists_firstOccurrence_mem hs hseen hex

/-! ## The library addition, at the section's universes (plan-review round 2, note 1) -/

example {σ : Type u} {α : Type v} {β : Type w} (f : σ → α → σ × β) (s : σ) (xs : List α) (y : β)
    (h : y ∈ (mapAccumL f s xs).2) : ∃ s' x, x ∈ xs ∧ y = (f s' x).2 :=
  mem_mapAccumL_snd f s xs y h

/-! ## Axioms of a sample: the public theorems, the two inductions, the library addition -/

#print axioms simplifySystem_holds_iff
#print axioms lhs_rhs_of_mem_simplifySystem
#print axioms isContradiction_iff_not_holds
#print axioms not_holds_of_contradictingConstantConstraints_ne_nil
#print axioms variableConstraints_holds_iff
#print axioms exists_coeff_ne_zero_of_mem_variableConstraints
#print axioms mem_lhs_of_mem_variableConstraints
#print axioms summariesInv_summaries
#print axioms exists_firstOccurrence_mem
#print axioms mem_mapAccumL_snd

end ReviewStatements
