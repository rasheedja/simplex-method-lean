import Linear

/-!
The theorems of `Proofs/SimplifySystem.lean` at the two places that will cite
them: the match in `findFeasibleSolutionReserving`, and the filter in
`runPhaseOne`. This checks, against the built library, what the doc comments
of `variableConstraints_holds_iff` and
`not_holds_of_contradictingConstantConstraints_ne_nil` say about their use.

    nix develop -c lake env lean docs/process/proof-simplify-system/impl-check/Usage.lean

The expected result is exit 0 and no output.

Whether a term occurs in a hypothesis is tested with `rw ... at h`, with an
equation whose left-hand side is the term: `rw` fails when the pattern does
not occur. The tests are those of the reviewer's `scratch/Filter.lean`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

open Linear.Simplex Std

namespace SimplifySystemUsage

/-! ## `findFeasibleSolutionReserving`: the two branches give the two hypotheses -/

example (fuel : Nat) (reservedVars : TreeSet Var) (cs : List PolyConstraint)
    (r : Option FeasibleSystem) (h : findFeasibleSolutionReserving fuel reservedVars cs = .ok r) :
    True := by
  unfold findFeasibleSolutionReserving at h
  split at h
  · -- a contradiction was found: no assignment satisfies the system
    rename_i hd tl heq
    have : ∀ x, ¬ ∀ c ∈ cs, c.Holds x :=
      not_holds_of_contradictingConstantConstraints_ne_nil (heq ▸ List.cons_ne_nil _ _)
    trivial
  · -- none was found: the constraints `runPhaseOne` keeps have the solutions of the system
    rename_i heq
    have : ∀ x, (∀ c ∈ (simplifySystem cs).filter (fun c => !isConstantConstraint c), c.Holds x)
        ↔ (∀ c ∈ cs, c.Holds x) := variableConstraints_holds_iff heq
    trivial

/-! ## `runPhaseOne`: the filter of the theorems is the term it uses -/

-- After `unfold runPhaseOne; dsimp only` the term occurs. Once it is
-- generalised, `simplifySystem` is gone from the hypothesis, and the theorems
-- about `vc` are what is left to use.
example (fuel : Nat) (reservedVars : TreeSet Var) (cs : List PolyConstraint)
    (r : Option FeasibleSystem) (hnil : contradictingConstantConstraints cs = [])
    (h : runPhaseOne fuel reservedVars cs = .ok r) : True := by
  unfold runPhaseOne at h
  dsimp only at h
  have hsol := fun x => variableConstraints_holds_iff hnil x
  have hkeys := fun c v => mem_lhs_of_mem_variableConstraints (constraints := cs) (c := c) (v := v)
  obtain ⟨vc, hvc⟩ : ∃ vc, (simplifySystem cs).filter (fun c => !isConstantConstraint c) = vc :=
    ⟨_, rfl⟩
  rw [hvc] at h hsol hkeys
  obtain ⟨s, hs⟩ : ∃ s, simplifySystem cs = s := ⟨_, rfl⟩
  fail_if_success rw [hs] at h
  have : ∀ x, (∀ c ∈ vc, c.Holds x) ↔ (∀ c ∈ cs, c.Holds x) := hsol
  have : ∀ c v, c ∈ vc → v ∈ c.lhs → ∃ c' ∈ cs, v ∈ c'.lhs := hkeys
  trivial

-- The same with `simp only [runPhaseOne]` in place of `unfold` and `dsimp only`.
example (fuel : Nat) (reservedVars : TreeSet Var) (cs : List PolyConstraint)
    (r : Option FeasibleSystem) (h : runPhaseOne fuel reservedVars cs = .ok r) : True := by
  simp only [runPhaseOne] at h
  obtain ⟨vc, hvc⟩ : ∃ vc, (simplifySystem cs).filter (fun c => !isConstantConstraint c) = vc :=
    ⟨_, rfl⟩
  rw [hvc] at h
  trivial

-- After `unfold` alone the `let`s are still there, and the term is not found.
example (fuel : Nat) (reservedVars : TreeSet Var) (cs : List PolyConstraint)
    (r : Option FeasibleSystem) (h : runPhaseOne fuel reservedVars cs = .ok r) : True := by
  unfold runPhaseOne at h
  obtain ⟨vc, hvc⟩ : ∃ vc, (simplifySystem cs).filter (fun c => !isConstantConstraint c) = vc :=
    ⟨_, rfl⟩
  fail_if_success rw [hvc] at h
  trivial

-- Control: a filter without the `!` is not found.
example (fuel : Nat) (reservedVars : TreeSet Var) (cs : List PolyConstraint)
    (r : Option FeasibleSystem) (h : runPhaseOne fuel reservedVars cs = .ok r) : True := by
  unfold runPhaseOne at h
  dsimp only at h
  obtain ⟨vc, hvc⟩ : ∃ vc, (simplifySystem cs).filter (fun c => isConstantConstraint c) = vc :=
    ⟨_, rfl⟩
  fail_if_success rw [hvc] at h
  trivial

end SimplifySystemUsage
