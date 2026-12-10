import Linear

/-!
Review scratch (round 1): the theorems of `Proofs/SimplifySystem.lean` used as
the phase-one proof will use them. `findFeasibleSolutionReserving ... = .ok r`
is taken apart with `Proofs/ExceptLemmas.lean`, and items 4, 5, 6 and the
corollary of item 2 are used in its two branches. Run from the worktree root,
after `lake build`:

    nix develop -c lake env lean docs/process/proof-simplify-system/review-scratch/Usage.lean

Expected: no errors, and one `#print axioms` line.
-/

set_option autoImplicit false

open Linear.Simplex Std

namespace ReviewUsage

/-! ## Two facts that belong to other branches

They are here so that the chain from a surviving constraint to `maxVar` closes
in this file. -/

/-- `collectAllVars` is `Mentions`. The planner brief of `proof/transforms`
assigns this to that branch. -/
theorem mem_collectAllVars (objs : List ObjectiveFunction) (constraints : List PolyConstraint)
    (v : Var) : v ∈ collectAllVars objs constraints ↔ Mentions objs constraints v := by
  simp only [collectAllVars, Mentions, mem_unions_append, mem_unions_map, mem_keysSet]

/-- A member of a set of variables is at most `max?.getD 0`. Phase one's. -/
theorem le_max?_getD {s : TreeSet Var compare} {v : Var} (h : v ∈ s) : v ≤ s.max?.getD 0 := by
  have hle := TreeSet.le_max?_of_mem h rfl
  rw [Option.get_eq_getD (fallback := 0)] at hle
  exact Nat.isLE_compare.mp hle

/-! ## The entry of phase one

What the phase-one proof knows when it reaches the first step of `runPhaseOne`
that can fail. -/

/-- Either the solver answered "infeasible" without phase one, and then no
assignment satisfies the system; or `runPhaseOne` ran on a list `vc` with the
solutions of the system, whose variables are at most `maxVar`. -/
theorem entry {fuel : Nat} {reservedVars : TreeSet Var compare} {cs : List PolyConstraint}
    {r : Option FeasibleSystem}
    (h : findFeasibleSolutionReserving fuel reservedVars cs = .ok r) :
    (r = none ∧ ∀ x, ¬ ∀ c ∈ cs, c.Holds x) ∨
    ∃ vc maxVar rows,
      (∀ x, (∀ c ∈ vc, c.Holds x) ↔ ∀ c ∈ cs, c.Holds x) ∧
      (∀ c ∈ vc, ∀ v ∈ c.lhs, v ≤ maxVar) ∧
      (∀ v ∈ reservedVars, v ≤ maxVar) ∧
      (∀ c ∈ vc, ∃ v, coeff c.lhs v ≠ 0) ∧
      runPhaseOne.systemWithArtificialVars (runPhaseOne.systemInStandardForm vc maxVar).1
        ((runPhaseOne.systemInStandardForm vc maxVar).2.max?.getD maxVar) = .ok rows := by
  unfold findFeasibleSolutionReserving at h
  split at h
  · -- item 4
    rename_i hd tl heq
    exact Or.inl ⟨(pure_eq_ok.mp h).symm,
      not_holds_of_contradictingConstantConstraints_ne_nil (heq ▸ List.cons_ne_nil _ _)⟩
  · rename_i heq
    unfold runPhaseOne at h
    dsimp only at h
    -- item 5, the corollary of item 2 and item 6, on the term `runPhaseOne` uses
    have hsol := fun x => variableConstraints_holds_iff heq x
    have hkeys := fun c v => mem_lhs_of_mem_variableConstraints (constraints := cs) (c := c) (v := v)
    have hvar := fun c => exists_coeff_ne_zero_of_mem_variableConstraints (constraints := cs) (c := c)
    obtain ⟨vc, hvc⟩ : ∃ vc, (simplifySystem cs).filter (fun c => !isConstantConstraint c) = vc :=
      ⟨_, rfl⟩
    rw [hvc] at h hsol hkeys hvar
    -- the first step of the `do` block
    obtain ⟨rows, hrows, -⟩ := bind_eq_ok.mp h
    refine Or.inr ⟨vc, _, rows, hsol, fun c hc v hv => ?_, fun v hv => ?_, hvar, hrows⟩
    · obtain ⟨c', hc', hv'⟩ := hkeys c v hc hv
      exact le_max?_getD (TreeSet.mem_union_iff.mpr
        (Or.inr ((mem_collectAllVars [] cs v).mpr (Or.inr ⟨c', hc', hv'⟩))))
    · exact le_max?_getD (TreeSet.mem_union_iff.mpr (Or.inl hv))

#print axioms entry

/-! ## The filter of item 5 is the term `runPhaseOne` uses

Here the term is not typed in: it is taken from the statement of the library
theorem by unification (`T` below), so the test compares the library's term
with the solver's. `rw` fails when its pattern does not occur. -/

/-- Names the list a statement of the shape of item 5 speaks about. -/
theorem exists_eq_of_holds_iff {T : List PolyConstraint} {Q : Assignment → Prop}
    (h : ∀ x, (∀ c ∈ T, c.Holds x) ↔ Q x) :
    ∃ vc, T = vc ∧ ∀ x, (∀ c ∈ vc, c.Holds x) ↔ Q x :=
  ⟨T, rfl, h⟩

set_option linter.unusedVariables false

-- After `unfold runPhaseOne; dsimp only`: found, and afterwards
-- `simplifySystem` no longer occurs in the hypothesis.
example (fuel : Nat) (reservedVars : TreeSet Var compare) (cs : List PolyConstraint)
    (r : Option FeasibleSystem) (hnil : contradictingConstantConstraints cs = [])
    (h : runPhaseOne fuel reservedVars cs = .ok r) : True := by
  unfold runPhaseOne at h
  dsimp only at h
  obtain ⟨vc, hvc, hsol⟩ := exists_eq_of_holds_iff fun x => variableConstraints_holds_iff hnil x
  rw [hvc] at h
  obtain ⟨s, hs⟩ : ∃ s, simplifySystem cs = s := ⟨_, rfl⟩
  fail_if_success rw [hs] at h
  trivial

-- After `simp only [runPhaseOne]`: found.
example (fuel : Nat) (reservedVars : TreeSet Var compare) (cs : List PolyConstraint)
    (r : Option FeasibleSystem) (hnil : contradictingConstantConstraints cs = [])
    (h : runPhaseOne fuel reservedVars cs = .ok r) : True := by
  simp only [runPhaseOne] at h
  obtain ⟨vc, hvc, hsol⟩ := exists_eq_of_holds_iff fun x => variableConstraints_holds_iff hnil x
  rw [hvc] at h
  trivial

-- After `unfold runPhaseOne` alone: not found.
example (fuel : Nat) (reservedVars : TreeSet Var compare) (cs : List PolyConstraint)
    (r : Option FeasibleSystem) (hnil : contradictingConstantConstraints cs = [])
    (h : runPhaseOne fuel reservedVars cs = .ok r) : True := by
  unfold runPhaseOne at h
  obtain ⟨vc, hvc, hsol⟩ := exists_eq_of_holds_iff fun x => variableConstraints_holds_iff hnil x
  fail_if_success rw [hvc] at h
  trivial

-- Control: the list of item 1, `simplifySystem cs`, taken the same way, is
-- found before the filter is rewritten (the method does find a term that is
-- there) and a list that is not in `runPhaseOne` is not found.
example (fuel : Nat) (reservedVars : TreeSet Var compare) (cs : List PolyConstraint)
    (r : Option FeasibleSystem)
    (h : runPhaseOne fuel reservedVars cs = .ok r) : True := by
  unfold runPhaseOne at h
  dsimp only at h
  obtain ⟨s, hs, -⟩ := exists_eq_of_holds_iff fun x => simplifySystem_holds_iff cs x
  obtain ⟨t, ht, -⟩ := exists_eq_of_holds_iff fun x => simplifySystem_holds_iff (cs ++ cs) x
  fail_if_success rw [ht] at h
  rw [hs] at h
  trivial

end ReviewUsage
