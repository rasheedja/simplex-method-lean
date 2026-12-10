import Linear.Simplex.Solver.TwoPhase

/-!
Plan-review scratch (round 1): is the filter of item 5 syntactically the one
`runPhaseOne` uses? Run from the worktree root:

    nix develop -c lake env lean docs/process/proof-simplify-system/scratch/Filter.lean

The test is `rw ... at h` with an equation whose left-hand side is the term of
item 5: `rw` fails when the pattern does not occur. (`generalize ... at h` is
no test: it succeeds silently when the pattern is absent.)
-/

namespace Linear.Simplex

open Std

-- Control: a different filter is not found.
example (fuel : Nat) (reservedVars : TreeSet Var) (cs : List PolyConstraint)
    (r : Option FeasibleSystem) (h : runPhaseOne fuel reservedVars cs = .ok r) : True := by
  unfold runPhaseOne at h
  dsimp only at h
  obtain ⟨vc, hvc⟩ : ∃ vc, (simplifySystem cs).filter (fun c => isConstantConstraint c) = vc :=
    ⟨_, rfl⟩
  fail_if_success rw [hvc] at h
  trivial

-- After `unfold` alone the `let`s are still there, and the term is not found.
example (fuel : Nat) (reservedVars : TreeSet Var) (cs : List PolyConstraint)
    (r : Option FeasibleSystem) (h : runPhaseOne fuel reservedVars cs = .ok r) : True := by
  unfold runPhaseOne at h
  obtain ⟨vc, hvc⟩ : ∃ vc, (simplifySystem cs).filter (fun c => !isConstantConstraint c) = vc :=
    ⟨_, rfl⟩
  fail_if_success rw [hvc] at h
  trivial

-- After `dsimp only` (as `Proofs/Fuel.lean` does) the term of item 5 occurs.
-- Once it is rewritten, `simplifySystem` is gone from the hypothesis: the
-- second `rw` finds nothing.
example (fuel : Nat) (reservedVars : TreeSet Var) (cs : List PolyConstraint)
    (r : Option FeasibleSystem) (h : runPhaseOne fuel reservedVars cs = .ok r) : True := by
  unfold runPhaseOne at h
  dsimp only at h
  obtain ⟨vc, hvc⟩ : ∃ vc, (simplifySystem cs).filter (fun c => !isConstantConstraint c) = vc :=
    ⟨_, rfl⟩
  rw [hvc] at h
  obtain ⟨s, hs⟩ : ∃ s, simplifySystem cs = s := ⟨_, rfl⟩
  fail_if_success rw [hs] at h
  trivial

-- The same with `simp only [runPhaseOne]` in place of `unfold` and `dsimp only`.
example (fuel : Nat) (reservedVars : TreeSet Var) (cs : List PolyConstraint)
    (r : Option FeasibleSystem) (h : runPhaseOne fuel reservedVars cs = .ok r) : True := by
  simp only [runPhaseOne] at h
  obtain ⟨vc, hvc⟩ : ∃ vc, (simplifySystem cs).filter (fun c => !isConstantConstraint c) = vc :=
    ⟨_, rfl⟩
  rw [hvc] at h
  trivial

end Linear.Simplex
