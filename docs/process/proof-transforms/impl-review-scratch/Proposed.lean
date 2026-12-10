import Linear

/-!
# Implementation review, finding 3: the proposed lemma, in the form it would have in `Nonneg.lean`

    nix develop -c lake env lean docs/process/proof-transforms/impl-review-scratch/Proposed.lean

The `section` and `variable` line are those of the section "The bridge to
'non-negative at every variable'" of `Proofs/Nonneg.lean`. The `example` is
`Sound.infeasible` with it: one application.
-/

namespace Linear.Simplex
section Bridge
variable {objs : List ObjectiveFunction} {cs : List PolyConstraint} {y : Assignment}

/-- Infeasible: if no assignment that is non-negative at every variable
satisfies the constraints, there is no `FeasibleNonneg` point, whatever the
objectives. -/
theorem not_feasibleNonneg_of_forall_nonneg
    (h : ∀ y' : Assignment, (∀ var, 0 ≤ y' var) → ¬ ∀ c ∈ cs, c.Holds y') :
    ¬ FeasibleNonneg objs cs y := fun hy =>
  let ⟨y', h0, hcs, _⟩ := hy.exists_nonneg
  h y' h0 hcs

end Bridge
#check @not_feasibleNonneg_of_forall_nonneg
example {dm : VarDomainMap} {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint} {ts : List VarTransform}
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    (hnone : ∀ y : Assignment, (∀ v, 0 ≤ y v) → ¬ ∀ c ∈ tCs, c.Holds y) (x : Assignment) :
    ¬ Feasible dm objs cs x :=
  not_feasible_of_preprocess h (fun _ => not_feasibleNonneg_of_forall_nonneg hnone) x
end Linear.Simplex
