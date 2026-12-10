import Linear

/-!
# Implementation review, point 4: the `whnf` timeout, second attempt

    nix develop -c lake env lean docs/process/proof-transforms/impl-review-scratch/Probe2.lean

`Probe.lean` found no timeout once `dsimp only at h` has turned the
destructuring `let` of `twoPhaseSimplex` into projections. Here `h` is used as
`unfold` leaves it (G), not unfolded at all (H, J), and the library theorems
are applied with `rfl` for the `preprocess` equation (I, J).
-/

set_option autoImplicit false

open Std

namespace Linear.Simplex.ImplReview.Probe2

open Linear.Simplex

/-- What `unfold` alone leaves. -/
example {fuel : Nat} {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {result : SimplexResult}
    (h : twoPhaseSimplex fuel dm objs cs = .ok result) : True := by
  unfold twoPhaseSimplex at h
  trace_state
  exact (fun _ => trivial) h

/-- Variant G: `unfold` only, then `bind_eq_ok` on the hypothesis as it is. -/
example {fuel : Nat} {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {result : SimplexResult}
    (h : twoPhaseSimplex fuel dm objs cs = .ok result) :
    ∃ tObjs tCs ts reserved,
      preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts) ∧
      (∀ o ∈ tObjs, ∀ v ∈ o.objective, v ∈ reserved) ∧
      ((findFeasibleSolutionReserving fuel reserved tCs = .ok none ∧ result = ⟨none, []⟩) ∨
        ∃ fs rs, findFeasibleSolutionReserving fuel reserved tCs = .ok (some fs) ∧
          optimizeAllObjectives fuel (collectAllVars objs cs) ts fs (objs.zip tObjs) = .ok rs ∧
          result = ⟨some fs, rs⟩) := by
  unfold twoPhaseSimplex at h
  have hmem : ∀ (S : TreeSet Var) (o : ObjectiveFunction),
      o ∈ (preprocess (collectAllVars objs cs) objs dm cs).1 → ∀ v ∈ o.objective,
      v ∈ unions ((preprocess (collectAllVars objs cs) objs dm cs).1.map
        (fun obj => keysSet obj.objective)) ∪ S := by
    intro S o ho v hv
    rw [TreeSet.mem_union_iff]
    left
    exact (mem_unions_map _ _ v).mpr ⟨o, ho, (mem_keysSet _ v).mpr hv⟩
  obtain ⟨mfs, hfs, hrest⟩ := bind_eq_ok.mp h
  cases mfs with
  | none => exact ⟨_, _, _, _, rfl, hmem _, Or.inl ⟨hfs, (pure_eq_ok.mp hrest).symm⟩⟩
  | some fs =>
    obtain ⟨rs, hrs, hres⟩ := bind_eq_ok.mp hrest
    exact ⟨_, _, _, _, rfl, hmem _, Or.inr ⟨fs, rs, hfs, hrs, (pure_eq_ok.mp hres).symm⟩⟩

/-- Variant H: no `unfold`, no `dsimp`: `bind_eq_ok` on the folded call. -/
example {fuel : Nat} {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {result : SimplexResult}
    (h : twoPhaseSimplex fuel dm objs cs = .ok result) :
    ∃ reserved mfs,
      findFeasibleSolutionReserving fuel reserved
        (preprocess (collectAllVars objs cs) objs dm cs).2.1 = .ok mfs := by
  obtain ⟨mfs, hfs, -⟩ := bind_eq_ok.mp h
  exact ⟨_, mfs, hfs⟩

/-! ### The library theorems applied with `rfl` for `h`, the triple left to unification

No `twoPhaseSimplex_eq_ok`, no `generalize`: after `dsimp only` the triple is
the three projections of `preprocess …`, and the library theorem is given
`rfl`. Its implicit `tObjs`, `tCs`, `ts` are metavariables when `rfl` is
elaborated. -/

/-- Variant I: `Sound.infeasible`, directly. `hnone` is what a phase-one
theorem would give for the `none` answer. -/
example (hnone : ∀ fuel reserved cs, findFeasibleSolutionReserving fuel reserved cs = .ok none →
      ∀ y : Assignment, (∀ v, 0 ≤ y v) → ¬ ∀ c ∈ cs, c.Holds y)
    (fuel : Nat) (dm : VarDomainMap) (objs : List ObjectiveFunction) (cs : List PolyConstraint)
    (result : SimplexResult) (hs : solve fuel dm objs cs = some result)
    (hres : result.feasibleSystem = none) (x : Assignment) : ¬ Feasible dm objs cs x := by
  have h := solve_eq_some_iff.mp hs
  unfold twoPhaseSimplex at h
  dsimp only at h
  obtain ⟨mfs, hfs, hrest⟩ := bind_eq_ok.mp h
  cases mfs with
  | none =>
    exact not_feasible_of_preprocess rfl
      (fun y hy =>
        let ⟨y', h0, hcs, _⟩ := hy.exists_nonneg
        hnone fuel _ _ hfs y' h0 hcs) x
  | some fs =>
    obtain ⟨rs, -, hr⟩ := bind_eq_ok.mp hrest
    cases pure_eq_ok.mp hr
    cases hres

/-- Variant J: the same with `h` neither unfolded nor simplified: `bind_eq_ok`
sees through `twoPhaseSimplex` by itself. -/
example (hnone : ∀ fuel reserved cs, findFeasibleSolutionReserving fuel reserved cs = .ok none →
      ∀ y : Assignment, (∀ v, 0 ≤ y v) → ¬ ∀ c ∈ cs, c.Holds y)
    (fuel : Nat) (dm : VarDomainMap) (objs : List ObjectiveFunction) (cs : List PolyConstraint)
    (result : SimplexResult) (hs : solve fuel dm objs cs = some result)
    (hres : result.feasibleSystem = none) (x : Assignment) : ¬ Feasible dm objs cs x := by
  obtain ⟨mfs, hfs, hrest⟩ := bind_eq_ok.mp (solve_eq_some_iff.mp hs)
  cases mfs with
  | none =>
    exact not_feasible_of_preprocess rfl
      (fun y hy =>
        let ⟨y', h0, hcs, _⟩ := hy.exists_nonneg
        hnone fuel _ _ hfs y' h0 hcs) x
  | some fs =>
    obtain ⟨rs, -, hr⟩ := bind_eq_ok.mp hrest
    cases pure_eq_ok.mp hr
    cases hres

end Linear.Simplex.ImplReview.Probe2
