import Linear

/-!
# Implementation review, point 4: the `whnf` timeout

    nix develop -c lake env lean docs/process/proof-transforms/impl-review-scratch/Probe.lean

Each variant takes `twoPhaseSimplex` apart without the planner's
`generalize hpre : preprocess … = p at h`, to find the `whnf` timeout the
planner reported (`planner-report.md`, open question 5). Variants A to C have
no conjunct about the reserved set; D to F are the planner's full statement.
All six compile: no timeout. See `review-round1.md`, "4. The assembly".
-/

set_option autoImplicit false

open Std

namespace Linear.Simplex.ImplReview.Probe

open Linear.Simplex

/-- What is in `h` after `unfold` and `dsimp only`: is the triple still a `match`? -/
example {fuel : Nat} {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {result : SimplexResult}
    (h : twoPhaseSimplex fuel dm objs cs = .ok result) : True := by
  unfold twoPhaseSimplex at h
  dsimp only at h
  trace_state
  exact (fun _ => trivial) h

/-- Variant A: no `generalize`; the four witnesses are left to unification. -/
example {fuel : Nat} {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {result : SimplexResult}
    (h : twoPhaseSimplex fuel dm objs cs = .ok result) :
    ∃ tObjs tCs ts reserved,
      preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts) ∧
      ((findFeasibleSolutionReserving fuel reserved tCs = .ok none ∧ result = ⟨none, []⟩) ∨
        ∃ fs rs, findFeasibleSolutionReserving fuel reserved tCs = .ok (some fs) ∧
          optimizeAllObjectives fuel (collectAllVars objs cs) ts fs (objs.zip tObjs) = .ok rs ∧
          result = ⟨some fs, rs⟩) := by
  unfold twoPhaseSimplex at h
  dsimp only at h
  obtain ⟨mfs, hfs, hrest⟩ := bind_eq_ok.mp h
  cases mfs with
  | none => exact ⟨_, _, _, _, rfl, Or.inl ⟨hfs, (pure_eq_ok.mp hrest).symm⟩⟩
  | some fs =>
    obtain ⟨rs, hrs, hres⟩ := bind_eq_ok.mp hrest
    exact ⟨_, _, _, _, rfl, Or.inr ⟨fs, rs, hfs, hrs, (pure_eq_ok.mp hres).symm⟩⟩

/-- Variant B: no `generalize`; the triple given as the three projections, the
reserved set left to unification. -/
example {fuel : Nat} {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {result : SimplexResult}
    (h : twoPhaseSimplex fuel dm objs cs = .ok result) :
    ∃ tObjs tCs ts reserved,
      preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts) ∧
      ((findFeasibleSolutionReserving fuel reserved tCs = .ok none ∧ result = ⟨none, []⟩) ∨
        ∃ fs rs, findFeasibleSolutionReserving fuel reserved tCs = .ok (some fs) ∧
          optimizeAllObjectives fuel (collectAllVars objs cs) ts fs (objs.zip tObjs) = .ok rs ∧
          result = ⟨some fs, rs⟩) := by
  unfold twoPhaseSimplex at h
  dsimp only at h
  obtain ⟨mfs, hfs, hrest⟩ := bind_eq_ok.mp h
  cases mfs with
  | none =>
    exact ⟨(preprocess (collectAllVars objs cs) objs dm cs).1,
      (preprocess (collectAllVars objs cs) objs dm cs).2.1,
      (preprocess (collectAllVars objs cs) objs dm cs).2.2, _, rfl,
      Or.inl ⟨hfs, (pure_eq_ok.mp hrest).symm⟩⟩
  | some fs =>
    obtain ⟨rs, hrs, hres⟩ := bind_eq_ok.mp hrest
    exact ⟨(preprocess (collectAllVars objs cs) objs dm cs).1,
      (preprocess (collectAllVars objs cs) objs dm cs).2.1,
      (preprocess (collectAllVars objs cs) objs dm cs).2.2, _, rfl,
      Or.inr ⟨fs, rs, hfs, hrs, (pure_eq_ok.mp hres).symm⟩⟩

/-- Variant C: `generalize`, but the reserved set left to unification (the
planner's proof has `_` there too; this is the control). -/
example {fuel : Nat} {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {result : SimplexResult}
    (h : twoPhaseSimplex fuel dm objs cs = .ok result) :
    ∃ tObjs tCs ts reserved,
      preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts) ∧
      ((findFeasibleSolutionReserving fuel reserved tCs = .ok none ∧ result = ⟨none, []⟩) ∨
        ∃ fs rs, findFeasibleSolutionReserving fuel reserved tCs = .ok (some fs) ∧
          optimizeAllObjectives fuel (collectAllVars objs cs) ts fs (objs.zip tObjs) = .ok rs ∧
          result = ⟨some fs, rs⟩) := by
  unfold twoPhaseSimplex at h
  dsimp only at h
  generalize hpre : preprocess (collectAllVars objs cs) objs dm cs = p at h
  obtain ⟨tObjs, tCs, ts⟩ := p
  dsimp only at h
  obtain ⟨mfs, hfs, hrest⟩ := bind_eq_ok.mp h
  cases mfs with
  | none => exact ⟨tObjs, tCs, ts, _, rfl, Or.inl ⟨hfs, (pure_eq_ok.mp hrest).symm⟩⟩
  | some fs =>
    obtain ⟨rs, hrs, hres⟩ := bind_eq_ok.mp hrest
    exact ⟨tObjs, tCs, ts, _, rfl, Or.inr ⟨fs, rs, hfs, hrs, (pure_eq_ok.mp hres).symm⟩⟩

/-! ### The planner's full statement, with the conjunct about the reserved set -/

/-- Variant D: no `generalize`; everything left to unification. -/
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
  dsimp only at h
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

/-- Variant E: no `generalize`; the triple given as projections, the reserved
set left to unification. -/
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
  dsimp only at h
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
  | none =>
    exact ⟨(preprocess (collectAllVars objs cs) objs dm cs).1,
      (preprocess (collectAllVars objs cs) objs dm cs).2.1,
      (preprocess (collectAllVars objs cs) objs dm cs).2.2, _, rfl, hmem _,
      Or.inl ⟨hfs, (pure_eq_ok.mp hrest).symm⟩⟩
  | some fs =>
    obtain ⟨rs, hrs, hres⟩ := bind_eq_ok.mp hrest
    exact ⟨(preprocess (collectAllVars objs cs) objs dm cs).1,
      (preprocess (collectAllVars objs cs) objs dm cs).2.1,
      (preprocess (collectAllVars objs cs) objs dm cs).2.2, _, rfl, hmem _,
      Or.inr ⟨fs, rs, hfs, hrs, (pure_eq_ok.mp hres).symm⟩⟩

/-- Variant F: no `unfold` at all: is `twoPhaseSimplex` an `Except` bind up to
`rfl`? A statement of the solver's shape with projections, closed by `rfl`. -/
example (fuel : Nat) (dm : VarDomainMap) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) :
    twoPhaseSimplex fuel dm objs cs
      = (findFeasibleSolutionReserving fuel
            (unions ((preprocess (collectAllVars objs cs) objs dm cs).1.map
                (fun obj => keysSet obj.objective)) ∪
              TreeSet.ofList
                ((preprocess (collectAllVars objs cs) objs dm cs).2.2.filterMap (fun
                  | .fix fixedVar _ => some fixedVar
                  | _ => none)))
            (preprocess (collectAllVars objs cs) objs dm cs).2.1 >>= fun mfs =>
          match mfs with
          | none => pure { feasibleSystem := none, objectiveResults := [] }
          | some fs =>
            optimizeAllObjectives fuel (collectAllVars objs cs)
                (preprocess (collectAllVars objs cs) objs dm cs).2.2 fs
                (objs.zip (preprocess (collectAllVars objs cs) objs dm cs).1) >>= fun rs =>
              pure { feasibleSystem := some fs, objectiveResults := rs }) := rfl

end Linear.Simplex.ImplReview.Probe
