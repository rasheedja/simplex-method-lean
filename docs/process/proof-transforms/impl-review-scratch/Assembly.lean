import Linear

/-!
# Implementation review, point 4: `Sound (solve fuel)` from the library theorems

Run from the worktree root:

    nix develop -c lake env lean docs/process/proof-transforms/impl-review-scratch/Assembly.lean

The plan reviewer derived `Sound (solve fuel)` from the scratch theorems and a
hypothesis `PhaseShape` about the two phases
(`review-scratch/TransformsPlus.lean`, Part 7). This file redoes the
derivation against the **library** (`import Linear`, nothing copied from the
scratch files but `PhaseShape` itself and the two lemmas that take the solver
apart). It goes straight from `PhaseShape` to `Sound`, without the
intermediate `PhaseSpec`, so that every use of a library theorem is visible.

No `simp` without a list, as in the library.
-/

set_option autoImplicit false

open Std

namespace Linear.Simplex.ImplReview

open Linear.Simplex

/-- The reviewer's `PhaseShape`, copied unchanged from
`review-scratch/TransformsPlus.lean`. -/
structure PhaseShape (Good : TreeSet Var → List PolyConstraint → FeasibleSystem → Prop) : Prop where
  none : ∀ fuel reserved cs, findFeasibleSolutionReserving fuel reserved cs = .ok none →
    ∀ y : Assignment, (∀ v, 0 ≤ y v) → ¬ ∀ c ∈ cs, c.Holds y
  some : ∀ fuel reserved cs fs, findFeasibleSolutionReserving fuel reserved cs = .ok (some fs) →
    Good reserved cs fs
  fresh : ∀ reserved cs fs, Good reserved cs fs →
    ∀ v, (v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) → v ≠ fs.objectiveVar
  feasible : ∀ reserved cs fs, Good reserved cs fs →
    ∃ y : Assignment, (∀ v, 0 ≤ y v) ∧ ∀ c ∈ cs, c.Holds y
  optimal : ∀ fuel reserved cs fs obj m, Good reserved cs fs →
    (∀ v ∈ obj.objective, v ∈ reserved) →
    optimizeFeasibleSystem fuel obj fs = .ok (.optimal m) →
    (∀ c ∈ cs, c.Holds (assignmentOf m)) ∧ (∀ v, v ≠ fs.objectiveVar → 0 ≤ assignmentOf m v) ∧
      ∀ y : Assignment, (∀ v, 0 ≤ y v) → (∀ c ∈ cs, c.Holds y) → obj.NoWorse (assignmentOf m) y
  unbounded : ∀ fuel reserved cs fs obj, Good reserved cs fs →
    (∀ v ∈ obj.objective, v ∈ reserved) →
    optimizeFeasibleSystem fuel obj fs = .ok .unbounded →
    ∀ bound, ∃ y : Assignment, (∀ v, 0 ≤ y v) ∧ (∀ c ∈ cs, c.Holds y) ∧ obj.Beats y bound

/-- A successful run of `twoPhaseSimplex`, taken apart. The planner's proof
(`scratch/Transforms.lean`, Part 6), with `generalize` before the
destructuring `let`. -/
theorem twoPhaseSimplex_eq_ok {fuel : Nat} {dm : VarDomainMap} {objs : List ObjectiveFunction}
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
  generalize hpre : preprocess (collectAllVars objs cs) objs dm cs = p at h
  obtain ⟨tObjs, tCs, ts⟩ := p
  dsimp only at h
  have hmem : ∀ (S : TreeSet Var) (o : ObjectiveFunction), o ∈ tObjs → ∀ v ∈ o.objective,
      v ∈ unions (tObjs.map (fun obj => keysSet obj.objective)) ∪ S := by
    intro S o ho v hv
    rw [TreeSet.mem_union_iff]
    left
    exact (mem_unions_map _ _ v).mpr ⟨o, ho, (mem_keysSet _ v).mpr hv⟩
  obtain ⟨mfs, hfs, hrest⟩ := bind_eq_ok.mp h
  cases mfs with
  | none =>
    exact ⟨tObjs, tCs, ts, _, rfl, hmem _, Or.inl ⟨hfs, (pure_eq_ok.mp hrest).symm⟩⟩
  | some fs =>
    obtain ⟨rs, hrs, hres⟩ := bind_eq_ok.mp hrest
    exact ⟨tObjs, tCs, ts, _, rfl, hmem _, Or.inr ⟨fs, rs, hfs, hrs, (pure_eq_ok.mp hres).symm⟩⟩

/-- One result of `optimizeAllObjectives`, traced back to its objective pair. -/
theorem optimizeOne_eq_ok {fuel : Nat} {vars : TreeSet Var} {ts : List VarTransform}
    {fs : FeasibleSystem} {pair : ObjectiveFunction × ObjectiveFunction} {r : ObjectiveResult}
    (h : optimizeAllObjectives.optimizeOne fuel vars ts fs pair = .ok r) :
    ∃ outcome, optimizeFeasibleSystem fuel pair.2 fs = .ok outcome ∧
      r = ⟨pair.1, postprocess vars ts outcome⟩ := by
  obtain ⟨obj, tObj⟩ := pair
  unfold optimizeAllObjectives.optimizeOne at h
  obtain ⟨outcome, ho, hr⟩ := bind_eq_ok.mp h
  exact ⟨outcome, ho, (pure_eq_ok.mp hr).symm⟩

/-! ### The three interface facts, from `PhaseShape` and the bridge of `Nonneg.lean` -/

section Interface

variable {Good : TreeSet Var → List PolyConstraint → FeasibleSystem → Prop}

/-- "Infeasible": `FeasibleNonneg.exists_nonneg`. The bridge has a one-step
lemma for "optimal" and for "unbounded"; for "infeasible" the consumer takes
the `∃` apart, as here. -/
theorem not_feasibleNonneg_of_none (hp : PhaseShape Good) {fuel : Nat} {reserved : TreeSet Var}
    {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint}
    (hfs : findFeasibleSolutionReserving fuel reserved tCs = .ok none) (y : Assignment) :
    ¬ FeasibleNonneg tObjs tCs y := fun hy =>
  let ⟨y', h0, hcs, _⟩ := hy.exists_nonneg
  hp.none fuel reserved tCs hfs y' h0 hcs

/-- The lemma proposed in `review-round1.md`, finding 3, for `Nonneg.lean`:
the "infeasible" companion of `isOptimalNonneg_of_forall_nonneg` and
`isUnboundedNonneg_of_forall_exists_nonneg`. -/
theorem not_feasibleNonneg_of_forall_nonneg {objs : List ObjectiveFunction}
    {cs : List PolyConstraint}
    (h : ∀ y : Assignment, (∀ var, 0 ≤ y var) → ¬ ∀ c ∈ cs, c.Holds y) (y : Assignment) :
    ¬ FeasibleNonneg objs cs y := fun hy =>
  let ⟨y', h0, hcs, _⟩ := hy.exists_nonneg
  h y' h0 hcs

/-- With it, "infeasible" is one application, like the other two answers. -/
example (hp : PhaseShape Good) {fuel : Nat} {reserved : TreeSet Var}
    {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint}
    (hfs : findFeasibleSolutionReserving fuel reserved tCs = .ok none) (y : Assignment) :
    ¬ FeasibleNonneg tObjs tCs y :=
  not_feasibleNonneg_of_forall_nonneg (hp.none fuel reserved tCs hfs) y

/-- The objective variable of a good system is not mentioned by a problem
whose objective keys are reserved. -/
theorem not_mentions_objectiveVar (hp : PhaseShape Good) {reserved : TreeSet Var}
    {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint} {fs : FeasibleSystem}
    (hgood : Good reserved tCs fs) (hres : ∀ o ∈ tObjs, ∀ v ∈ o.objective, v ∈ reserved) :
    ¬ Mentions tObjs tCs fs.objectiveVar := by
  rintro (⟨o, ho, hv⟩ | hc)
  · exact hp.fresh reserved tCs fs hgood _ (Or.inl (hres o ho _ hv)) rfl
  · exact hp.fresh reserved tCs fs hgood _ (Or.inr hc) rfl

/-- "Optimal": `feasibleNonneg_of_nonneg_of_ne` and
`isOptimalNonneg_of_forall_nonneg`. -/
theorem isOptimalNonneg_of_optimal (hp : PhaseShape Good) {fuel : Nat} {reserved : TreeSet Var}
    {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint} {fs : FeasibleSystem}
    (hgood : Good reserved tCs fs) (hres : ∀ o ∈ tObjs, ∀ v ∈ o.objective, v ∈ reserved)
    {tObj : ObjectiveFunction} (htObj : tObj ∈ tObjs) {m : VarLitMap}
    (hrun : optimizeFeasibleSystem fuel tObj fs = .ok (.optimal m)) :
    IsOptimalNonneg tObjs tCs tObj (assignmentOf m) :=
  let ⟨hcs, h0, hbest⟩ := hp.optimal fuel reserved tCs fs tObj m hgood (hres tObj htObj) hrun
  isOptimalNonneg_of_forall_nonneg htObj
    (feasibleNonneg_of_nonneg_of_ne (not_mentions_objectiveVar hp hgood hres) hcs h0) hbest

/-- "Unbounded": `isUnboundedNonneg_of_forall_exists_nonneg`. -/
theorem isUnboundedNonneg_of_unbounded (hp : PhaseShape Good) {fuel : Nat}
    {reserved : TreeSet Var} {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint}
    {fs : FeasibleSystem} (hgood : Good reserved tCs fs)
    (hres : ∀ o ∈ tObjs, ∀ v ∈ o.objective, v ∈ reserved)
    {tObj : ObjectiveFunction} (htObj : tObj ∈ tObjs)
    (hrun : optimizeFeasibleSystem fuel tObj fs = .ok .unbounded) :
    IsUnboundedNonneg tObjs tCs tObj :=
  isUnboundedNonneg_of_forall_exists_nonneg
    (hp.unbounded fuel reserved tCs fs tObj hgood (hres tObj htObj) hrun)

end Interface

/-- **The assembly.** With phase theorems of the shape `PhaseShape`, the
library theorems of this branch give `Sound`. -/
theorem sound_of_phaseShape {Good : TreeSet Var → List PolyConstraint → FeasibleSystem → Prop}
    (hp : PhaseShape Good) (fuel : Nat) : Sound (solve fuel) where
  infeasible := by
    intro dm objs cs result hs hnone
    obtain ⟨tObjs, tCs, ts, reserved, hpre, hres, hcase⟩ :=
      twoPhaseSimplex_eq_ok (solve_eq_some_iff.mp hs)
    rcases hcase with ⟨hfs, rfl⟩ | ⟨fs, rs, _, _, rfl⟩
    · exact not_feasible_of_preprocess hpre (not_feasibleNonneg_of_none hp hfs)
    · cases hnone
  feasible := by
    intro dm objs cs result hs hsome
    obtain ⟨tObjs, tCs, ts, reserved, hpre, hres, hcase⟩ :=
      twoPhaseSimplex_eq_ok (solve_eq_some_iff.mp hs)
    rcases hcase with ⟨hfs, rfl⟩ | ⟨fs, rs, hfs, _, rfl⟩
    · cases hsome
    · obtain ⟨y, h0, hcs⟩ := hp.feasible reserved tCs fs (hp.some fuel reserved tCs fs hfs)
      exact ⟨_, feasible_decode hpre (feasibleNonneg_of_nonneg hcs h0)⟩
  objectives := by
    intro dm objs cs result hs hsome
    obtain ⟨tObjs, tCs, ts, reserved, hpre, hres, hcase⟩ :=
      twoPhaseSimplex_eq_ok (solve_eq_some_iff.mp hs)
    rcases hcase with ⟨hfs, rfl⟩ | ⟨fs, rs, hfs, hrs, rfl⟩
    · cases hsome
    · unfold optimizeAllObjectives at hrs
      have hmap := map_of_mapM_eq_ok (g := (·.objectiveFunction)) (g' := Prod.fst)
        (fun pair r hr => by
          obtain ⟨outcome, _, rfl⟩ := optimizeOne_eq_ok hr
          rfl) hrs
      show rs.map (·.objectiveFunction) = objs
      rw [hmap]
      exact List.map_fst_zip (Nat.le_of_eq (length_of_preprocess hpre).symm)
  optimal := by
    intro dm objs cs result hs r hr m' hm'
    obtain ⟨tObjs, tCs, ts, reserved, hpre, hres, hcase⟩ :=
      twoPhaseSimplex_eq_ok (solve_eq_some_iff.mp hs)
    rcases hcase with ⟨hfs, rfl⟩ | ⟨fs, rs, hfs, hrs, rfl⟩
    · cases hr
    · unfold optimizeAllObjectives at hrs
      obtain ⟨⟨obj, tObj⟩, hpair, hone⟩ := exists_of_mem_of_mapM_eq_ok hrs hr
      obtain ⟨outcome, hout, rfl⟩ := optimizeOne_eq_ok hone
      cases outcome with
      | unbounded => cases hm'
      | optimal m =>
        exact (postprocess_eq_optimal hpre hpair
          (isOptimalNonneg_of_optimal hp (hp.some fuel reserved tCs fs hfs) hres
            (List.of_mem_zip hpair).2 hout) hm').1
  keys := by
    intro dm objs cs result hs r hr m' hm'
    obtain ⟨tObjs, tCs, ts, reserved, hpre, hres, hcase⟩ :=
      twoPhaseSimplex_eq_ok (solve_eq_some_iff.mp hs)
    rcases hcase with ⟨hfs, rfl⟩ | ⟨fs, rs, hfs, hrs, rfl⟩
    · cases hr
    · unfold optimizeAllObjectives at hrs
      obtain ⟨⟨obj, tObj⟩, hpair, hone⟩ := exists_of_mem_of_mapM_eq_ok hrs hr
      obtain ⟨outcome, hout, rfl⟩ := optimizeOne_eq_ok hone
      cases outcome with
      | unbounded => cases hm'
      | optimal m =>
        exact (postprocess_eq_optimal hpre hpair
          (isOptimalNonneg_of_optimal hp (hp.some fuel reserved tCs fs hfs) hres
            (List.of_mem_zip hpair).2 hout) hm').2
  unbounded := by
    intro dm objs cs result hs r hr hunb
    obtain ⟨tObjs, tCs, ts, reserved, hpre, hres, hcase⟩ :=
      twoPhaseSimplex_eq_ok (solve_eq_some_iff.mp hs)
    rcases hcase with ⟨hfs, rfl⟩ | ⟨fs, rs, hfs, hrs, rfl⟩
    · cases hr
    · unfold optimizeAllObjectives at hrs
      obtain ⟨⟨obj, tObj⟩, hpair, hone⟩ := exists_of_mem_of_mapM_eq_ok hrs hr
      obtain ⟨outcome, hout, rfl⟩ := optimizeOne_eq_ok hone
      cases outcome with
      | optimal m => cases hunb
      | unbounded =>
        exact isUnbounded_of_preprocess hpre hpair
          (isUnboundedNonneg_of_unbounded hp (hp.some fuel reserved tCs fs hfs) hres
            (List.of_mem_zip hpair).2 hout)

#print axioms sound_of_phaseShape

end Linear.Simplex.ImplReview
