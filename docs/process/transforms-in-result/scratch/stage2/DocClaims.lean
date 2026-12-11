import Linear

/-! Checks of one sentence of the README's section "A further objective": "The result of
`twoPhaseSimplexTotal` is such a `result`, for some fuel (`exists_fuel_twoPhaseSimplex_eq_ok`)."
The four theorems, stated for the total solver, follow from the four of
`Proofs/FurtherObjective.lean` and that theorem alone. Not part of the library.

    nix develop -c lake env lean docs/process/transforms-in-result/scratch/stage2/DocClaims.lean -/

namespace Linear.Simplex

set_option autoImplicit false

variable {dm : VarDomainMap} {objs : List ObjectiveFunction} {cs : List PolyConstraint}
  {fs : FeasibleSystem} {obj : ObjectiveFunction} {fuel' : Nat} {outcome : OptimisationOutcome}

/-- What the two stored values are, for the total solver. -/
theorem total_transforms_originalVars :
    (twoPhaseSimplexTotal dm objs cs).transforms
        = (preprocess (collectAllVars objs cs) objs dm cs).2.2 ∧
      (twoPhaseSimplexTotal dm objs cs).originalVars = collectAllVars objs cs :=
  let ⟨fuel, h⟩ := exists_fuel_twoPhaseSimplex_eq_ok dm objs cs
  twoPhaseSimplex_transforms_originalVars (h fuel (Nat.le_refl fuel))

/-- "Optimal", for the total solver. -/
theorem total_further_optimal
    (hfs : (twoPhaseSimplexTotal dm objs cs).feasibleSystem = some fs)
    (hobj : ∀ var, var ∈ obj.objective → var ∈ (twoPhaseSimplexTotal dm objs cs).originalVars)
    (hrun : optimizeFeasibleSystem fuel'
      ((twoPhaseSimplexTotal dm objs cs).transforms.foldr applyTransformToObjective obj) fs
        = .ok outcome)
    {m : VarLitMap}
    (hm : postprocess (twoPhaseSimplexTotal dm objs cs).originalVars
      (twoPhaseSimplexTotal dm objs cs).transforms outcome = .optimal m) :
    IsOptimal dm objs cs obj (assignmentOf m) :=
  let ⟨fuel, h⟩ := exists_fuel_twoPhaseSimplex_eq_ok dm objs cs
  twoPhaseSimplex_further_optimal (h fuel (Nat.le_refl fuel)) hfs hobj hrun hm

/-- The keys, for the total solver. -/
theorem total_further_keys
    (hfs : (twoPhaseSimplexTotal dm objs cs).feasibleSystem = some fs)
    (hobj : ∀ var, var ∈ obj.objective → var ∈ (twoPhaseSimplexTotal dm objs cs).originalVars)
    (hrun : optimizeFeasibleSystem fuel'
      ((twoPhaseSimplexTotal dm objs cs).transforms.foldr applyTransformToObjective obj) fs
        = .ok outcome)
    {m : VarLitMap}
    (hm : postprocess (twoPhaseSimplexTotal dm objs cs).originalVars
      (twoPhaseSimplexTotal dm objs cs).transforms outcome = .optimal m) :
    ∀ var ∈ m, Mentions objs cs var :=
  let ⟨fuel, h⟩ := exists_fuel_twoPhaseSimplex_eq_ok dm objs cs
  twoPhaseSimplex_further_keys (h fuel (Nat.le_refl fuel)) hfs hobj hrun hm

/-- "Unbounded", for the total solver. -/
theorem total_further_unbounded
    (hfs : (twoPhaseSimplexTotal dm objs cs).feasibleSystem = some fs)
    (hobj : ∀ var, var ∈ obj.objective → var ∈ (twoPhaseSimplexTotal dm objs cs).originalVars)
    (hrun : optimizeFeasibleSystem fuel'
      ((twoPhaseSimplexTotal dm objs cs).transforms.foldr applyTransformToObjective obj) fs
        = .ok outcome)
    (hu : postprocess (twoPhaseSimplexTotal dm objs cs).originalVars
      (twoPhaseSimplexTotal dm objs cs).transforms outcome = .unbounded) :
    IsUnbounded dm objs cs obj :=
  let ⟨fuel, h⟩ := exists_fuel_twoPhaseSimplex_eq_ok dm objs cs
  twoPhaseSimplex_further_unbounded (h fuel (Nat.le_refl fuel)) hfs hobj hrun hu

#print axioms total_transforms_originalVars
#print axioms total_further_optimal
#print axioms total_further_keys
#print axioms total_further_unbounded

end Linear.Simplex
