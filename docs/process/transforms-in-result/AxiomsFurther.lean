import Linear

/-! The theorems of `Proofs/FurtherObjective.lean` that the README names, with
nothing opened: their statements as Lean prints them, and the axioms each
depends on.

    nix develop -c lake env lean docs/process/transforms-in-result/AxiomsFurther.lean

`axioms-further.out`, next to this file, is the output. -/

#check @Linear.Simplex.twoPhaseSimplex_transforms_originalVars
#check @Linear.Simplex.twoPhaseSimplex_further_optimal
#check @Linear.Simplex.twoPhaseSimplex_further_keys
#check @Linear.Simplex.twoPhaseSimplex_further_unbounded

#print axioms Linear.Simplex.twoPhaseSimplex_transforms_originalVars
#print axioms Linear.Simplex.twoPhaseSimplex_further_optimal
#print axioms Linear.Simplex.twoPhaseSimplex_further_keys
#print axioms Linear.Simplex.twoPhaseSimplex_further_unbounded
