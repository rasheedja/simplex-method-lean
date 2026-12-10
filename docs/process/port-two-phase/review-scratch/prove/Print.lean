import Linear.Simplex.Solver.TwoPhase

/-!
Reviewer scratch (round 1, provability): what the `do` definitions elaborate to.

    nix develop -c lake env lean docs/process/port-two-phase/review-scratch/prove/Print.lean
-/

open Linear.Simplex

set_option pp.proofs true
set_option pp.letVarTypes true

#print simplexPivot
#print runPhaseOne.removeArtificialBasics
#print runPhaseOne.systemWithArtificialVars
#print runPhaseOne
#print optimizeFeasibleSystem
#print optimizeAllObjectives.optimizeOne
#print twoPhaseSimplex

-- pure definitions with destructuring lets
#print runPhaseOne.systemInStandardForm
#print runPhaseOne.createArtificialObjectiveRow
#print generateTransform
#print preprocess
#print applyShiftToConstraint
#print getTransform
#print getTransform.boundTransforms
#print simplexPivot.ratioTest.ratios

-- equation lemmas
#check @simplexPivot.eq_1
#check @simplexPivot.eq_2
#check @runPhaseOne.eq_1
#check @getTransform.eq_1
#check @getTransform.eq_def

#print axioms twoPhaseSimplex
#print axioms solve
