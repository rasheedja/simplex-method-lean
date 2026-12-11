import Linear

/-! The statements this branch adds, with nothing opened, and the axioms each
depends on. Then the axioms of the earlier theorems the README names.

    nix develop -c lake env lean docs/process/proof-total/Axioms.lean -/

-- `Proofs/Termination.lean`
#check (Linear.Simplex.solve_terminates : Linear.Simplex.Terminates Linear.Simplex.solve)
#check (Linear.Simplex.solve_correct : Linear.Simplex.Correct Linear.Simplex.solve)

-- `Solver/Total.lean`
#check (Linear.Simplex.twoPhaseSimplexTotal : Linear.Simplex.TotalSolver)
#check (Linear.Simplex.twoPhaseSimplexTotal_sound :
  Linear.Simplex.Sound (Linear.Simplex.TotalSolver.toSolver Linear.Simplex.twoPhaseSimplexTotal))
#check @Linear.Simplex.twoPhaseSimplexTotal_agrees
#check @Linear.Simplex.exists_fuel_twoPhaseSimplex_eq_ok

#print axioms Linear.Simplex.solve_terminates
#print axioms Linear.Simplex.solve_correct
#print axioms Linear.Simplex.twoPhaseSimplexTotal
#print axioms Linear.Simplex.twoPhaseSimplexTotal_sound
#print axioms Linear.Simplex.twoPhaseSimplexTotal_agrees
#print axioms Linear.Simplex.exists_fuel_twoPhaseSimplex_eq_ok

-- earlier theorems the README names
#print axioms Linear.Simplex.solve_sound
#print axioms Linear.Simplex.twoPhaseSimplex_error
#print axioms Linear.Simplex.simplexPivot_terminates
#print axioms Linear.Simplex.simplexPivot_terminates_of_varsBelow
