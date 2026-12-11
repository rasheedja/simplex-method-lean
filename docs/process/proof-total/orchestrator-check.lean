import Linear
open Linear.Simplex
#check (solve_correct : Correct solve)
#check (twoPhaseSimplexTotal_sound : Sound twoPhaseSimplexTotal.toSolver)
#check @twoPhaseSimplexTotal_agrees
#check @exists_fuel_twoPhaseSimplex_eq_ok
#print axioms solve_correct
#print axioms twoPhaseSimplexTotal_sound
#print axioms twoPhaseSimplexTotal_agrees
#print axioms exists_fuel_twoPhaseSimplex_eq_ok
