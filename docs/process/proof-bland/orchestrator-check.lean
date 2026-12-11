import Linear
open Linear.Simplex
#check @simplexPivot_terminates
#print axioms simplexPivot_terminates
example : Correct solve := solve_correct_of_simplexPivot simplexPivot_terminates
theorem orchestrator_solve_correct : Correct solve :=
  solve_correct_of_simplexPivot simplexPivot_terminates
#print axioms orchestrator_solve_correct
