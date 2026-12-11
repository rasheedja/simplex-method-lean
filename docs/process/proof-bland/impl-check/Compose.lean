import Linear
example : Linear.Simplex.Correct Linear.Simplex.solve :=
  Linear.Simplex.solve_correct_of_simplexPivot Linear.Simplex.simplexPivot_terminates
