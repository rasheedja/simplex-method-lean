import Linear
open Linear.Simplex
#check (solve_sound : ∀ fuel : Nat, Sound (solve fuel))
#print axioms solve_sound
#print axioms twoPhaseSimplex_error
#check @terminates_of_simplexPivot
#print axioms solve_correct_of_simplexPivot
