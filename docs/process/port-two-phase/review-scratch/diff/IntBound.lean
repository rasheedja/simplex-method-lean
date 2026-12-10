import Linear.Simplex.Solver.TwoPhase
open Linear.Simplex
-- Reviewer scratch: the Lean side of intbound.ghci.
def m (l : List (Var × Rat)) : VarLitMapSum := Std.TreeMap.ofList l
#eval match twoPhaseSimplex 1000 ⟨Std.TreeMap.ofList [(9223372036854775807, nonNegative)]⟩
    [.max (m [(9223372036854775807, 1)])] [.leq (m [(9223372036854775807, 1)]) 3] with
  | .ok r => repr r
  | .error e => repr e
