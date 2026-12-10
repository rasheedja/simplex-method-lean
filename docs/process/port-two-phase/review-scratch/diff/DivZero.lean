import Linear.Simplex.Solver.TwoPhase
open Linear.Simplex
-- Reviewer scratch: the Lean side of divzero.ghci.
def m (l : List (Var × Rat)) : VarLitMapSum := Std.TreeMap.ofList l
def rows : List (Var × DictValue) := [(1, DictValue.mk (m [(2, 0), (3, 4)]) 5), (6, DictValue.mk (m [(2, 1)]) 7)]
#eval match pivot 1 2 (Std.TreeMap.ofList rows) with
  | .ok d => repr d
  | .error e => repr e
