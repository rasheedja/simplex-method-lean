import Linear.Simplex.Solver.TwoPhase
import Test.Support

/-! Reviewer scratch: the Lean side of `errors.ghci` / `errors.out`. Each guard
uses the arguments of a block of `errors.out` and, as the expected message, the
text of that block's `error:` line. -/

namespace Linear.Simplex.Test

def dictionary : Dict :=
  dict
    [ (4, ⟨varLitMap [(1, -1), (2, -1)], 2⟩)
    , (5, ⟨varLitMap [(1, -3)], 6⟩)
    , (9, ⟨varLitMap [(1, 1), (2, 1)], 0⟩) ]

-- error-pivot-1: the leaving variable has no row
#guard pivot 7 1 dictionary == .error (.impossible "pivot: Basic variable not found in Dict")
-- error-pivot-2: the entering variable is not in the leaving row
#guard pivot 5 2 dictionary == .error (.impossible "pivot: non basic variable not found in basic row")
-- error-pivot-3: both are missing, the leaving row is reported
#guard pivot 7 8 dictionary == .error (.impossible "pivot: Basic variable not found in Dict")
-- error-simplex-1: the objective variable has no row
#guard simplexPivot 1000 8 dictionary
    == .error (.impossible "simplexPivot: objective row missing from the dictionary")
-- error-simplex-2: with no fuel the fuel is reported first (no Haskell counterpart)
#guard simplexPivot 0 8 dictionary == .error .outOfFuel
-- control-1: a pivot that works
#guard pivot 4 1 dictionary
    == .ok (dict
         [ (1, ⟨varLitMap [(2, -1), (4, -1)], 2⟩)
         , (5, ⟨varLitMap [(2, 3), (4, 3)], 0⟩)
         , (9, ⟨varLitMap [(2, 0), (4, -1)], 2⟩) ])

#eval pivot 7 1 dictionary |>.toOption |>.isNone
#eval (match pivot 7 1 dictionary with | .error (.impossible m) => m | _ => "?")
#eval (match pivot 5 2 dictionary with | .error (.impossible m) => m | _ => "?")
#eval (match simplexPivot 1000 8 dictionary with | .error (.impossible m) => m | _ => "?")

end Linear.Simplex.Test
