import Linear
import Test.Support

/-!
# Final review, point 3: which transforms the five "transform" guards of `Test/Total.lean` use

The arguments are those of the guards `shift-1`, `split-1`, `fix-1`, `upper-3` and `mixed-6`.
`preprocess` returns the transforms the solver applies; this prints the kinds, and whether
phase one of each of the 20 guards' "artificial variables" group creates artificial variables
is read off the expected values by `check_total_tests.py`.

    nix develop -c lake env lean docs/process/proof-total/review-scratch/TransformsOfGuards.lean
-/

open Linear.Simplex Linear.Simplex.Test

def kinds (dm : VarDomainMap) (objs : List ObjectiveFunction) (cs : List PolyConstraint) :
    List String :=
  (preprocess (collectAllVars objs cs) objs dm cs).2.2.map fun
    | .addUpperBound v _ => s!"addUpperBound {v}"
    | .shift v _ _ => s!"shift {v}"
    | .split v _ _ => s!"split {v}"
    | .fix v _ => s!"fix {v}"

-- shift-1
#eval kinds (varDomainMap [(1, ⟨some (-5), none⟩)]) [.max (varLitMap [(1, 1)])]
  [.leq (varLitMap [(1, 1)]) 10]
-- split-1
#eval kinds (varDomainMap [(1, ⟨none, none⟩)]) [.max (varLitMap [(1, 1)])]
  [.leq (varLitMap [(1, 1)]) 10, .geq (varLitMap [(1, 1)]) (-10)]
-- fix-1
#eval kinds (varDomainMap [(1, ⟨some 0, some 10⟩), (2, ⟨some 1, some 1⟩)])
  [.max (varLitMap [(1, 1)])] [.leq (varLitMap [(1, 1), (2, 1)]) 5]
-- upper-3
#eval kinds (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨none, some 10⟩)])
  [.max (varLitMap [(1, 1), (2, 1)])] [.leq (varLitMap [(1, 1), (2, 1)]) 20]
-- mixed-6
#eval kinds
  (varDomainMap
     [ (1, ⟨some 2, some 2⟩), (2, ⟨some (-1), some 4⟩), (3, ⟨none, some 6⟩)
     , (4, ⟨some 0, none⟩), (5, ⟨some (1 / 2), none⟩) ])
  [ .max (varLitMap [(1, 1), (2, 1), (3, 1), (4, 1), (5, -1), (6, 1)])
  , .min (varLitMap [(2, 1), (3, -2), (6, 3)]) ]
  [ .leq (varLitMap [(1, 1), (2, 1), (3, 1), (4, 1)]) 12
  , .geq (varLitMap [(3, 1), (5, 1)]) (-2)
  , .eq (varLitMap [(4, 1), (6, 1)]) 3
  , .geq (varLitMap [(6, 1)]) (-1)
  , .leq (varLitMap [(5, 2), (6, -1)]) 9 ]
-- artificial-1, for the group heading: the transforms, and the artificial variables phase one makes
#eval kinds (varDomainMap [(1, ⟨some 1, some 2⟩), (2, ⟨some 1, some 2⟩)])
  [.min (varLitMap [(1, 1)])] [.leq (varLitMap [(1, 1), (2, 1)]) 2, .leq (varLitMap [(1, 2), (2, 2)]) 5]
#eval (twoPhaseSimplexTotal (varDomainMap [(1, ⟨some 1, some 2⟩), (2, ⟨some 1, some 2⟩)])
  [.min (varLitMap [(1, 1)])]
  [.leq (varLitMap [(1, 1), (2, 1)]) 2, .leq (varLitMap [(1, 2), (2, 2)]) 5]).feasibleSystem.map
    (·.artificialVars)
