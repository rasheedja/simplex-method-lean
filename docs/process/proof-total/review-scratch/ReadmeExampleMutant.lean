import Linear
import Test.Support

-- The README's example with the expected optimum changed from 15 to 16: must fail.
open Linear.Simplex Linear.Simplex.Test

#guard
  twoPhaseSimplexTotal
      (varDomainMap [(1, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1)]) 15]
    ==
         { feasibleSystem := some
             { dict := dict [(2, ⟨varLitMap [(1, -1)], 15⟩)]
               slackVars := [2]
               artificialVars := []
               objectiveVar := 3 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 16)]) } ] }
