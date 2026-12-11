import Linear

-- The README's example with what the README states: `import Linear` and the namespace
-- `Linear.Simplex`. Expected to fail: the helpers and `BEq` instances are test-only.
open Linear.Simplex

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
                                   outcome := .optimal (varLitMap [(1, 15)]) } ] }
