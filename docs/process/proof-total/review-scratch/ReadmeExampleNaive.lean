import Linear
open Linear.Simplex

-- Expected to fail: without the entry type, `[(1, 1)]` is read as pairs of `Nat`.
#eval twoPhaseSimplexTotal
  (⟨.ofList [(1, nonNegative)]⟩ : VarDomainMap)
  [.max (.ofList [(1, 1)])]
  [.leq (.ofList [(1, 1)]) 15]
