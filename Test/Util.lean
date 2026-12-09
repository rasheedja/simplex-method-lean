import Test.Support

/-!
# Tests for `Linear.Simplex.Util`

Every expected value is the output of the Haskell library. The scripts and
their raw output are in `docs/process/port-algorithm/haskell-expected/`; the
label above each `#guard` names its block there.
-/

namespace Linear.Simplex.Test

/-! ## `simplifySystem` -/

-- step0-1 (`step0.ghci`): the corner that is not fully reduced
#guard
  let l := varLitMap [(1, 1), (2, 3)]
  simplifySystem [.leq l 5, .geq l 5, .leq l 5] == [.eq l 5, .leq l 5]

/-! ## `tableauInDictionaryForm` -/

-- step0-2 (`step0.ghci`): a basic coefficient of 2, and a row that does not
-- hold its basic variable
#guard
  tableauInDictionaryForm
      (tableau
        [ (1, ⟨varLitMap [(1, 2), (2, -4), (3, 1)], 6⟩)
        , (4, ⟨varLitMap [(2, 3), (5, 1 / 2)], 7⟩) ])
    == dict
        [ (1, ⟨varLitMap [(2, 2), (3, -1 / 2)], 3⟩)
        , (4, ⟨varLitMap [(2, -3), (5, -1 / 2)], 7⟩) ]

end Linear.Simplex.Test
