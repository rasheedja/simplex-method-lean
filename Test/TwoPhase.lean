import Linear.Simplex.Solver.TwoPhase
import Test.Support

/-!
# Tests for `Linear.Simplex.Solver.TwoPhase`

This file is written by `Test/haskell-expected/two-phase/gen_tests.py`.
Do not edit it by hand: change the `.ghci` scripts there, rerun them against the
Haskell library and rerun the generator.

Every `#guard` calls a Lean function on the arguments a Haskell run printed and
compares the whole result with the result that run printed. The comment above a
`#guard` names its block by label and its script; the block is in the output
file of that script (`solver.out` for `solver.ghci`, and so on). "spec N" is
the line of `TwoPhaseSpec.hs` a case is taken from; a case without one is not
in that file.

The Haskell has no fuel. The tests pass 1000, except under "Fuel", where the
amount is the largest pivot number the Haskell logged for that run.

Under "Calls to `error`" the Haskell call threw, and the expected value is
`.error (.impossible _)` with the text of that exception.

`optimizeFurther` returns the Haskell's `Either` as an `Except` inside the
`Except` of the fuel: `.ok (.error _)` is a `Left` and `.ok (.ok _)` a `Right`.
-/

namespace Linear.Simplex.Test

/-! ## Bland's anti-cycling rule -/

-- bland-1 (`solver.ghci`): the bounded cycling LP, three objectives (spec 106)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap
         [ (1, ⟨some 0, some 10⟩)
         , (2, ⟨some 0, some 10⟩)
         , (3, ⟨some 0, some 10⟩)
         , (4, ⟨some 0, some 10⟩)
         , (5, ⟨some 0, some 10⟩) ])
      [.max (varLitMap [(5, 1)]), .min (varLitMap [(5, -1)]), .min (varLitMap [(5, 1)])]
      [ .leq (varLitMap [(2, 1)]) 1
      , .leq (varLitMap [(1, -3 / 2), (2, 1 / 2), (3, 1), (4, -1 / 2)]) 0
      , .leq (varLitMap [(1, -11 / 2), (2, 1 / 2), (3, 9), (4, -5 / 2)]) 0
      , .leq (varLitMap [(1, 57), (2, -10), (3, 24), (4, 9), (5, 1)]) 0 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (6, ⟨varLitMap [(1, -1)], 10⟩)
                 , (7, ⟨varLitMap [(2, -1)], 10⟩)
                 , (8, ⟨varLitMap [(3, -1)], 10⟩)
                 , (9, ⟨varLitMap [(4, -1)], 10⟩)
                 , (10, ⟨varLitMap [(5, -1)], 10⟩)
                 , (11, ⟨varLitMap [(2, -1)], 1⟩)
                 , (12, ⟨varLitMap [(1, 3 / 2), (2, -1 / 2), (3, -1), (4, 1 / 2)], 0⟩)
                 , (13, ⟨varLitMap [(1, 11 / 2), (2, -1 / 2), (3, -9), (4, 5 / 2)], 0⟩)
                 , (14, ⟨varLitMap [(1, -57), (2, 10), (3, -24), (4, -9), (5, -1)], 0⟩) ]
               slackVars := [14, 13, 12, 11, 10, 9, 8, 7, 6]
               artificialVars := []
               objectiveVar := 15 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(5, 1)])
                                   outcome := .optimal (varLitMap [(2, 1), (4, 1), (5, 1)]) }
                               , { objectiveFunction := .min (varLitMap [(5, -1)])
                                   outcome := .optimal (varLitMap [(2, 1), (4, 1), (5, 1)]) }
                               , { objectiveFunction := .min (varLitMap [(5, 1)])
                                   outcome := .optimal (varLitMap []) } ]
           transforms := [ .addUpperBound 1 10
                         , .addUpperBound 2 10
                         , .addUpperBound 3 10
                         , .addUpperBound 4 10
                         , .addUpperBound 5 10 ]
           originalVars := varSet [1, 2, 3, 4, 5] }

-- bland-2a (`solver.ghci`): the cycling LP through the separate phases (spec 126): phase one
#guard
  findFeasibleSolution
      1000
      [ .leq (varLitMap [(2, 1)]) 1
      , .leq (varLitMap [(1, -3 / 2), (2, 1 / 2), (3, 1), (4, -1 / 2)]) 0
      , .leq (varLitMap [(1, -11 / 2), (2, 1 / 2), (3, 9), (4, -5 / 2)]) 0
      , .leq (varLitMap [(1, 57), (2, -10), (3, 24), (4, 9), (5, 1)]) 0
      , .leq (varLitMap [(1, 1)]) 10
      , .leq (varLitMap [(2, 1)]) 10
      , .leq (varLitMap [(3, 1)]) 10
      , .leq (varLitMap [(4, 1)]) 10
      , .leq (varLitMap [(5, 1)]) 10 ]
    == .ok
         (some
            { dict := dict
                [ (6, ⟨varLitMap [(2, -1)], 1⟩)
                , (7, ⟨varLitMap [(1, 3 / 2), (2, -1 / 2), (3, -1), (4, 1 / 2)], 0⟩)
                , (8, ⟨varLitMap [(1, 11 / 2), (2, -1 / 2), (3, -9), (4, 5 / 2)], 0⟩)
                , (9, ⟨varLitMap [(1, -57), (2, 10), (3, -24), (4, -9), (5, -1)], 0⟩)
                , (10, ⟨varLitMap [(1, -1)], 10⟩)
                , (11, ⟨varLitMap [(2, -1)], 10⟩)
                , (12, ⟨varLitMap [(3, -1)], 10⟩)
                , (13, ⟨varLitMap [(4, -1)], 10⟩)
                , (14, ⟨varLitMap [(5, -1)], 10⟩) ]
              slackVars := [14, 13, 12, 11, 10, 9, 8, 7, 6]
              artificialVars := []
              objectiveVar := 15 })

-- bland-2b (`solver.ghci`): the cycling LP through the separate phases (spec 126): phase two
#guard
  optimizeFeasibleSystem
      1000
      (.max (varLitMap [(5, 1)]))
      { dict := dict
          [ (6, ⟨varLitMap [(2, -1)], 1⟩)
          , (7, ⟨varLitMap [(1, 3 / 2), (2, -1 / 2), (3, -1), (4, 1 / 2)], 0⟩)
          , (8, ⟨varLitMap [(1, 11 / 2), (2, -1 / 2), (3, -9), (4, 5 / 2)], 0⟩)
          , (9, ⟨varLitMap [(1, -57), (2, 10), (3, -24), (4, -9), (5, -1)], 0⟩)
          , (10, ⟨varLitMap [(1, -1)], 10⟩)
          , (11, ⟨varLitMap [(2, -1)], 10⟩)
          , (12, ⟨varLitMap [(3, -1)], 10⟩)
          , (13, ⟨varLitMap [(4, -1)], 10⟩)
          , (14, ⟨varLitMap [(5, -1)], 10⟩) ]
        slackVars := [14, 13, 12, 11, 10, 9, 8, 7, 6]
        artificialVars := []
        objectiveVar := 15 }
    == .ok (.optimal (varLitMap [(2, 1), (4, 1), (5, 1)]))

-- bland-3a (`solver.ghci`): least entering index and least tied leaving index in phase one (spec 139): phase one
#guard
  findFeasibleSolution 1000 [.eq (varLitMap [(1, 1), (2, 2)]) 0, .eq (varLitMap [(1, 2), (2, 4)]) 0]
    == .ok
         (some
            { dict := dict [(1, ⟨varLitMap [(2, -2)], 0⟩), (5, ⟨varLitMap [(2, 0)], 0⟩)]
              slackVars := []
              artificialVars := [3, 4]
              objectiveVar := 5 })

-- bland-4 (`solver.ghci`): a row already stored under the objective variable is replaced by the new objective (spec 171)
#guard
  optimizeFeasibleSystem
      1000
      (.max (varLitMap [(1, 1)]))
      { dict := dict [(2, ⟨varLitMap [(1, -1)], 1⟩), (3, ⟨varLitMap [(1, -1)], 0⟩)]
        slackVars := [2]
        artificialVars := []
        objectiveVar := 3 }
    == .ok (.optimal (varLitMap [(1, 1)]))

/-! ## removeArtificialBasics -/

-- artificial-1 (`solver.ghci`): zero artificial basics stay fixed (spec 188)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 1, some 2⟩), (2, ⟨some 1, some 2⟩)])
      [ .min (varLitMap [(1, 1)])
      , .max (varLitMap [(1, 1)])
      , .min (varLitMap [(2, 1)])
      , .max (varLitMap [(2, 1)]) ]
      [.leq (varLitMap [(1, 1), (2, 1)]) 2, .leq (varLitMap [(1, 2), (2, 2)]) 5]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (5, ⟨varLitMap [(4, -1)], 1⟩)
                 , (6, ⟨varLitMap [(3, -1)], 1⟩)
                 , (7, ⟨varLitMap [(3, -1), (4, -1)], 0⟩)
                 , (8, ⟨varLitMap [(3, -2), (4, -2)], 1⟩) ]
               slackVars := [8, 7, 6, 5]
               artificialVars := []
               objectiveVar := 9 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 1), (2, 1)]) }
                               , { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 1), (2, 1)]) }
                               , { objectiveFunction := .min (varLitMap [(2, 1)])
                                   outcome := .optimal (varLitMap [(1, 1), (2, 1)]) }
                               , { objectiveFunction := .max (varLitMap [(2, 1)])
                                   outcome := .optimal (varLitMap [(1, 1), (2, 1)]) } ]
           transforms := [.shift 1 4 1, .addUpperBound 1 2, .shift 2 3 1, .addUpperBound 2 2]
           originalVars := varSet [1, 2] }

-- artificial-2 (`solver.ghci`): only redundant zero rows are dropped (spec 214)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [ .min (varLitMap [(1, 1)])
      , .max (varLitMap [(1, 1)])
      , .min (varLitMap [(2, 1)])
      , .max (varLitMap [(2, 1)]) ]
      [ .eq (varLitMap [(1, 1), (2, 1)]) 1
      , .eq (varLitMap [(1, 2), (2, 2)]) 2
      , .eq (varLitMap [(1, 3), (2, 3)]) 3 ]
    == .ok
         { feasibleSystem := some
             { dict := dict [(1, ⟨varLitMap [(2, -1)], 1⟩), (6, ⟨varLitMap [(2, 0)], 0⟩)]
               slackVars := []
               artificialVars := [3, 4, 5]
               objectiveVar := 6 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(2, 1)]) }
                               , { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 1)]) }
                               , { objectiveFunction := .min (varLitMap [(2, 1)])
                                   outcome := .optimal (varLitMap [(1, 1)]) }
                               , { objectiveFunction := .max (varLitMap [(2, 1)])
                                   outcome := .optimal (varLitMap [(2, 1)]) } ]
           transforms := []
           originalVars := varSet [1, 2] }

-- artificial-3a (`solver.ghci`): an artificial basic leaves by a pivot on a negative coefficient (spec 240): phase one
#guard
  findFeasibleSolution
      1000
      [ .eq (varLitMap [(1, 1), (2, 2)]) 0
      , .eq (varLitMap [(1, 1), (2, 3)]) 0
      , .eq (varLitMap [(1, 1)]) 0 ]
    == .ok
         (some
            { dict := dict [(1, ⟨varLitMap [], 0⟩), (2, ⟨varLitMap [], 0⟩), (6, ⟨varLitMap [], 0⟩)]
              slackVars := []
              artificialVars := [3, 4, 5]
              objectiveVar := 6 })

-- artificial-3b (`solver.ghci`): an artificial basic leaves by a pivot on a negative coefficient (spec 240): phase two
#guard
  optimizeFeasibleSystem
      1000
      (.max (varLitMap [(2, 1)]))
      { dict := dict [(1, ⟨varLitMap [], 0⟩), (2, ⟨varLitMap [], 0⟩), (6, ⟨varLitMap [], 0⟩)]
        slackVars := []
        artificialVars := [3, 4, 5]
        objectiveVar := 6 }
    == .ok (.optimal (varLitMap [(1, 0), (2, 0)]))

/-! ## Linear and Integer Programming Made Easy -/

-- made-easy-p50-1 (`solver.ghci`): page 50, Max 3x1 + 5x2 with LEQ rows (spec 300)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 3), (2, 5)])]
      [ .leq (varLitMap [(1, 3), (2, 1)]) 15
      , .leq (varLitMap [(1, 1), (2, 1)]) 7
      , .leq (varLitMap [(2, 1)]) 4
      , .leq (varLitMap [(1, -1), (2, 2)]) 6 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (3, ⟨varLitMap [(1, -3), (2, -1)], 15⟩)
                 , (4, ⟨varLitMap [(1, -1), (2, -1)], 7⟩)
                 , (5, ⟨varLitMap [(2, -1)], 4⟩)
                 , (6, ⟨varLitMap [(1, 1), (2, -2)], 6⟩) ]
               slackVars := [6, 5, 4, 3]
               artificialVars := []
               objectiveVar := 7 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 3), (2, 5)])
                                   outcome := .optimal (varLitMap [(1, 3), (2, 4)]) } ]
           transforms := []
           originalVars := varSet [1, 2] }

-- made-easy-p50-2 (`solver.ghci`): page 50, Min 3x1 + 5x2 with LEQ rows (spec 311)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, 3), (2, 5)])]
      [ .leq (varLitMap [(1, 3), (2, 1)]) 15
      , .leq (varLitMap [(1, 1), (2, 1)]) 7
      , .leq (varLitMap [(2, 1)]) 4
      , .leq (varLitMap [(1, -1), (2, 2)]) 6 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (3, ⟨varLitMap [(1, -3), (2, -1)], 15⟩)
                 , (4, ⟨varLitMap [(1, -1), (2, -1)], 7⟩)
                 , (5, ⟨varLitMap [(2, -1)], 4⟩)
                 , (6, ⟨varLitMap [(1, 1), (2, -2)], 6⟩) ]
               slackVars := [6, 5, 4, 3]
               artificialVars := []
               objectiveVar := 7 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 3), (2, 5)])
                                   outcome := .optimal (varLitMap []) } ]
           transforms := []
           originalVars := varSet [1, 2] }

-- made-easy-p50-3 (`solver.ghci`): page 50, Max 3x1 + 5x2 with GEQ rows: unbounded (spec 322)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 3), (2, 5)])]
      [ .geq (varLitMap [(1, 3), (2, 1)]) 15
      , .geq (varLitMap [(1, 1), (2, 1)]) 7
      , .geq (varLitMap [(2, 1)]) 4
      , .geq (varLitMap [(1, -1), (2, 2)]) 6 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(3, 2 / 7), (6, -1 / 7)], 24 / 7⟩)
                 , (2, ⟨varLitMap [(3, 1 / 7), (6, 3 / 7)], 33 / 7⟩)
                 , (4, ⟨varLitMap [(3, 3 / 7), (6, 2 / 7)], 8 / 7⟩)
                 , (5, ⟨varLitMap [(3, 1 / 7), (6, 3 / 7)], 5 / 7⟩)
                 , (11, ⟨varLitMap [(3, 0), (6, 0)], 0⟩) ]
               slackVars := [6, 5, 4, 3]
               artificialVars := [7, 8, 9, 10]
               objectiveVar := 11 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 3), (2, 5)])
                                   outcome := .unbounded } ]
           transforms := []
           originalVars := varSet [1, 2] }

-- made-easy-p50-4 (`solver.ghci`): page 50, Min 3x1 + 5x2 with GEQ rows (spec 333)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, 3), (2, 5)])]
      [ .geq (varLitMap [(1, 3), (2, 1)]) 15
      , .geq (varLitMap [(1, 1), (2, 1)]) 7
      , .geq (varLitMap [(2, 1)]) 4
      , .geq (varLitMap [(1, -1), (2, 2)]) 6 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(3, 2 / 7), (6, -1 / 7)], 24 / 7⟩)
                 , (2, ⟨varLitMap [(3, 1 / 7), (6, 3 / 7)], 33 / 7⟩)
                 , (4, ⟨varLitMap [(3, 3 / 7), (6, 2 / 7)], 8 / 7⟩)
                 , (5, ⟨varLitMap [(3, 1 / 7), (6, 3 / 7)], 5 / 7⟩)
                 , (11, ⟨varLitMap [(3, 0), (6, 0)], 0⟩) ]
               slackVars := [6, 5, 4, 3]
               artificialVars := [7, 8, 9, 10]
               objectiveVar := 11 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 3), (2, 5)])
                                   outcome := .optimal (varLitMap [(1, 24 / 7), (2, 33 / 7)]) } ]
           transforms := []
           originalVars := varSet [1, 2] }

-- made-easy-p49-1 (`solver.ghci`): page 49, Min x1 + x2 + 2x3 + x4 with EQ rows (spec 388)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap
         [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩), (4, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, 1), (2, 1), (3, 2), (4, 1)])]
      [.eq (varLitMap [(1, 1), (3, 2), (4, -2)]) 2, .eq (varLitMap [(2, 1), (3, 1), (4, 4)]) 6]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(3, -2), (4, 2)], 2⟩)
                 , (2, ⟨varLitMap [(3, -1), (4, -4)], 6⟩)
                 , (7, ⟨varLitMap [(3, 0), (4, 0)], 0⟩) ]
               slackVars := []
               artificialVars := [5, 6]
               objectiveVar := 7 }
           objectiveResults := [ { objectiveFunction := .min
                                     (varLitMap [(1, 1), (2, 1), (3, 2), (4, 1)])
                                   outcome := .optimal (varLitMap [(3, 2), (4, 1)]) } ]
           transforms := []
           originalVars := varSet [1, 2, 3, 4] }

-- made-easy-p49-2 (`solver.ghci`): page 49, Max x1 + x2 + 2x3 + x4 with EQ rows (spec 397)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap
         [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩), (4, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1), (2, 1), (3, 2), (4, 1)])]
      [.eq (varLitMap [(1, 1), (3, 2), (4, -2)]) 2, .eq (varLitMap [(2, 1), (3, 1), (4, 4)]) 6]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(3, -2), (4, 2)], 2⟩)
                 , (2, ⟨varLitMap [(3, -1), (4, -4)], 6⟩)
                 , (7, ⟨varLitMap [(3, 0), (4, 0)], 0⟩) ]
               slackVars := []
               artificialVars := [5, 6]
               objectiveVar := 7 }
           objectiveResults := [ { objectiveFunction := .max
                                     (varLitMap [(1, 1), (2, 1), (3, 2), (4, 1)])
                                   outcome := .optimal (varLitMap [(1, 2), (2, 6)]) } ]
           transforms := []
           originalVars := varSet [1, 2, 3, 4] }

-- made-easy-p52-1 (`solver.ghci`): page 52, Max -2x3 + 2x4 + x5 with EQ rows (spec 408)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(3, ⟨some 0, none⟩), (4, ⟨some 0, none⟩), (5, ⟨some 0, none⟩)])
      [.max (varLitMap [(3, -2), (4, 2), (5, 1)])]
      [.eq (varLitMap [(3, -2), (4, 1), (5, 1)]) 4, .eq (varLitMap [(3, 3), (4, -1), (5, 2)]) 2]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (3, ⟨varLitMap [(5, -3)], 6⟩)
                 , (4, ⟨varLitMap [(5, -7)], 16⟩)
                 , (8, ⟨varLitMap [(5, 0)], 0⟩) ]
               slackVars := []
               artificialVars := [6, 7]
               objectiveVar := 8 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(3, -2), (4, 2), (5, 1)])
                                   outcome := .optimal (varLitMap [(3, 6), (4, 16)]) } ]
           transforms := []
           originalVars := varSet [3, 4, 5] }

-- made-easy-p52-2 (`solver.ghci`): page 52, Min -2x3 + 2x4 + x5 with EQ rows (spec 417)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(3, ⟨some 0, none⟩), (4, ⟨some 0, none⟩), (5, ⟨some 0, none⟩)])
      [.min (varLitMap [(3, -2), (4, 2), (5, 1)])]
      [.eq (varLitMap [(3, -2), (4, 1), (5, 1)]) 4, .eq (varLitMap [(3, 3), (4, -1), (5, 2)]) 2]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (3, ⟨varLitMap [(5, -3)], 6⟩)
                 , (4, ⟨varLitMap [(5, -7)], 16⟩)
                 , (8, ⟨varLitMap [(5, 0)], 0⟩) ]
               slackVars := []
               artificialVars := [6, 7]
               objectiveVar := 8 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(3, -2), (4, 2), (5, 1)])
                                   outcome := .optimal (varLitMap [(4, 2), (5, 2)]) } ]
           transforms := []
           originalVars := varSet [3, 4, 5] }

-- made-easy-p59a-1 (`solver.ghci`): page 59, Max 2x1 + x2 with LEQ rows, two phases (spec 428)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 2), (2, 1)])]
      [.leq (varLitMap [(1, 4), (2, 1)]) 150, .leq (varLitMap [(1, 2), (2, -3)]) (-40)]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (2, ⟨varLitMap [(1, 2 / 3), (4, 1 / 3)], 40 / 3⟩)
                 , (3, ⟨varLitMap [(1, -14 / 3), (4, -1 / 3)], 410 / 3⟩)
                 , (6, ⟨varLitMap [(1, 0), (4, 0)], 0⟩) ]
               slackVars := [4, 3]
               artificialVars := [5]
               objectiveVar := 6 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 2), (2, 1)])
                                   outcome := .optimal (varLitMap [(2, 150)]) } ]
           transforms := []
           originalVars := varSet [1, 2] }

-- made-easy-p59a-2 (`solver.ghci`): page 59, Min 2x1 + x2 with LEQ rows, two phases (spec 437)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, 2), (2, 1)])]
      [.leq (varLitMap [(1, 4), (2, 1)]) 150, .leq (varLitMap [(1, 2), (2, -3)]) (-40)]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (2, ⟨varLitMap [(1, 2 / 3), (4, 1 / 3)], 40 / 3⟩)
                 , (3, ⟨varLitMap [(1, -14 / 3), (4, -1 / 3)], 410 / 3⟩)
                 , (6, ⟨varLitMap [(1, 0), (4, 0)], 0⟩) ]
               slackVars := [4, 3]
               artificialVars := [5]
               objectiveVar := 6 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 2), (2, 1)])
                                   outcome := .optimal (varLitMap [(2, 40 / 3)]) } ]
           transforms := []
           originalVars := varSet [1, 2] }

-- made-easy-p59a-3 (`solver.ghci`): page 59, Max 2x1 + x2 with GEQ rows: unbounded (spec 446)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 2), (2, 1)])]
      [.geq (varLitMap [(1, 4), (2, 1)]) 150, .geq (varLitMap [(1, 2), (2, -3)]) (-40)]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(2, -1 / 4), (3, 1 / 4)], 75 / 2⟩)
                 , (4, ⟨varLitMap [(2, -7 / 2), (3, 1 / 2)], 115⟩)
                 , (6, ⟨varLitMap [(2, 0), (3, 0)], 0⟩) ]
               slackVars := [4, 3]
               artificialVars := [5]
               objectiveVar := 6 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 2), (2, 1)])
                                   outcome := .unbounded } ]
           transforms := []
           originalVars := varSet [1, 2] }

-- made-easy-p59a-4 (`solver.ghci`): page 59, Min 2x1 + x2 with GEQ rows (spec 455)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, 2), (2, 1)])]
      [.geq (varLitMap [(1, 4), (2, 1)]) 150, .geq (varLitMap [(1, 2), (2, -3)]) (-40)]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(2, -1 / 4), (3, 1 / 4)], 75 / 2⟩)
                 , (4, ⟨varLitMap [(2, -7 / 2), (3, 1 / 2)], 115⟩)
                 , (6, ⟨varLitMap [(2, 0), (3, 0)], 0⟩) ]
               slackVars := [4, 3]
               artificialVars := [5]
               objectiveVar := 6 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 2), (2, 1)])
                                   outcome := .optimal (varLitMap [(1, 75 / 2)]) } ]
           transforms := []
           originalVars := varSet [1, 2] }

-- made-easy-p59b-1 (`solver.ghci`): page 59, Min -6x1 - 4x2 + 2x3 with LEQ rows (spec 466)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, -6), (2, -4), (3, 2)])]
      [ .leq (varLitMap [(1, 1), (2, 1), (3, 4)]) 20
      , .leq (varLitMap [(2, -5), (3, 5)]) 100
      , .leq (varLitMap [(1, 1), (3, 1)]) 400 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (4, ⟨varLitMap [(1, -1), (2, -1), (3, -4)], 20⟩)
                 , (5, ⟨varLitMap [(2, 5), (3, -5)], 100⟩)
                 , (6, ⟨varLitMap [(1, -1), (3, -1)], 400⟩) ]
               slackVars := [6, 5, 4]
               artificialVars := []
               objectiveVar := 7 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, -6), (2, -4), (3, 2)])
                                   outcome := .optimal (varLitMap [(1, 20)]) } ]
           transforms := []
           originalVars := varSet [1, 2, 3] }

-- made-easy-p59b-2 (`solver.ghci`): page 59, Max -6x1 - 4x2 + 2x3 with LEQ rows (spec 476)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, -6), (2, -4), (3, 2)])]
      [ .leq (varLitMap [(1, 1), (2, 1), (3, 4)]) 20
      , .leq (varLitMap [(2, -5), (3, 5)]) 100
      , .leq (varLitMap [(1, 1), (3, 1)]) 400 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (4, ⟨varLitMap [(1, -1), (2, -1), (3, -4)], 20⟩)
                 , (5, ⟨varLitMap [(2, 5), (3, -5)], 100⟩)
                 , (6, ⟨varLitMap [(1, -1), (3, -1)], 400⟩) ]
               slackVars := [6, 5, 4]
               artificialVars := []
               objectiveVar := 7 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, -6), (2, -4), (3, 2)])
                                   outcome := .optimal (varLitMap [(3, 5)]) } ]
           transforms := []
           originalVars := varSet [1, 2, 3] }

-- made-easy-p59b-3 (`solver.ghci`): page 59, Min -6x1 - 4x2 + 2x3 with GEQ rows: unbounded (spec 486)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, -6), (2, -4), (3, 2)])]
      [ .geq (varLitMap [(1, 1), (2, 1), (3, 4)]) 20
      , .geq (varLitMap [(2, -5), (3, 5)]) 100
      , .geq (varLitMap [(1, 1), (3, 1)]) 400 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(2, -1), (5, -1 / 5), (6, 1)], 380⟩)
                 , (3, ⟨varLitMap [(2, 1), (5, 1 / 5), (6, 0)], 20⟩)
                 , (4, ⟨varLitMap [(2, 4), (5, 3 / 5), (6, 1)], 440⟩)
                 , (10, ⟨varLitMap [(2, 0), (5, 0), (6, 0)], 0⟩) ]
               slackVars := [6, 5, 4]
               artificialVars := [7, 8, 9]
               objectiveVar := 10 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, -6), (2, -4), (3, 2)])
                                   outcome := .unbounded } ]
           transforms := []
           originalVars := varSet [1, 2, 3] }

-- made-easy-p59b-4 (`solver.ghci`): page 59, Max -6x1 - 4x2 + 2x3 with GEQ rows: unbounded (spec 496)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, -6), (2, -4), (3, 2)])]
      [ .geq (varLitMap [(1, 1), (2, 1), (3, 4)]) 20
      , .geq (varLitMap [(2, -5), (3, 5)]) 100
      , .geq (varLitMap [(1, 1), (3, 1)]) 400 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(2, -1), (5, -1 / 5), (6, 1)], 380⟩)
                 , (3, ⟨varLitMap [(2, 1), (5, 1 / 5), (6, 0)], 20⟩)
                 , (4, ⟨varLitMap [(2, 4), (5, 3 / 5), (6, 1)], 440⟩)
                 , (10, ⟨varLitMap [(2, 0), (5, 0), (6, 0)], 0⟩) ]
               slackVars := [6, 5, 4]
               artificialVars := [7, 8, 9]
               objectiveVar := 10 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, -6), (2, -4), (3, 2)])
                                   outcome := .unbounded } ]
           transforms := []
           originalVars := varSet [1, 2, 3] }

-- made-easy-p59c-1 (`solver.ghci`): page 59, Max 3x1 + 5x2 + 2x3 with LEQ rows (spec 508)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 3), (2, 5), (3, 2)])]
      [ .leq (varLitMap [(1, 5), (2, 1), (3, 4)]) 50
      , .leq (varLitMap [(1, 1), (2, -1), (3, 1)]) 150
      , .leq (varLitMap [(1, 2), (2, 1), (3, 2)]) 100 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (4, ⟨varLitMap [(1, -5), (2, -1), (3, -4)], 50⟩)
                 , (5, ⟨varLitMap [(1, -1), (2, 1), (3, -1)], 150⟩)
                 , (6, ⟨varLitMap [(1, -2), (2, -1), (3, -2)], 100⟩) ]
               slackVars := [6, 5, 4]
               artificialVars := []
               objectiveVar := 7 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 3), (2, 5), (3, 2)])
                                   outcome := .optimal (varLitMap [(2, 50)]) } ]
           transforms := []
           originalVars := varSet [1, 2, 3] }

-- made-easy-p59c-2 (`solver.ghci`): page 59, Min 3x1 + 5x2 + 2x3 with LEQ rows (spec 518)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, 3), (2, 5), (3, 2)])]
      [ .leq (varLitMap [(1, 5), (2, 1), (3, 4)]) 50
      , .leq (varLitMap [(1, 1), (2, -1), (3, 1)]) 150
      , .leq (varLitMap [(1, 2), (2, 1), (3, 2)]) 100 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (4, ⟨varLitMap [(1, -5), (2, -1), (3, -4)], 50⟩)
                 , (5, ⟨varLitMap [(1, -1), (2, 1), (3, -1)], 150⟩)
                 , (6, ⟨varLitMap [(1, -2), (2, -1), (3, -2)], 100⟩) ]
               slackVars := [6, 5, 4]
               artificialVars := []
               objectiveVar := 7 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 3), (2, 5), (3, 2)])
                                   outcome := .optimal (varLitMap []) } ]
           transforms := []
           originalVars := varSet [1, 2, 3] }

-- made-easy-p59c-3 (`solver.ghci`): page 59, Max 3x1 + 5x2 + 2x3 with GEQ rows: unbounded (spec 528)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 3), (2, 5), (3, 2)])]
      [ .geq (varLitMap [(1, 5), (2, 1), (3, 4)]) 50
      , .geq (varLitMap [(1, 1), (2, -1), (3, 1)]) 150
      , .geq (varLitMap [(1, 2), (2, 1), (3, 2)]) 100 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (3, ⟨varLitMap [(1, -1), (2, 1), (5, 1)], 150⟩)
                 , (4, ⟨varLitMap [(1, 1), (2, 5), (5, 4)], 550⟩)
                 , (6, ⟨varLitMap [(1, 0), (2, 3), (5, 2)], 200⟩)
                 , (10, ⟨varLitMap [(1, 0), (2, 0), (5, 0)], 0⟩) ]
               slackVars := [6, 5, 4]
               artificialVars := [7, 8, 9]
               objectiveVar := 10 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 3), (2, 5), (3, 2)])
                                   outcome := .unbounded } ]
           transforms := []
           originalVars := varSet [1, 2, 3] }

-- made-easy-p59c-4 (`solver.ghci`): page 59, Min 3x1 + 5x2 + 2x3 with GEQ rows (spec 538)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, 3), (2, 5), (3, 2)])]
      [ .geq (varLitMap [(1, 5), (2, 1), (3, 4)]) 50
      , .geq (varLitMap [(1, 1), (2, -1), (3, 1)]) 150
      , .geq (varLitMap [(1, 2), (2, 1), (3, 2)]) 100 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (3, ⟨varLitMap [(1, -1), (2, 1), (5, 1)], 150⟩)
                 , (4, ⟨varLitMap [(1, 1), (2, 5), (5, 4)], 550⟩)
                 , (6, ⟨varLitMap [(1, 0), (2, 3), (5, 2)], 200⟩)
                 , (10, ⟨varLitMap [(1, 0), (2, 0), (5, 0)], 0⟩) ]
               slackVars := [6, 5, 4]
               artificialVars := [7, 8, 9]
               objectiveVar := 10 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 3), (2, 5), (3, 2)])
                                   outcome := .optimal (varLitMap [(3, 150)]) } ]
           transforms := []
           originalVars := varSet [1, 2, 3] }

/-! ## Systems that need two phases (eng.uwaterloo.ca phase1.pdf) -/

-- two-phase-1 (`solver.ghci`): Max x1 - x2 + x3 with LEQ rows (spec 346)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1), (2, -1), (3, 1)])]
      [ .leq (varLitMap [(1, 2), (2, -1), (3, 2)]) 4
      , .leq (varLitMap [(1, 2), (2, -3), (3, 1)]) (-5)
      , .leq (varLitMap [(1, -1), (2, 1), (3, -2)]) (-1) ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(4, -1), (5, 0), (6, -1)], 3⟩)
                 , (2, ⟨varLitMap [(4, -3 / 5), (5, 2 / 5), (6, -2 / 5)], 4⟩)
                 , (3, ⟨varLitMap [(4, 1 / 5), (5, 1 / 5), (6, 4 / 5)], 1⟩)
                 , (9, ⟨varLitMap [(4, 0), (5, 0), (6, 0)], 0⟩) ]
               slackVars := [6, 5, 4]
               artificialVars := [7, 8]
               objectiveVar := 9 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1), (2, -1), (3, 1)])
                                   outcome := .optimal (varLitMap [(2, 14 / 5), (3, 17 / 5)]) } ]
           transforms := []
           originalVars := varSet [1, 2, 3] }

-- two-phase-2 (`solver.ghci`): Min x1 - x2 + x3 with LEQ rows: unbounded (spec 356)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, 1), (2, -1), (3, 1)])]
      [ .leq (varLitMap [(1, 2), (2, -1), (3, 2)]) 4
      , .leq (varLitMap [(1, 2), (2, -3), (3, 1)]) (-5)
      , .leq (varLitMap [(1, -1), (2, 1), (3, -2)]) (-1) ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(4, -1), (5, 0), (6, -1)], 3⟩)
                 , (2, ⟨varLitMap [(4, -3 / 5), (5, 2 / 5), (6, -2 / 5)], 4⟩)
                 , (3, ⟨varLitMap [(4, 1 / 5), (5, 1 / 5), (6, 4 / 5)], 1⟩)
                 , (9, ⟨varLitMap [(4, 0), (5, 0), (6, 0)], 0⟩) ]
               slackVars := [6, 5, 4]
               artificialVars := [7, 8]
               objectiveVar := 9 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 1), (2, -1), (3, 1)])
                                   outcome := .unbounded } ]
           transforms := []
           originalVars := varSet [1, 2, 3] }

-- two-phase-3 (`solver.ghci`): Max x1 - x2 + x3 with GEQ rows (spec 366)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1), (2, -1), (3, 1)])]
      [ .geq (varLitMap [(1, 2), (2, -1), (3, 2)]) 4
      , .geq (varLitMap [(1, 2), (2, -3), (3, 1)]) (-5)
      , .geq (varLitMap [(1, -1), (2, 1), (3, -2)]) (-1) ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(3, 0), (4, 1), (6, 1)], 3⟩)
                 , (2, ⟨varLitMap [(3, 2), (4, 1), (6, 2)], 2⟩)
                 , (5, ⟨varLitMap [(3, -5), (4, -1), (6, -4)], 5⟩)
                 , (8, ⟨varLitMap [(3, 0), (4, 0), (6, 0)], 0⟩) ]
               slackVars := [6, 5, 4]
               artificialVars := [7]
               objectiveVar := 8 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1), (2, -1), (3, 1)])
                                   outcome := .optimal (varLitMap [(1, 3), (2, 2)]) } ]
           transforms := []
           originalVars := varSet [1, 2, 3] }

-- two-phase-4 (`solver.ghci`): Min x1 - x2 + x3 with GEQ rows (spec 376)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, 1), (2, -1), (3, 1)])]
      [ .geq (varLitMap [(1, 2), (2, -1), (3, 2)]) 4
      , .geq (varLitMap [(1, 2), (2, -3), (3, 1)]) (-5)
      , .geq (varLitMap [(1, -1), (2, 1), (3, -2)]) (-1) ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(3, 0), (4, 1), (6, 1)], 3⟩)
                 , (2, ⟨varLitMap [(3, 2), (4, 1), (6, 2)], 2⟩)
                 , (5, ⟨varLitMap [(3, -5), (4, -1), (6, -4)], 5⟩)
                 , (8, ⟨varLitMap [(3, 0), (4, 0), (6, 0)], 0⟩) ]
               slackVars := [6, 5, 4]
               artificialVars := [7]
               objectiveVar := 8 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 1), (2, -1), (3, 1)])
                                   outcome := .optimal (varLitMap [(1, 17 / 4), (2, 9 / 2)]) } ]
           transforms := []
           originalVars := varSet [1, 2, 3] }

/-! ## Simple systems, infeasible systems and the LEQ/GEQ reduction -/

-- simple-1 (`solver.ghci`): Max x1 with x1 <= 15 (spec 549)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1)]) 15]
    == .ok
         { feasibleSystem := some
             { dict := dict [(2, ⟨varLitMap [(1, -1)], 15⟩)]
               slackVars := [2]
               artificialVars := []
               objectiveVar := 3 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 15)]) } ]
           transforms := []
           originalVars := varSet [1] }

-- simple-2 (`solver.ghci`): Max 2x1 with mixed rows (spec 557)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 2)])]
      [.leq (varLitMap [(1, 2)]) 20, .geq (varLitMap [(2, 1)]) 10]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (2, ⟨varLitMap [(4, 1)], 10⟩)
                 , (3, ⟨varLitMap [(1, -2)], 20⟩)
                 , (6, ⟨varLitMap [(4, 0)], 0⟩) ]
               slackVars := [4, 3]
               artificialVars := [5]
               objectiveVar := 6 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 2)])
                                   outcome := .optimal (varLitMap [(1, 10), (2, 10)]) } ]
           transforms := []
           originalVars := varSet [1, 2] }

-- simple-3 (`solver.ghci`): Min 2x1 with mixed rows (spec 574)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, 2)])]
      [.leq (varLitMap [(1, 2)]) 20, .geq (varLitMap [(2, 1)]) 10]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (2, ⟨varLitMap [(4, 1)], 10⟩)
                 , (3, ⟨varLitMap [(1, -2)], 20⟩)
                 , (6, ⟨varLitMap [(4, 0)], 0⟩) ]
               slackVars := [4, 3]
               artificialVars := [5]
               objectiveVar := 6 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 2)])
                                   outcome := .optimal (varLitMap [(2, 10)]) } ]
           transforms := []
           originalVars := varSet [1, 2] }

-- infeasible-1 (`solver.ghci`): x1 <= 15 and x1 >= 15.01 (spec 584)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1)]) 15, .geq (varLitMap [(1, 1)]) (1501 / 100)]
    == .ok
         { feasibleSystem := none
           objectiveResults := []
           transforms := []
           originalVars := varSet [1] }

-- infeasible-2 (`solver.ghci`): conflicting bounds with a further row (spec 593)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1)])]
      [ .leq (varLitMap [(1, 1)]) 15
      , .geq (varLitMap [(1, 1)]) (1501 / 100)
      , .geq (varLitMap [(2, 1)]) 10 ]
    == .ok
         { feasibleSystem := none
           objectiveResults := []
           transforms := []
           originalVars := varSet [1, 2] }

-- infeasible-3 (`solver.ghci`): duplicate GEQ rows are feasible (spec 603)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, 1)])]
      [.geq (varLitMap [(1, 1), (2, 1)]) 1, .geq (varLitMap [(1, 1), (2, 1)]) 1]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [(1, ⟨varLitMap [(2, -1), (3, 1)], 1⟩), (5, ⟨varLitMap [(2, 0), (3, 0)], 0⟩)]
               slackVars := [3]
               artificialVars := [4]
               objectiveVar := 5 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(2, 1)]) } ]
           transforms := []
           originalVars := varSet [1, 2] }

-- infeasible-4 (`solver.ghci`): x1 + x2 >= 2 and x1 + x2 <= 1 (spec 612)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, 1)])]
      [.geq (varLitMap [(1, 1), (2, 1)]) 2, .leq (varLitMap [(1, 1), (2, 1)]) 1]
    == .ok
         { feasibleSystem := none
           objectiveResults := []
           transforms := []
           originalVars := varSet [1, 2] }

-- leq-geq-1 (`solver.ghci`): GEQ and LEQ pairs reduce to equations, Min x1 (spec 622)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, 1)])]
      [ .geq (varLitMap [(1, 1)]) 3
      , .leq (varLitMap [(1, 1)]) 3
      , .geq (varLitMap [(2, 1)]) 3
      , .leq (varLitMap [(2, 1)]) 3 ]
    == .ok
         { feasibleSystem := some
             { dict := dict [(1, ⟨varLitMap [], 3⟩), (2, ⟨varLitMap [], 3⟩), (5, ⟨varLitMap [], 0⟩)]
               slackVars := []
               artificialVars := [3, 4]
               objectiveVar := 5 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 3), (2, 3)]) } ]
           transforms := []
           originalVars := varSet [1, 2] }

-- leq-geq-2 (`solver.ghci`): GEQ and LEQ pairs reduce to equations, Max x1 + 2x2
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1), (2, 2)])]
      [ .geq (varLitMap [(1, 1)]) 3
      , .leq (varLitMap [(1, 1)]) 3
      , .geq (varLitMap [(2, 1)]) 3
      , .leq (varLitMap [(2, 1)]) 3 ]
    == .ok
         { feasibleSystem := some
             { dict := dict [(1, ⟨varLitMap [], 3⟩), (2, ⟨varLitMap [], 3⟩), (5, ⟨varLitMap [], 0⟩)]
               slackVars := []
               artificialVars := [3, 4]
               objectiveVar := 5 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1), (2, 2)])
                                   outcome := .optimal (varLitMap [(1, 3), (2, 3)]) } ]
           transforms := []
           originalVars := varSet [1, 2] }

-- leq-geq-3 (`solver.ghci`): the corner simplifySystem does not fully reduce: LEQ, GEQ, LEQ on one key
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1), (2, 1)])]
      [ .leq (varLitMap [(1, 1), (2, 1)]) 5
      , .geq (varLitMap [(1, 1), (2, 1)]) 5
      , .leq (varLitMap [(1, 1), (2, 1)]) 5
      , .leq (varLitMap [(1, 1)]) 3 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(4, -1)], 3⟩)
                 , (2, ⟨varLitMap [(4, 1)], 2⟩)
                 , (3, ⟨varLitMap [(4, 0)], 0⟩)
                 , (6, ⟨varLitMap [(4, 0)], 0⟩) ]
               slackVars := [4, 3]
               artificialVars := [5]
               objectiveVar := 6 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1), (2, 1)])
                                   outcome := .optimal (varLitMap [(1, 3), (2, 2)]) } ]
           transforms := []
           originalVars := varSet [1, 2] }

/-! ## Fractional data (PolyPaver) -/

-- polypaver-1 (`solver.ghci`): region [0, 2.5]^2, Min x1 (spec 691)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, 1)])]
      [ .leq (varLitMap [(1, -1), (2, -9 / 10), (3, -1)]) (-4)
      , .geq (varLitMap [(1, -9 / 10), (2, -4 / 5), (3, -1)]) (-5)
      , .geq (varLitMap [(1, 1)]) 0
      , .leq (varLitMap [(1, 1)]) (5 / 2)
      , .geq (varLitMap [(2, 1)]) 0
      , .leq (varLitMap [(2, 1)]) (5 / 2)
      , .leq (varLitMap [(3, 1)]) 0 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(7, -1)], 5 / 2⟩)
                 , (2, ⟨varLitMap [(3, -10 / 9), (4, 10 / 9), (7, 10 / 9)], 5 / 3⟩)
                 , (5, ⟨varLitMap [(3, -1 / 9), (4, -8 / 9), (7, 1 / 90)], 17 / 12⟩)
                 , (6, ⟨varLitMap [(7, -1)], 5 / 2⟩)
                 , (8, ⟨varLitMap [(3, -10 / 9), (4, 10 / 9), (7, 10 / 9)], 5 / 3⟩)
                 , (9, ⟨varLitMap [(3, 10 / 9), (4, -10 / 9), (7, -10 / 9)], 5 / 6⟩)
                 , (10, ⟨varLitMap [(3, -1)], 0⟩)
                 , (12, ⟨varLitMap [(3, 0), (4, 0), (7, 0)], 0⟩) ]
               slackVars := [10, 9, 8, 7, 6, 5, 4]
               artificialVars := [11]
               objectiveVar := 12 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 1)])
                                   outcome := .optimal
                                     (varLitMap [(1, 7 / 4), (2, 5 / 2), (3, 0)]) } ]
           transforms := []
           originalVars := varSet [1, 2, 3] }

-- polypaver-2 (`solver.ghci`): region [0, 2.5]^2, Max x1 (spec 696)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1)])]
      [ .leq (varLitMap [(1, -1), (2, -9 / 10), (3, -1)]) (-4)
      , .geq (varLitMap [(1, -9 / 10), (2, -4 / 5), (3, -1)]) (-5)
      , .geq (varLitMap [(1, 1)]) 0
      , .leq (varLitMap [(1, 1)]) (5 / 2)
      , .geq (varLitMap [(2, 1)]) 0
      , .leq (varLitMap [(2, 1)]) (5 / 2)
      , .leq (varLitMap [(3, 1)]) 0 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(7, -1)], 5 / 2⟩)
                 , (2, ⟨varLitMap [(3, -10 / 9), (4, 10 / 9), (7, 10 / 9)], 5 / 3⟩)
                 , (5, ⟨varLitMap [(3, -1 / 9), (4, -8 / 9), (7, 1 / 90)], 17 / 12⟩)
                 , (6, ⟨varLitMap [(7, -1)], 5 / 2⟩)
                 , (8, ⟨varLitMap [(3, -10 / 9), (4, 10 / 9), (7, 10 / 9)], 5 / 3⟩)
                 , (9, ⟨varLitMap [(3, 10 / 9), (4, -10 / 9), (7, -10 / 9)], 5 / 6⟩)
                 , (10, ⟨varLitMap [(3, -1)], 0⟩)
                 , (12, ⟨varLitMap [(3, 0), (4, 0), (7, 0)], 0⟩) ]
               slackVars := [10, 9, 8, 7, 6, 5, 4]
               artificialVars := [11]
               objectiveVar := 12 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 5 / 2), (2, 5 / 3)]) } ]
           transforms := []
           originalVars := varSet [1, 2, 3] }

-- polypaver-3 (`solver.ghci`): region [0, 2.5]^2, Min x2 (spec 704)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩)])
      [.min (varLitMap [(2, 1)])]
      [ .leq (varLitMap [(1, -1), (2, -9 / 10), (3, -1)]) (-4)
      , .geq (varLitMap [(1, -9 / 10), (2, -4 / 5), (3, -1)]) (-5)
      , .geq (varLitMap [(1, 1)]) 0
      , .leq (varLitMap [(1, 1)]) (5 / 2)
      , .geq (varLitMap [(2, 1)]) 0
      , .leq (varLitMap [(2, 1)]) (5 / 2)
      , .leq (varLitMap [(3, 1)]) 0 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(7, -1)], 5 / 2⟩)
                 , (2, ⟨varLitMap [(3, -10 / 9), (4, 10 / 9), (7, 10 / 9)], 5 / 3⟩)
                 , (5, ⟨varLitMap [(3, -1 / 9), (4, -8 / 9), (7, 1 / 90)], 17 / 12⟩)
                 , (6, ⟨varLitMap [(7, -1)], 5 / 2⟩)
                 , (8, ⟨varLitMap [(3, -10 / 9), (4, 10 / 9), (7, 10 / 9)], 5 / 3⟩)
                 , (9, ⟨varLitMap [(3, 10 / 9), (4, -10 / 9), (7, -10 / 9)], 5 / 6⟩)
                 , (10, ⟨varLitMap [(3, -1)], 0⟩)
                 , (12, ⟨varLitMap [(3, 0), (4, 0), (7, 0)], 0⟩) ]
               slackVars := [10, 9, 8, 7, 6, 5, 4]
               artificialVars := [11]
               objectiveVar := 12 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(2, 1)])
                                   outcome := .optimal
                                     (varLitMap [(1, 5 / 2), (2, 5 / 3), (3, 0)]) } ]
           transforms := []
           originalVars := varSet [1, 2, 3] }

-- polypaver-4 (`solver.ghci`): region [0, 1.5]^2, Max x1: infeasible (spec 740)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1)])]
      [ .leq (varLitMap [(1, -1), (2, -9 / 10), (3, -1)]) (-4)
      , .geq (varLitMap [(1, -9 / 10), (2, -4 / 5), (3, -1)]) (-5)
      , .geq (varLitMap [(1, 1)]) 0
      , .leq (varLitMap [(1, 1)]) (3 / 2)
      , .geq (varLitMap [(2, 1)]) 0
      , .leq (varLitMap [(2, 1)]) (3 / 2)
      , .leq (varLitMap [(3, 1)]) 0 ]
    == .ok
         { feasibleSystem := none
           objectiveResults := []
           transforms := []
           originalVars := varSet [1, 2, 3] }

-- polypaver-5 (`solver.ghci`): region [0, 3.5]^2, Min x1 (spec 791)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, 1)])]
      [ .leq (varLitMap [(1, -1), (2, -9 / 10), (3, -1)]) (-4)
      , .geq (varLitMap [(1, -9 / 10), (2, -4 / 5), (3, -1)]) (-5)
      , .geq (varLitMap [(1, 1)]) 0
      , .leq (varLitMap [(1, 1)]) (7 / 2)
      , .geq (varLitMap [(2, 1)]) 0
      , .leq (varLitMap [(2, 1)]) (7 / 2)
      , .leq (varLitMap [(3, 1)]) 0 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(7, -1)], 7 / 2⟩)
                 , (2, ⟨varLitMap [(3, -10 / 9), (4, 10 / 9), (7, 10 / 9)], 5 / 9⟩)
                 , (5, ⟨varLitMap [(3, -1 / 9), (4, -8 / 9), (7, 1 / 90)], 253 / 180⟩)
                 , (6, ⟨varLitMap [(7, -1)], 7 / 2⟩)
                 , (8, ⟨varLitMap [(3, -10 / 9), (4, 10 / 9), (7, 10 / 9)], 5 / 9⟩)
                 , (9, ⟨varLitMap [(3, 10 / 9), (4, -10 / 9), (7, -10 / 9)], 53 / 18⟩)
                 , (10, ⟨varLitMap [(3, -1)], 0⟩)
                 , (12, ⟨varLitMap [(3, 0), (4, 0), (7, 0)], 0⟩) ]
               slackVars := [10, 9, 8, 7, 6, 5, 4]
               artificialVars := [11]
               objectiveVar := 12 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 1)])
                                   outcome := .optimal
                                     (varLitMap [(1, 17 / 20), (2, 7 / 2), (3, 0)]) } ]
           transforms := []
           originalVars := varSet [1, 2, 3] }

-- polypaver-6 (`solver.ghci`): region [0, 3.5]^2, Max x2 (spec 796)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩)])
      [.max (varLitMap [(2, 1)])]
      [ .leq (varLitMap [(1, -1), (2, -9 / 10), (3, -1)]) (-4)
      , .geq (varLitMap [(1, -9 / 10), (2, -4 / 5), (3, -1)]) (-5)
      , .geq (varLitMap [(1, 1)]) 0
      , .leq (varLitMap [(1, 1)]) (7 / 2)
      , .geq (varLitMap [(2, 1)]) 0
      , .leq (varLitMap [(2, 1)]) (7 / 2)
      , .leq (varLitMap [(3, 1)]) 0 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(7, -1)], 7 / 2⟩)
                 , (2, ⟨varLitMap [(3, -10 / 9), (4, 10 / 9), (7, 10 / 9)], 5 / 9⟩)
                 , (5, ⟨varLitMap [(3, -1 / 9), (4, -8 / 9), (7, 1 / 90)], 253 / 180⟩)
                 , (6, ⟨varLitMap [(7, -1)], 7 / 2⟩)
                 , (8, ⟨varLitMap [(3, -10 / 9), (4, 10 / 9), (7, 10 / 9)], 5 / 9⟩)
                 , (9, ⟨varLitMap [(3, 10 / 9), (4, -10 / 9), (7, -10 / 9)], 53 / 18⟩)
                 , (10, ⟨varLitMap [(3, -1)], 0⟩)
                 , (12, ⟨varLitMap [(3, 0), (4, 0), (7, 0)], 0⟩) ]
               slackVars := [10, 9, 8, 7, 6, 5, 4]
               artificialVars := [11]
               objectiveVar := 12 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(2, 1)])
                                   outcome := .optimal (varLitMap [(1, 22 / 9), (2, 7 / 2)]) } ]
           transforms := []
           originalVars := varSet [1, 2, 3] }

-- polypaver-7 (`solver.ghci`): two functions, Min x2: infeasible (spec 854)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap
         [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩), (4, ⟨some 0, none⟩)])
      [.min (varLitMap [(2, 1)])]
      [ .leq (varLitMap [(1, -1), (2, -9 / 10), (3, -1)]) (-4)
      , .geq (varLitMap [(1, -9 / 10), (2, -4 / 5), (3, -1)]) (-5)
      , .leq (varLitMap [(1, -1), (2, -9 / 10), (4, -1)]) (-1)
      , .geq (varLitMap [(1, -9 / 10), (2, -4 / 5), (4, -1)]) (-2)
      , .geq (varLitMap [(1, 1)]) 0
      , .leq (varLitMap [(1, 1)]) (5 / 2)
      , .geq (varLitMap [(2, 1)]) 0
      , .leq (varLitMap [(2, 1)]) (5 / 2)
      , .leq (varLitMap [(3, 1)]) 0
      , .leq (varLitMap [(4, 1)]) 0 ]
    == .ok
         { feasibleSystem := none
           objectiveResults := []
           transforms := []
           originalVars := varSet [1, 2, 3, 4] }

-- polypaver-8 (`solver.ghci`): two functions, Max x1 (spec 892)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap
         [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩), (4, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1)])]
      [ .leq (varLitMap [(1, -1), (2, -9 / 10), (3, -1)]) (-4)
      , .geq (varLitMap [(1, -9 / 10), (2, -4 / 5), (3, -1)]) (-5)
      , .leq (varLitMap [(1, -33 / 50), (2, -33 / 50), (4, -1)]) (-3)
      , .geq (varLitMap [(1, -33 / 50), (2, -33 / 50), (4, -1)]) (-4)
      , .geq (varLitMap [(1, 1)]) 0
      , .leq (varLitMap [(1, 1)]) (5 / 2)
      , .geq (varLitMap [(2, 1)]) 0
      , .leq (varLitMap [(2, 1)]) (5 / 2)
      , .leq (varLitMap [(3, 1)]) 0
      , .leq (varLitMap [(4, 1)]) 0 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(10, -1)], 5 / 2⟩)
                 , (2, ⟨varLitMap [(3, 0), (7, 50 / 33), (10, 1), (14, 50 / 33)], 45 / 22⟩)
                 , (4, ⟨varLitMap [(14, -1)], 0⟩)
                 , (5, ⟨varLitMap [(3, 1), (7, 15 / 11), (10, -1 / 10), (14, 15 / 11)], 15 / 44⟩)
                 , (6, ⟨varLitMap [(3, -1), (7, -40 / 33), (10, 1 / 10), (14, -40 / 33)], 49 / 44⟩)
                 , (8, ⟨varLitMap [(3, 0), (7, -1), (10, 0), (14, 0)], 1⟩)
                 , (9, ⟨varLitMap [(10, -1)], 5 / 2⟩)
                 , (11, ⟨varLitMap [(3, 0), (7, 50 / 33), (10, 1), (14, 50 / 33)], 45 / 22⟩)
                 , (12, ⟨varLitMap [(3, 0), (7, -50 / 33), (10, -1), (14, -50 / 33)], 5 / 11⟩)
                 , (13, ⟨varLitMap [(3, -1)], 0⟩)
                 , (17, ⟨varLitMap [(3, 0), (7, 0), (10, 0), (14, 0)], 0⟩) ]
               slackVars := [14, 13, 12, 11, 10, 9, 8, 7, 6, 5]
               artificialVars := [15, 16]
               objectiveVar := 17 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal
                                     (varLitMap [(1, 5 / 2), (2, 45 / 22), (4, 0)]) } ]
           transforms := []
           originalVars := varSet [1, 2, 3, 4] }

-- polypaver-9 (`solver.ghci`): two functions, Min x1 (spec 897)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap
         [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩), (4, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, 1)])]
      [ .leq (varLitMap [(1, -1), (2, -9 / 10), (3, -1)]) (-4)
      , .geq (varLitMap [(1, -9 / 10), (2, -4 / 5), (3, -1)]) (-5)
      , .leq (varLitMap [(1, -33 / 50), (2, -33 / 50), (4, -1)]) (-3)
      , .geq (varLitMap [(1, -33 / 50), (2, -33 / 50), (4, -1)]) (-4)
      , .geq (varLitMap [(1, 1)]) 0
      , .leq (varLitMap [(1, 1)]) (5 / 2)
      , .geq (varLitMap [(2, 1)]) 0
      , .leq (varLitMap [(2, 1)]) (5 / 2)
      , .leq (varLitMap [(3, 1)]) 0
      , .leq (varLitMap [(4, 1)]) 0 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(10, -1)], 5 / 2⟩)
                 , (2, ⟨varLitMap [(3, 0), (7, 50 / 33), (10, 1), (14, 50 / 33)], 45 / 22⟩)
                 , (4, ⟨varLitMap [(14, -1)], 0⟩)
                 , (5, ⟨varLitMap [(3, 1), (7, 15 / 11), (10, -1 / 10), (14, 15 / 11)], 15 / 44⟩)
                 , (6, ⟨varLitMap [(3, -1), (7, -40 / 33), (10, 1 / 10), (14, -40 / 33)], 49 / 44⟩)
                 , (8, ⟨varLitMap [(3, 0), (7, -1), (10, 0), (14, 0)], 1⟩)
                 , (9, ⟨varLitMap [(10, -1)], 5 / 2⟩)
                 , (11, ⟨varLitMap [(3, 0), (7, 50 / 33), (10, 1), (14, 50 / 33)], 45 / 22⟩)
                 , (12, ⟨varLitMap [(3, 0), (7, -50 / 33), (10, -1), (14, -50 / 33)], 5 / 11⟩)
                 , (13, ⟨varLitMap [(3, -1)], 0⟩)
                 , (17, ⟨varLitMap [(3, 0), (7, 0), (10, 0), (14, 0)], 0⟩) ]
               slackVars := [14, 13, 12, 11, 10, 9, 8, 7, 6, 5]
               artificialVars := [15, 16]
               objectiveVar := 17 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 1)])
                                   outcome := .optimal
                                     (varLitMap [(1, 45 / 22), (2, 5 / 2), (4, 0)]) } ]
           transforms := []
           originalVars := varSet [1, 2, 3, 4] }

/-! ## QuickCheck regressions and explicit zero coefficients -/

-- quickcheck-1 (`solver.ghci`): an explicit zero coefficient in a non-constant row (spec 913)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 12), (2, -15)])]
      [ .eq (varLitMap [(1, 24), (2, -2)]) (-12)
      , .geq (varLitMap [(1, -20), (2, 11)]) (-7)
      , .geq (varLitMap [(1, -28), (2, 5)]) (-8)
      , .geq (varLitMap [(1, 3), (2, 0)]) 5
      , .leq (varLitMap [(1, -48)]) (-1) ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(5, 1 / 3)], 5 / 3⟩)
                 , (2, ⟨varLitMap [(5, 4)], 26⟩)
                 , (3, ⟨varLitMap [(5, 112 / 3)], 779 / 3⟩)
                 , (4, ⟨varLitMap [(5, 32 / 3)], 274 / 3⟩)
                 , (6, ⟨varLitMap [(5, 16)], 79⟩)
                 , (10, ⟨varLitMap [(5, 0)], 0⟩) ]
               slackVars := [6, 5, 4, 3]
               artificialVars := [7, 8, 9]
               objectiveVar := 10 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 12), (2, -15)])
                                   outcome := .optimal (varLitMap [(1, 5 / 3), (2, 26)]) } ]
           transforms := []
           originalVars := varSet [1, 2] }

-- quickcheck-2 (`solver.ghci`): testQuickCheck2 (spec 925)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, -3), (2, 5)])]
      [ .leq (varLitMap [(1, -6), (2, 6)]) 4
      , .leq (varLitMap [(1, 1), (2, -4), (3, 3)]) (-2)
      , .leq (varLitMap [(1, -4), (2, 7)]) 0 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(3, 7 / 3), (5, 7 / 9), (6, 4 / 9)], 14 / 9⟩)
                 , (2, ⟨varLitMap [(3, 4 / 3), (5, 4 / 9), (6, 1 / 9)], 8 / 9⟩)
                 , (4, ⟨varLitMap [(3, 6), (5, 2), (6, 2)], 8⟩)
                 , (8, ⟨varLitMap [(3, 0), (5, 0), (6, 0)], 0⟩) ]
               slackVars := [6, 5, 4]
               artificialVars := [7]
               objectiveVar := 8 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, -3), (2, 5)])
                                   outcome := .optimal (varLitMap [(1, 14 / 9), (2, 8 / 9)]) } ]
           transforms := []
           originalVars := varSet [1, 2, 3] }

-- quickcheck-3 (`solver.ghci`): testQuickCheck3 (spec 935)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.min (varLitMap [(2, -4)])]
      [ .geq (varLitMap [(1, 5), (2, 4)]) (-4)
      , .leq (varLitMap [(1, -1), (2, -1)]) 2
      , .leq (varLitMap [(2, 1)]) 2
      , .geq (varLitMap [(1, -5), (2, 1)]) (-5) ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (3, ⟨varLitMap [(1, 5), (2, 4)], 4⟩)
                 , (4, ⟨varLitMap [(1, 1), (2, 1)], 2⟩)
                 , (5, ⟨varLitMap [(2, -1)], 2⟩)
                 , (6, ⟨varLitMap [(1, -5), (2, 1)], 5⟩) ]
               slackVars := [6, 5, 4, 3]
               artificialVars := []
               objectiveVar := 7 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(2, -4)])
                                   outcome := .optimal (varLitMap [(2, 2)]) } ]
           transforms := []
           originalVars := varSet [1, 2] }

-- zero-coefficient-1 (`solver.ghci`): an explicit zero coefficient in an objective and in a non-constant row
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1), (2, 0)]), .min (varLitMap [(1, 0), (2, 1)])]
      [.leq (varLitMap [(1, 1), (2, 1)]) 4, .geq (varLitMap [(1, 1), (2, 0)]) 1]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(2, 0), (4, 1)], 1⟩)
                 , (3, ⟨varLitMap [(2, -1), (4, -1)], 3⟩)
                 , (6, ⟨varLitMap [(2, 0), (4, 0)], 0⟩) ]
               slackVars := [4, 3]
               artificialVars := [5]
               objectiveVar := 6 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1), (2, 0)])
                                   outcome := .optimal (varLitMap [(1, 4)]) }
                               , { objectiveFunction := .min (varLitMap [(1, 0), (2, 1)])
                                   outcome := .optimal (varLitMap [(1, 1)]) } ]
           transforms := []
           originalVars := varSet [1, 2] }

-- zero-coefficient-2 (`solver.ghci`): explicit zero coefficients on a shifted and on a split variable
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some (-2), none⟩), (3, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 0), (2, 1), (3, 0)])]
      [ .leq (varLitMap [(1, 1), (2, 1), (3, 0)]) 4
      , .geq (varLitMap [(1, 0), (2, 1)]) (-3)
      , .eq (varLitMap [(2, 0), (3, 1)]) 2 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (3, ⟨varLitMap [(4, 0), (5, 0)], 2⟩)
                 , (7, ⟨varLitMap [(4, -1), (5, 1), (6, -1)], 6⟩)
                 , (8, ⟨varLitMap [(4, 1), (5, -1), (6, 0)], 3⟩)
                 , (10, ⟨varLitMap [(4, 0), (5, 0)], 0⟩) ]
               slackVars := [8, 7]
               artificialVars := [9]
               objectiveVar := 10 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 0), (2, 1), (3, 0)])
                                   outcome := .optimal (varLitMap [(1, -2), (2, 6), (3, 2)]) } ]
           transforms := [.shift 1 6 (-2), .split 2 4 5]
           originalVars := varSet [1, 2, 3] }

/-! ## Zero objectives, and an objective over a variable that is basic after phase one -/

-- zero-objective-1 (`solver.ghci`): Max of the empty objective after artificial variables (spec 946)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩)])
      [.max (varLitMap [])]
      [.geq (varLitMap [(1, 1)]) 1]
    == .ok
         { feasibleSystem := some
             { dict := dict [(1, ⟨varLitMap [(2, 1)], 1⟩), (4, ⟨varLitMap [(2, 0)], 0⟩)]
               slackVars := [2]
               artificialVars := [3]
               objectiveVar := 4 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [])
                                   outcome := .optimal (varLitMap [(1, 1)]) } ]
           transforms := []
           originalVars := varSet [1] }

-- zero-objective-2 (`solver.ghci`): Min of the empty objective after artificial variables (spec 946)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩)])
      [.min (varLitMap [])]
      [.geq (varLitMap [(1, 1)]) 1]
    == .ok
         { feasibleSystem := some
             { dict := dict [(1, ⟨varLitMap [(2, 1)], 1⟩), (4, ⟨varLitMap [(2, 0)], 0⟩)]
               slackVars := [2]
               artificialVars := [3]
               objectiveVar := 4 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [])
                                   outcome := .optimal (varLitMap [(1, 1)]) } ]
           transforms := []
           originalVars := varSet [1] }

-- basic-objective-1a (`solver.ghci`): the objective mentions a variable that is basic after phase one (spec 961): phase one
#guard
  findFeasibleSolution 1000 [.eq (varLitMap [(1, 1), (2, 1)]) 4, .geq (varLitMap [(2, 1)]) 1]
    == .ok
         (some
            { dict := dict
                [ (1, ⟨varLitMap [(3, -1)], 3⟩)
                , (2, ⟨varLitMap [(3, 1)], 1⟩)
                , (6, ⟨varLitMap [(3, 0)], 0⟩) ]
              slackVars := [3]
              artificialVars := [4, 5]
              objectiveVar := 6 })

-- basic-objective-1b (`solver.ghci`): the objective mentions a variable that is basic after phase one (spec 961): phase two
#guard
  optimizeFeasibleSystem
      1000
      (.max (varLitMap [(1, 2), (2, 1)]))
      { dict := dict
          [ (1, ⟨varLitMap [(3, -1)], 3⟩)
          , (2, ⟨varLitMap [(3, 1)], 1⟩)
          , (6, ⟨varLitMap [(3, 0)], 0⟩) ]
        slackVars := [3]
        artificialVars := [4, 5]
        objectiveVar := 6 }
    == .ok (.optimal (varLitMap [(1, 3), (2, 1)]))

-- basic-objective-1c (`solver.ghci`): the objective mentions a variable that is basic after phase one (spec 961): phase two
#guard
  optimizeFeasibleSystem
      1000
      (.min (varLitMap [(1, 2), (2, 1)]))
      { dict := dict
          [ (1, ⟨varLitMap [(3, -1)], 3⟩)
          , (2, ⟨varLitMap [(3, 1)], 1⟩)
          , (6, ⟨varLitMap [(3, 0)], 0⟩) ]
        slackVars := [3]
        artificialVars := [4, 5]
        objectiveVar := 6 }
    == .ok (.optimal (varLitMap [(2, 4)]))

-- basic-objective-2 (`solver.ghci`): the same system through twoPhaseSimplex
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 2), (2, 1)]), .min (varLitMap [(1, 2), (2, 1)])]
      [.eq (varLitMap [(1, 1), (2, 1)]) 4, .geq (varLitMap [(2, 1)]) 1]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(3, -1)], 3⟩)
                 , (2, ⟨varLitMap [(3, 1)], 1⟩)
                 , (6, ⟨varLitMap [(3, 0)], 0⟩) ]
               slackVars := [3]
               artificialVars := [4, 5]
               objectiveVar := 6 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 2), (2, 1)])
                                   outcome := .optimal (varLitMap [(1, 3), (2, 1)]) }
                               , { objectiveFunction := .min (varLitMap [(1, 2), (2, 1)])
                                   outcome := .optimal (varLitMap [(2, 4)]) } ]
           transforms := []
           originalVars := varSet [1, 2] }

/-! ## Constant constraints -/

-- constant-1 (`solver.ghci`): no allocated id falls on a variable that only occurs in a constant row (spec 1030)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (7, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, -1)])]
      [ .leq (varLitMap [(7, 0)]) 1
      , .geq (varLitMap [(1, 1)]) 1
      , .leq (varLitMap [(1, 1)]) 10
      , .leq (varLitMap [(1, 1)]) 11
      , .leq (varLitMap [(1, 1)]) 12 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(8, 1)], 1⟩)
                 , (9, ⟨varLitMap [(8, -1)], 9⟩)
                 , (10, ⟨varLitMap [(8, -1)], 10⟩)
                 , (11, ⟨varLitMap [(8, -1)], 11⟩)
                 , (13, ⟨varLitMap [(8, 0)], 0⟩) ]
               slackVars := [11, 10, 9, 8]
               artificialVars := [12]
               objectiveVar := 13 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, -1)])
                                   outcome := .optimal (varLitMap [(1, 1)]) } ]
           transforms := []
           originalVars := varSet [1, 7] }

-- constant-2 (`solver.ghci`): nor on the fresh variable of a shifted variable that only occurs in a constant row (spec 1041)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (7, ⟨some 3, none⟩)])
      [.max (varLitMap [(1, -1)])]
      [ .leq (varLitMap [(7, 0)]) 1
      , .geq (varLitMap [(1, 1)]) 1
      , .leq (varLitMap [(1, 1)]) 10
      , .leq (varLitMap [(1, 1)]) 11
      , .leq (varLitMap [(1, 1)]) 12
      , .leq (varLitMap [(1, 1)]) 13 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(9, 1)], 1⟩)
                 , (10, ⟨varLitMap [(9, -1)], 9⟩)
                 , (11, ⟨varLitMap [(9, -1)], 10⟩)
                 , (12, ⟨varLitMap [(9, -1)], 11⟩)
                 , (13, ⟨varLitMap [(9, -1)], 12⟩)
                 , (15, ⟨varLitMap [(9, 0)], 0⟩) ]
               slackVars := [13, 12, 11, 10, 9]
               artificialVars := [14]
               objectiveVar := 15 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, -1)])
                                   outcome := .optimal (varLitMap [(1, 1), (7, 3)]) } ]
           transforms := [.shift 7 8 3]
           originalVars := varSet [1, 7] }

-- constant-3a (`solver.ghci`): ids are allocated above a variable that only occurs in a constant row (spec 1052): phase one
#guard
  findFeasibleSolution
      1000
      [ .leq (varLitMap [(7, 0)]) 1
      , .geq (varLitMap [(1, 1)]) 1
      , .leq (varLitMap [(1, 1)]) 10
      , .leq (varLitMap [(1, 1)]) 11
      , .leq (varLitMap [(1, 1)]) 12 ]
    == .ok
         (some
            { dict := dict
                [ (1, ⟨varLitMap [(8, 1)], 1⟩)
                , (9, ⟨varLitMap [(8, -1)], 9⟩)
                , (10, ⟨varLitMap [(8, -1)], 10⟩)
                , (11, ⟨varLitMap [(8, -1)], 11⟩)
                , (13, ⟨varLitMap [(8, 0)], 0⟩) ]
              slackVars := [11, 10, 9, 8]
              artificialVars := [12]
              objectiveVar := 13 })

-- constant-4 (`solver.ghci`): the tautology 0 <= 1 (spec 1063)
#guard
  twoPhaseSimplex 1000 (varDomainMap []) [] [.leq (varLitMap []) 1]
    == .ok
         { feasibleSystem := some
             { dict := dict [], slackVars := [], artificialVars := [], objectiveVar := 1 }
           objectiveResults := []
           transforms := []
           originalVars := varSet [] }

-- constant-5 (`solver.ghci`): the tautology 0 >= -1 (spec 1063)
#guard
  twoPhaseSimplex 1000 (varDomainMap []) [] [.geq (varLitMap []) (-1)]
    == .ok
         { feasibleSystem := some
             { dict := dict [], slackVars := [], artificialVars := [], objectiveVar := 1 }
           objectiveResults := []
           transforms := []
           originalVars := varSet [] }

-- constant-6 (`solver.ghci`): the tautology 0 = 0 (spec 1063)
#guard
  twoPhaseSimplex 1000 (varDomainMap []) [] [.eq (varLitMap []) 0]
    == .ok
         { feasibleSystem := some
             { dict := dict [], slackVars := [], artificialVars := [], objectiveVar := 1 }
           objectiveResults := []
           transforms := []
           originalVars := varSet [] }

-- constant-7 (`solver.ghci`): the contradiction 0 <= -1 (spec 1072)
#guard
  twoPhaseSimplex 1000 (varDomainMap []) [] [.leq (varLitMap []) (-1)]
    == .ok
         { feasibleSystem := none
           objectiveResults := []
           transforms := []
           originalVars := varSet [] }

-- constant-8 (`solver.ghci`): the contradiction 0 >= 1 (spec 1072)
#guard
  twoPhaseSimplex 1000 (varDomainMap []) [] [.geq (varLitMap []) 1]
    == .ok
         { feasibleSystem := none
           objectiveResults := []
           transforms := []
           originalVars := varSet [] }

-- constant-9 (`solver.ghci`): the contradiction 0 = 1 (spec 1072)
#guard
  twoPhaseSimplex 1000 (varDomainMap []) [] [.eq (varLitMap []) 1]
    == .ok
         { feasibleSystem := none
           objectiveResults := []
           transforms := []
           originalVars := varSet [] }

-- constant-10 (`solver.ghci`): the contradiction 0 = -1 (spec 1072)
#guard
  twoPhaseSimplex 1000 (varDomainMap []) [] [.eq (varLitMap []) (-1)]
    == .ok
         { feasibleSystem := none
           objectiveResults := []
           transforms := []
           originalVars := varSet [] }

-- constant-11 (`solver.ghci`): variable rows alongside constant tautologies (spec 1081)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, some 3⟩)])
      [.max (varLitMap [(1, 1)])]
      [ .leq (varLitMap [(1, 1)]) 2
      , .leq (varLitMap []) 1
      , .leq (varLitMap []) 0
      , .geq (varLitMap []) (-1)
      , .geq (varLitMap []) 0
      , .eq (varLitMap []) 0 ]
    == .ok
         { feasibleSystem := some
             { dict := dict [(2, ⟨varLitMap [(1, -1)], 3⟩), (3, ⟨varLitMap [(1, -1)], 2⟩)]
               slackVars := [3, 2]
               artificialVars := []
               objectiveVar := 4 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 2)]) } ]
           transforms := [.addUpperBound 1 3]
           originalVars := varSet [1] }

-- constant-12 (`solver.ghci`): an explicit zero coefficient makes a constant contradiction (spec 1095)
#guard
  twoPhaseSimplex 1000 (varDomainMap [(1, ⟨some 0, none⟩)]) [] [.leq (varLitMap [(1, 0)]) (-1)]
    == .ok
         { feasibleSystem := none
           objectiveResults := []
           transforms := []
           originalVars := varSet [1] }

-- constant-13a (`solver.ghci`): a single constant tautology (spec 1100): phase one
#guard
  findFeasibleSolution 1000 [.leq (varLitMap []) 1]
    == .ok (some { dict := dict [], slackVars := [], artificialVars := [], objectiveVar := 1 })

-- constant-14 (`solver.ghci`): a contradiction after a feasible variable row, with an objective
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1)]) 2, .geq (varLitMap [(2, 0)]) 1]
    == .ok
         { feasibleSystem := none
           objectiveResults := []
           transforms := [.split 2 3 4]
           originalVars := varSet [1, 2] }

/-! ## Empty constraint systems -/

-- empty-1 (`solver.ghci`): Max x1 with 0 <= x1 <= 10 (spec 1112)
#guard
  twoPhaseSimplex 1000 (varDomainMap [(1, ⟨some 0, some 10⟩)]) [.max (varLitMap [(1, 1)])] []
    == .ok
         { feasibleSystem := some
             { dict := dict [(2, ⟨varLitMap [(1, -1)], 10⟩)]
               slackVars := [2]
               artificialVars := []
               objectiveVar := 3 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 10)]) } ]
           transforms := [.addUpperBound 1 10]
           originalVars := varSet [1] }

-- empty-2 (`solver.ghci`): Min x1 with 5 <= x1 <= 15 (spec 1139)
#guard
  twoPhaseSimplex 1000 (varDomainMap [(1, ⟨some 5, some 15⟩)]) [.min (varLitMap [(1, 1)])] []
    == .ok
         { feasibleSystem := some
             { dict := dict [(3, ⟨varLitMap [(2, -1)], 10⟩)]
               slackVars := [3]
               artificialVars := []
               objectiveVar := 4 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 5)]) } ]
           transforms := [.shift 1 2 5, .addUpperBound 1 15]
           originalVars := varSet [1] }

-- empty-3 (`solver.ghci`): Max x1 with -5 <= x1 <= 10 (spec 1148)
#guard
  twoPhaseSimplex 1000 (varDomainMap [(1, ⟨some (-5), some 10⟩)]) [.max (varLitMap [(1, 1)])] []
    == .ok
         { feasibleSystem := some
             { dict := dict [(3, ⟨varLitMap [(2, -1)], 15⟩)]
               slackVars := [3]
               artificialVars := []
               objectiveVar := 4 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 10)]) } ]
           transforms := [.shift 1 2 (-5), .addUpperBound 1 10]
           originalVars := varSet [1] }

-- empty-4 (`solver.ghci`): Max 2x1 - x2 over two bounded ranges (spec 1185)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, some 10⟩), (2, ⟨some 0, some 5⟩)])
      [.max (varLitMap [(1, 2), (2, -1)])]
      []
    == .ok
         { feasibleSystem := some
             { dict := dict [(3, ⟨varLitMap [(1, -1)], 10⟩), (4, ⟨varLitMap [(2, -1)], 5⟩)]
               slackVars := [4, 3]
               artificialVars := []
               objectiveVar := 5 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 2), (2, -1)])
                                   outcome := .optimal (varLitMap [(1, 10)]) } ]
           transforms := [.addUpperBound 1 10, .addUpperBound 2 5]
           originalVars := varSet [1, 2] }

-- empty-5 (`solver.ghci`): Max x1 with x1 >= 0 only: unbounded (spec 1196)
#guard
  twoPhaseSimplex 1000 (varDomainMap [(1, ⟨some 0, none⟩)]) [.max (varLitMap [(1, 1)])] []
    == .ok
         { feasibleSystem := some
             { dict := dict [], slackVars := [], artificialVars := [], objectiveVar := 2 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .unbounded } ]
           transforms := []
           originalVars := varSet [1] }

-- empty-6 (`solver.ghci`): Min x1 with x1 >= 0 only (spec 1203)
#guard
  twoPhaseSimplex 1000 (varDomainMap [(1, ⟨some 0, none⟩)]) [.min (varLitMap [(1, 1)])] []
    == .ok
         { feasibleSystem := some
             { dict := dict [], slackVars := [], artificialVars := [], objectiveVar := 2 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap []) } ]
           transforms := []
           originalVars := varSet [1] }

-- empty-7 (`solver.ghci`): no objectives, no constraints, no domains
#guard
  twoPhaseSimplex 1000 (varDomainMap []) [] []
    == .ok
         { feasibleSystem := some
             { dict := dict [], slackVars := [], artificialVars := [], objectiveVar := 1 }
           objectiveResults := []
           transforms := []
           originalVars := varSet [] }

-- empty-8 (`solver.ghci`): an objective over a variable without a domain, no constraints: unbounded
#guard
  twoPhaseSimplex 1000 (varDomainMap []) [.max (varLitMap [(3, 1)]), .min (varLitMap [(3, 1)])] []
    == .ok
         { feasibleSystem := some
             { dict := dict [], slackVars := [], artificialVars := [], objectiveVar := 6 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(3, 1)])
                                   outcome := .unbounded }
                               , { objectiveFunction := .min (varLitMap [(3, 1)])
                                   outcome := .unbounded } ]
           transforms := [.split 3 4 5]
           originalVars := varSet [3] }

/-! ## Shift -/

-- shift-1 (`solver.ghci`): a negative lower bound, Max (spec 1212)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some (-5), none⟩)])
      [.max (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1)]) 10]
    == .ok
         { feasibleSystem := some
             { dict := dict [(3, ⟨varLitMap [(2, -1)], 15⟩)]
               slackVars := [3]
               artificialVars := []
               objectiveVar := 4 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 10)]) } ]
           transforms := [.shift 1 2 (-5)]
           originalVars := varSet [1] }

-- shift-2 (`solver.ghci`): a negative lower bound, Min (spec 1219)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some (-5), none⟩)])
      [.min (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1)]) 0]
    == .ok
         { feasibleSystem := some
             { dict := dict [(3, ⟨varLitMap [(2, -1)], 5⟩)]
               slackVars := [3]
               artificialVars := []
               objectiveVar := 4 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, -5)]) } ]
           transforms := [.shift 1 2 (-5)]
           originalVars := varSet [1] }

-- shift-3 (`solver.ghci`): the fresh variable is distinct from the existing ones (spec 1226)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some (-1), none⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(2, 1)])]
      [.leq (varLitMap [(1, 1), (2, 1)]) 5]
    == .ok
         { feasibleSystem := some
             { dict := dict [(4, ⟨varLitMap [(2, -1), (3, -1)], 6⟩)]
               slackVars := [4]
               artificialVars := []
               objectiveVar := 5 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(2, 1)])
                                   outcome := .optimal (varLitMap [(1, -1), (2, 6)]) } ]
           transforms := [.shift 1 3 (-1)]
           originalVars := varSet [1, 2] }

-- shift-4 (`solver.ghci`): a positive lower bound, Min (spec 1260)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 5, none⟩)])
      [.min (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1)]) 10]
    == .ok
         { feasibleSystem := some
             { dict := dict [(3, ⟨varLitMap [(2, -1)], 5⟩)]
               slackVars := [3]
               artificialVars := []
               objectiveVar := 4 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 5)]) } ]
           transforms := [.shift 1 2 5]
           originalVars := varSet [1] }

-- shift-5 (`solver.ghci`): a lower bound above the constraint: infeasible (spec 1303)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 10, none⟩)])
      [.max (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1)]) 5]
    == .ok
         { feasibleSystem := none
           objectiveResults := []
           transforms := [.shift 1 2 10]
           originalVars := varSet [1] }

-- shift-6 (`solver.ghci`): a GEQ row tightens the bound, Min (spec 1550)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some (-5), none⟩)])
      [.min (varLitMap [(1, 1)])]
      [.geq (varLitMap [(1, 1)]) 2, .leq (varLitMap [(1, 1)]) 10]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (2, ⟨varLitMap [(3, 1)], 7⟩)
                 , (4, ⟨varLitMap [(3, -1)], 8⟩)
                 , (6, ⟨varLitMap [(3, 0)], 0⟩) ]
               slackVars := [4, 3]
               artificialVars := [5]
               objectiveVar := 6 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 2)]) } ]
           transforms := [.shift 1 2 (-5)]
           originalVars := varSet [1] }

-- shift-7 (`solver.ghci`): an equation and negative bounds, Max (spec 1562)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some (-5), none⟩), (2, ⟨some (-5), none⟩)])
      [.max (varLitMap [(1, 1), (2, 1)])]
      [.eq (varLitMap [(1, 1), (2, -1)]) 0, .leq (varLitMap [(1, 1)]) 10]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (4, ⟨varLitMap [(3, 1)], 0⟩)
                 , (5, ⟨varLitMap [(3, -1)], 15⟩)
                 , (7, ⟨varLitMap [(3, 0)], 0⟩) ]
               slackVars := [5]
               artificialVars := [6]
               objectiveVar := 7 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1), (2, 1)])
                                   outcome := .optimal (varLitMap [(1, 10), (2, 10)]) } ]
           transforms := [.shift 1 4 (-5), .shift 2 3 (-5)]
           originalVars := varSet [1, 2] }

-- shift-8 (`solver.ghci`): an equation and negative bounds, Min (spec 1579)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some (-5), none⟩), (2, ⟨some (-5), none⟩)])
      [.min (varLitMap [(1, 1), (2, 1)])]
      [.eq (varLitMap [(1, 1), (2, -1)]) 0, .leq (varLitMap [(1, 1)]) 10]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (4, ⟨varLitMap [(3, 1)], 0⟩)
                 , (5, ⟨varLitMap [(3, -1)], 15⟩)
                 , (7, ⟨varLitMap [(3, 0)], 0⟩) ]
               slackVars := [5]
               artificialVars := [6]
               objectiveVar := 7 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 1), (2, 1)])
                                   outcome := .optimal (varLitMap [(1, -5), (2, -5)]) } ]
           transforms := [.shift 1 4 (-5), .shift 2 3 (-5)]
           originalVars := varSet [1, 2] }

-- shift-9 (`solver.ghci`): fractional bounds, Max (spec 1597)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some (-7 / 2), none⟩)])
      [.max (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1)]) (5 / 2)]
    == .ok
         { feasibleSystem := some
             { dict := dict [(3, ⟨varLitMap [(2, -1)], 6⟩)]
               slackVars := [3]
               artificialVars := []
               objectiveVar := 4 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 5 / 2)]) } ]
           transforms := [.shift 1 2 (-7 / 2)]
           originalVars := varSet [1] }

-- shift-10 (`solver.ghci`): fractional bounds, Min (spec 1604)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some (-7 / 2), none⟩)])
      [.min (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1)]) (5 / 2)]
    == .ok
         { feasibleSystem := some
             { dict := dict [(3, ⟨varLitMap [(2, -1)], 6⟩)]
               slackVars := [3]
               artificialVars := []
               objectiveVar := 4 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, -7 / 2)]) } ]
           transforms := [.shift 1 2 (-7 / 2)]
           originalVars := varSet [1] }

-- shift-11 (`solver.ghci`): Min 2x1 - x2 with two negative bounds (spec 1518)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some (-5), none⟩), (2, ⟨some (-4), none⟩)])
      [.min (varLitMap [(1, 2), (2, -1)])]
      [.leq (varLitMap [(1, 1)]) 3, .leq (varLitMap [(2, 1)]) 6]
    == .ok
         { feasibleSystem := some
             { dict := dict [(5, ⟨varLitMap [(4, -1)], 8⟩), (6, ⟨varLitMap [(3, -1)], 10⟩)]
               slackVars := [6, 5]
               artificialVars := []
               objectiveVar := 7 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 2), (2, -1)])
                                   outcome := .optimal (varLitMap [(1, -5), (2, 6)]) } ]
           transforms := [.shift 1 4 (-5), .shift 2 3 (-4)]
           originalVars := varSet [1, 2] }

-- shift-12 (`solver.ghci`): a variable at exactly zero with a negative lower bound (spec 1850)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some (-5), none⟩)])
      [.max (varLitMap [(1, 1)])]
      [.eq (varLitMap [(1, 1)]) 0]
    == .ok
         { feasibleSystem := some
             { dict := dict [(2, ⟨varLitMap [], 5⟩), (4, ⟨varLitMap [], 0⟩)]
               slackVars := []
               artificialVars := [3]
               objectiveVar := 4 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 0)]) } ]
           transforms := [.shift 1 2 (-5)]
           originalVars := varSet [1] }

-- shift-13 (`solver.ghci`): a negative bound against conflicting rows: infeasible (spec 1829)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some (-5), none⟩)])
      [.max (varLitMap [(1, 1)])]
      [.geq (varLitMap [(1, 1)]) 10, .leq (varLitMap [(1, 1)]) 5]
    == .ok
         { feasibleSystem := none
           objectiveResults := []
           transforms := [.shift 1 2 (-5)]
           originalVars := varSet [1] }

/-! ## Split -/

-- split-1 (`solver.ghci`): an unbounded variable in a box, Max (spec 1233)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨none, none⟩)])
      [.max (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1)]) 10, .geq (varLitMap [(1, 1)]) (-10)]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [(4, ⟨varLitMap [(2, -1), (3, 1)], 10⟩), (5, ⟨varLitMap [(2, 1), (3, -1)], 10⟩)]
               slackVars := [5, 4]
               artificialVars := []
               objectiveVar := 6 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 10)]) } ]
           transforms := [.split 1 2 3]
           originalVars := varSet [1] }

-- split-2 (`solver.ghci`): an unbounded variable in a box, Min (spec 1243)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨none, none⟩)])
      [.min (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1)]) 10, .geq (varLitMap [(1, 1)]) (-10)]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [(4, ⟨varLitMap [(2, -1), (3, 1)], 10⟩), (5, ⟨varLitMap [(2, 1), (3, -1)], 10⟩)]
               slackVars := [5, 4]
               artificialVars := []
               objectiveVar := 6 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, -10)]) } ]
           transforms := [.split 1 2 3]
           originalVars := varSet [1] }

-- split-3 (`solver.ghci`): an unbounded variable with only an upper row, Min: unbounded (spec 1634)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨none, none⟩)])
      [.min (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1)]) 5]
    == .ok
         { feasibleSystem := some
             { dict := dict [(4, ⟨varLitMap [(2, -1), (3, 1)], 5⟩)]
               slackVars := [4]
               artificialVars := []
               objectiveVar := 5 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 1)])
                                   outcome := .unbounded } ]
           transforms := [.split 1 2 3]
           originalVars := varSet [1] }

-- split-4 (`solver.ghci`): Max x1 - x2 over two unbounded variables (spec 1695)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨none, none⟩), (2, ⟨none, none⟩)])
      [.max (varLitMap [(1, 1), (2, -1)])]
      [ .leq (varLitMap [(1, 1)]) 5
      , .geq (varLitMap [(1, 1)]) (-5)
      , .leq (varLitMap [(2, 1)]) 7
      , .geq (varLitMap [(2, 1)]) (-3) ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (7, ⟨varLitMap [(5, -1), (6, 1)], 5⟩)
                 , (8, ⟨varLitMap [(5, 1), (6, -1)], 5⟩)
                 , (9, ⟨varLitMap [(3, -1), (4, 1)], 7⟩)
                 , (10, ⟨varLitMap [(3, 1), (4, -1)], 3⟩) ]
               slackVars := [10, 9, 8, 7]
               artificialVars := []
               objectiveVar := 11 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1), (2, -1)])
                                   outcome := .optimal (varLitMap [(1, 5), (2, -3)]) } ]
           transforms := [.split 1 5 6, .split 2 3 4]
           originalVars := varSet [1, 2] }

-- split-5 (`solver.ghci`): an equation over unbounded variables, Max (spec 1713)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨none, none⟩), (2, ⟨none, none⟩)])
      [.max (varLitMap [(1, 1)])]
      [.eq (varLitMap [(1, 1), (2, 1)]) 10, .geq (varLitMap [(2, 1)]) (-5)]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (3, ⟨varLitMap [(4, 1), (5, -1), (6, 1)], 10⟩)
                 , (7, ⟨varLitMap [(4, 0), (5, -1), (6, 1)], 15⟩)
                 , (9, ⟨varLitMap [(4, 0), (5, 0), (6, 0)], 0⟩) ]
               slackVars := [7]
               artificialVars := [8]
               objectiveVar := 9 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 15), (2, -5)]) } ]
           transforms := [.split 1 5 6, .split 2 3 4]
           originalVars := varSet [1, 2] }

-- split-6 (`solver.ghci`): an equation over unbounded variables, Min (spec 1727)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨none, none⟩), (2, ⟨none, none⟩)])
      [.min (varLitMap [(1, 1)])]
      [.eq (varLitMap [(1, 1), (2, 1)]) 10, .leq (varLitMap [(2, 1)]) 20]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (3, ⟨varLitMap [(4, 1), (5, -1), (6, 1)], 10⟩)
                 , (7, ⟨varLitMap [(4, 0), (5, 1), (6, -1)], 10⟩)
                 , (9, ⟨varLitMap [(4, 0), (5, 0), (6, 0)], 0⟩) ]
               slackVars := [7]
               artificialVars := [8]
               objectiveVar := 9 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, -10), (2, 20)]) } ]
           transforms := [.split 1 5 6, .split 2 3 4]
           originalVars := varSet [1, 2] }

-- split-7 (`solver.ghci`): an unbounded variable against conflicting rows: infeasible (spec 1840)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨none, none⟩)])
      [.max (varLitMap [(1, 1)])]
      [.geq (varLitMap [(1, 1)]) 10, .leq (varLitMap [(1, 1)]) 5]
    == .ok
         { feasibleSystem := none
           objectiveResults := []
           transforms := [.split 1 2 3]
           originalVars := varSet [1] }

-- split-8 (`solver.ghci`): an unbounded variable constrained to zero (spec 1858)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨none, none⟩)])
      [.max (varLitMap [(1, 1)])]
      [.eq (varLitMap [(1, 1)]) 0]
    == .ok
         { feasibleSystem := some
             { dict := dict [(2, ⟨varLitMap [(3, 1)], 0⟩), (5, ⟨varLitMap [(3, 0)], 0⟩)]
               slackVars := []
               artificialVars := [4]
               objectiveVar := 5 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 0)]) } ]
           transforms := [.split 1 2 3]
           originalVars := varSet [1] }

-- split-9 (`solver.ghci`): variables without a domain are unbounded: three splits
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [])
      [.min (varLitMap [(1, 1), (2, 1), (3, 1)])]
      [ .geq (varLitMap [(1, 1)]) (-1)
      , .geq (varLitMap [(2, 1)]) (-2)
      , .geq (varLitMap [(3, 1)]) (-3)
      , .leq (varLitMap [(1, 1), (2, 1), (3, 1)]) 6 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (10, ⟨varLitMap [(8, 1), (9, -1)], 1⟩)
                 , (11, ⟨varLitMap [(6, 1), (7, -1)], 2⟩)
                 , (12, ⟨varLitMap [(4, 1), (5, -1)], 3⟩)
                 , (13, ⟨varLitMap [(4, -1), (5, 1), (6, -1), (7, 1), (8, -1), (9, 1)], 6⟩) ]
               slackVars := [13, 12, 11, 10]
               artificialVars := []
               objectiveVar := 14 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 1), (2, 1), (3, 1)])
                                   outcome := .optimal (varLitMap [(1, -1), (2, -2), (3, -3)]) } ]
           transforms := [.split 1 8 9, .split 2 6 7, .split 3 4 5]
           originalVars := varSet [1, 2, 3] }

/-! ## Fix -/

-- fix-1 (`solver.ghci`): a fixed variable is substituted out (spec 1390)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, some 10⟩), (2, ⟨some 1, some 1⟩)])
      [.max (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1), (2, 1)]) 5]
    == .ok
         { feasibleSystem := some
             { dict := dict [(3, ⟨varLitMap [(1, -1)], 10⟩), (4, ⟨varLitMap [(1, -1)], 4⟩)]
               slackVars := [4, 3]
               artificialVars := []
               objectiveVar := 5 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 4), (2, 1)]) } ]
           transforms := [.addUpperBound 1 10, .fix 2 1]
           originalVars := varSet [1, 2] }

-- fix-2 (`solver.ghci`): a fixed value contradicts a row: infeasible (spec 1404)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(2, ⟨some 7, some 7⟩)])
      [.max (varLitMap [(2, 1)])]
      [.leq (varLitMap [(2, 1)]) 5]
    == .ok
         { feasibleSystem := none
           objectiveResults := []
           transforms := [.fix 2 7]
           originalVars := varSet [2] }

-- fix-3 (`solver.ghci`): an objective that only mentions a fixed variable (spec 1412)
#guard
  twoPhaseSimplex 1000 (varDomainMap [(2, ⟨some 2, some 2⟩)]) [.max (varLitMap [(2, 1)])] []
    == .ok
         { feasibleSystem := some
             { dict := dict [], slackVars := [], artificialVars := [], objectiveVar := 3 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(2, 1)])
                                   outcome := .optimal (varLitMap [(2, 2)]) } ]
           transforms := [.fix 2 2]
           originalVars := varSet [2] }

-- fix-4 (`solver.ghci`): an objective that mixes a fixed and a free variable (spec 1418)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, some 1⟩), (2, ⟨some 2, some 2⟩)])
      [.max (varLitMap [(1, 2), (2, 3)])]
      [.leq (varLitMap [(1, 1)]) 1]
    == .ok
         { feasibleSystem := some
             { dict := dict [(3, ⟨varLitMap [(1, -1)], 1⟩)]
               slackVars := [3]
               artificialVars := []
               objectiveVar := 4 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 2), (2, 3)])
                                   outcome := .optimal (varLitMap [(1, 1), (2, 2)]) } ]
           transforms := [.addUpperBound 1 1, .fix 2 2]
           originalVars := varSet [1, 2] }

-- fix-5 (`solver.ghci`): a variable fixed at zero and one fixed at a negative fraction
#guard
  twoPhaseSimplex
      1000
      (varDomainMap
         [(1, ⟨some 0, some 0⟩), (2, ⟨some (-3 / 2), some (-3 / 2)⟩), (3, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, 1), (2, 1), (3, 1)])]
      [.geq (varLitMap [(1, 1), (2, 2), (3, 1)]) 1]
    == .ok
         { feasibleSystem := some
             { dict := dict [(3, ⟨varLitMap [(4, 1)], 4⟩), (6, ⟨varLitMap [(4, 0)], 0⟩)]
               slackVars := [4]
               artificialVars := [5]
               objectiveVar := 6 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 1), (2, 1), (3, 1)])
                                   outcome := .optimal (varLitMap [(1, 0), (2, -3 / 2), (3, 4)]) } ]
           transforms := [.fix 1 0, .fix 2 (-3 / 2)]
           originalVars := varSet [1, 2, 3] }

/-! ## AddUpperBound, and combinations of transforms -/

-- upper-1 (`solver.ghci`): a lower bound above the upper bound: infeasible (spec 1342)
#guard
  twoPhaseSimplex 1000 (varDomainMap [(1, ⟨some 10, some 5⟩)]) [.max (varLitMap [(1, 1)])] []
    == .ok
         { feasibleSystem := none
           objectiveResults := []
           transforms := [.shift 1 2 10, .addUpperBound 1 5]
           originalVars := varSet [1] }

-- upper-2 (`solver.ghci`): Max 2x1 - x2 over two ranges with negative lower bounds (spec 1360)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some (-2), some 5⟩), (2, ⟨some (-3), some 4⟩)])
      [.max (varLitMap [(1, 2), (2, -1)])]
      []
    == .ok
         { feasibleSystem := some
             { dict := dict [(5, ⟨varLitMap [(4, -1)], 7⟩), (6, ⟨varLitMap [(3, -1)], 7⟩)]
               slackVars := [6, 5]
               artificialVars := []
               objectiveVar := 7 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 2), (2, -1)])
                                   outcome := .optimal (varLitMap [(1, 5), (2, -3)]) } ]
           transforms := [.shift 1 4 (-2), .addUpperBound 1 5, .shift 2 3 (-3), .addUpperBound 2 4]
           originalVars := varSet [1, 2] }

-- upper-3 (`solver.ghci`): a non-negative variable and one with only an upper bound (spec 1372)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨none, some 10⟩)])
      [.max (varLitMap [(1, 1), (2, 1)])]
      [.leq (varLitMap [(1, 1), (2, 1)]) 20]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (5, ⟨varLitMap [(3, -1), (4, 1)], 10⟩)
                 , (6, ⟨varLitMap [(1, -1), (3, -1), (4, 1)], 20⟩) ]
               slackVars := [6, 5]
               artificialVars := []
               objectiveVar := 7 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1), (2, 1)])
                                   outcome := .optimal (varLitMap [(1, 20), (2, 0)]) } ]
           transforms := [.split 2 3 4, .addUpperBound 2 10]
           originalVars := varSet [1, 2] }

-- upper-4 (`solver.ghci`): only an upper bound, Min: unbounded (spec 2729)
#guard
  twoPhaseSimplex 1000 (varDomainMap [(1, ⟨none, some 10⟩)]) [.min (varLitMap [(1, 1)])] []
    == .ok
         { feasibleSystem := some
             { dict := dict [(4, ⟨varLitMap [(2, -1), (3, 1)], 10⟩)]
               slackVars := [4]
               artificialVars := []
               objectiveVar := 5 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 1)])
                                   outcome := .unbounded } ]
           transforms := [.split 1 2 3, .addUpperBound 1 10]
           originalVars := varSet [1] }

-- upper-5 (`solver.ghci`): two variables with only upper bounds (spec 2736)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨none, some 5⟩), (2, ⟨none, some 3⟩)])
      [.max (varLitMap [(1, 1), (2, 1)])]
      [.leq (varLitMap [(1, 1), (2, 1)]) 8]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (7, ⟨varLitMap [(5, -1), (6, 1)], 5⟩)
                 , (8, ⟨varLitMap [(3, -1), (4, 1)], 3⟩)
                 , (9, ⟨varLitMap [(3, -1), (4, 1), (5, -1), (6, 1)], 8⟩) ]
               slackVars := [9, 8, 7]
               artificialVars := []
               objectiveVar := 10 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1), (2, 1)])
                                   outcome := .optimal (varLitMap [(1, 5), (2, 3)]) } ]
           transforms := [.split 1 5 6, .addUpperBound 1 5, .split 2 3 4, .addUpperBound 2 3]
           originalVars := varSet [1, 2] }

-- upper-6 (`solver.ghci`): only an upper bound and a GEQ row, Min (spec 2748)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨none, some 5⟩)])
      [.min (varLitMap [(1, 1)])]
      [.geq (varLitMap [(1, 1)]) (-3)]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [(4, ⟨varLitMap [(2, -1), (3, 1)], 5⟩), (5, ⟨varLitMap [(2, 1), (3, -1)], 3⟩)]
               slackVars := [5, 4]
               artificialVars := []
               objectiveVar := 6 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, -3)]) } ]
           transforms := [.split 1 2 3, .addUpperBound 1 5]
           originalVars := varSet [1] }

-- upper-7 (`solver.ghci`): two fully negative ranges, Min (spec 2783)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some (-8), some (-1)⟩), (2, ⟨some (-6), some (-2)⟩)])
      [.min (varLitMap [(1, 1), (2, 1)])]
      []
    == .ok
         { feasibleSystem := some
             { dict := dict [(5, ⟨varLitMap [(4, -1)], 7⟩), (6, ⟨varLitMap [(3, -1)], 4⟩)]
               slackVars := [6, 5]
               artificialVars := []
               objectiveVar := 7 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 1), (2, 1)])
                                   outcome := .optimal (varLitMap [(1, -8), (2, -6)]) } ]
           transforms := [ .shift 1 4 (-8)
                         , .addUpperBound 1 (-1)
                         , .shift 2 3 (-6)
                         , .addUpperBound 2 (-2) ]
           originalVars := varSet [1, 2] }

-- upper-8 (`solver.ghci`): two fully negative ranges and a row (spec 2793)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some (-5), some (-1)⟩), (2, ⟨some (-5), some (-1)⟩)])
      [.max (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1), (2, 1)]) 0]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (5, ⟨varLitMap [(4, -1)], 4⟩)
                 , (6, ⟨varLitMap [(3, -1)], 4⟩)
                 , (7, ⟨varLitMap [(3, -1), (4, -1)], 10⟩) ]
               slackVars := [7, 6, 5]
               artificialVars := []
               objectiveVar := 8 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, -1), (2, -5)]) } ]
           transforms := [ .shift 1 4 (-5)
                         , .addUpperBound 1 (-1)
                         , .shift 2 3 (-5)
                         , .addUpperBound 2 (-1) ]
           originalVars := varSet [1, 2] }

-- mixed-1 (`solver.ghci`): a shift and a split (spec 1267)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some (-2), none⟩), (2, ⟨none, none⟩)])
      [.max (varLitMap [(1, 1), (2, 1)])]
      [.leq (varLitMap [(1, 1), (2, 1)]) 5, .geq (varLitMap [(2, 1)]) (-3)]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (6, ⟨varLitMap [(3, -1), (4, 1), (5, -1)], 7⟩)
                 , (7, ⟨varLitMap [(3, 1), (4, -1)], 3⟩) ]
               slackVars := [7, 6]
               artificialVars := []
               objectiveVar := 8 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1), (2, 1)])
                                   outcome := .optimal (varLitMap [(1, -2), (2, 7)]) } ]
           transforms := [.shift 1 5 (-2), .split 2 3 4]
           originalVars := varSet [1, 2] }

-- mixed-2 (`solver.ghci`): non-negative, shifted and split variables, Max (spec 1743)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some (-5), none⟩), (3, ⟨none, none⟩)])
      [.max (varLitMap [(1, 1), (2, 1), (3, 1)])]
      [ .leq (varLitMap [(1, 1), (2, 1), (3, 1)]) 20
      , .leq (varLitMap [(1, 1)]) 10
      , .leq (varLitMap [(2, 1)]) 8
      , .leq (varLitMap [(3, 1)]) 15
      , .geq (varLitMap [(3, 1)]) (-10) ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (7, ⟨varLitMap [(1, -1), (4, -1), (5, 1), (6, -1)], 25⟩)
                 , (8, ⟨varLitMap [(1, -1)], 10⟩)
                 , (9, ⟨varLitMap [(6, -1)], 13⟩)
                 , (10, ⟨varLitMap [(4, -1), (5, 1)], 15⟩)
                 , (11, ⟨varLitMap [(4, 1), (5, -1)], 10⟩) ]
               slackVars := [11, 10, 9, 8, 7]
               artificialVars := []
               objectiveVar := 12 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1), (2, 1), (3, 1)])
                                   outcome := .optimal (varLitMap [(1, 10), (2, -5), (3, 15)]) } ]
           transforms := [.shift 2 6 (-5), .split 3 4 5]
           originalVars := varSet [1, 2, 3] }

-- mixed-3 (`solver.ghci`): non-negative, shifted and split variables, Min (spec 1764)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some (-5), none⟩), (3, ⟨none, none⟩)])
      [.min (varLitMap [(1, 1), (2, 1), (3, 1)])]
      [ .geq (varLitMap [(1, 1), (2, 1), (3, 1)]) (-10)
      , .leq (varLitMap [(1, 1)]) 10
      , .leq (varLitMap [(2, 1)]) 8
      , .leq (varLitMap [(3, 1)]) 15
      , .geq (varLitMap [(3, 1)]) (-20) ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (7, ⟨varLitMap [(1, 1), (4, 1), (5, -1), (6, 1)], 5⟩)
                 , (8, ⟨varLitMap [(1, -1)], 10⟩)
                 , (9, ⟨varLitMap [(6, -1)], 13⟩)
                 , (10, ⟨varLitMap [(4, -1), (5, 1)], 15⟩)
                 , (11, ⟨varLitMap [(4, 1), (5, -1)], 20⟩) ]
               slackVars := [11, 10, 9, 8, 7]
               artificialVars := []
               objectiveVar := 12 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 1), (2, 1), (3, 1)])
                                   outcome := .optimal (varLitMap [(2, -5), (3, -5)]) } ]
           transforms := [.shift 2 6 (-5), .split 3 4 5]
           originalVars := varSet [1, 2, 3] }

-- mixed-4 (`solver.ghci`): a positive and a negative lower bound, Min (spec 1810)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 2, none⟩), (2, ⟨some (-3), none⟩)])
      [.min (varLitMap [(1, 2), (2, 3)])]
      [ .geq (varLitMap [(1, 1), (2, 1)]) 0
      , .leq (varLitMap [(1, 1)]) 10
      , .leq (varLitMap [(2, 1)]) 10 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (3, ⟨varLitMap [(4, -1), (5, 1)], 1⟩)
                 , (6, ⟨varLitMap [(4, -1)], 8⟩)
                 , (7, ⟨varLitMap [(4, 1), (5, -1)], 12⟩)
                 , (9, ⟨varLitMap [(4, 0), (5, 0)], 0⟩) ]
               slackVars := [7, 6, 5]
               artificialVars := [8]
               objectiveVar := 9 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 2), (2, 3)])
                                   outcome := .optimal (varLitMap [(1, 3), (2, -3)]) } ]
           transforms := [.shift 1 4 2, .shift 2 3 (-3)]
           originalVars := varSet [1, 2] }

-- mixed-5 (`solver.ghci`): positive lower bounds are shifted, two objectives (spec 2420)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap
         [(1, ⟨some (3 / 10), some (1 / 2)⟩), (2, ⟨some 1, some 2⟩), (3, ⟨some 1, some 2⟩)])
      [.min (varLitMap [(1, 1)]), .max (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1), (2, 1), (3, -1)]) 1]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (7, ⟨varLitMap [(6, -1)], 1 / 5⟩)
                 , (8, ⟨varLitMap [(5, -1)], 1⟩)
                 , (9, ⟨varLitMap [(4, -1)], 1⟩)
                 , (10, ⟨varLitMap [(4, 1), (5, -1), (6, -1)], 7 / 10⟩) ]
               slackVars := [10, 9, 8, 7]
               artificialVars := []
               objectiveVar := 11 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 3 / 10), (2, 1), (3, 1)]) }
                               , { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 1 / 2), (2, 1), (3, 1)]) } ]
           transforms := [ .shift 1 6 (3 / 10)
                         , .addUpperBound 1 (1 / 2)
                         , .shift 2 5 1
                         , .addUpperBound 2 2
                         , .shift 3 4 1
                         , .addUpperBound 3 2 ]
           originalVars := varSet [1, 2, 3] }

-- mixed-6 (`solver.ghci`): every transform at once: fix, shift, split, upper bound, non-negative
#guard
  twoPhaseSimplex
      1000
      (varDomainMap
         [ (1, ⟨some 2, some 2⟩)
         , (2, ⟨some (-1), some 4⟩)
         , (3, ⟨none, some 6⟩)
         , (4, ⟨some 0, none⟩)
         , (5, ⟨some (1 / 2), none⟩) ])
      [ .max (varLitMap [(1, 1), (2, 1), (3, 1), (4, 1), (5, -1), (6, 1)])
      , .min (varLitMap [(2, 1), (3, -2), (6, 3)]) ]
      [ .leq (varLitMap [(1, 1), (2, 1), (3, 1), (4, 1)]) 12
      , .geq (varLitMap [(3, 1), (5, 1)]) (-2)
      , .eq (varLitMap [(4, 1), (6, 1)]) 3
      , .geq (varLitMap [(6, 1)]) (-1)
      , .leq (varLitMap [(5, 2), (6, -1)]) 9 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (4, ⟨varLitMap [(7, -1), (8, 1)], 3⟩)
                 , (13, ⟨varLitMap [(12, -1)], 5⟩)
                 , (14, ⟨varLitMap [(10, -1), (11, 1)], 6⟩)
                 , (15, ⟨varLitMap [(7, 1), (8, -1), (10, -1), (11, 1), (12, -1)], 8⟩)
                 , (16, ⟨varLitMap [(9, 1), (10, 1), (11, -1)], 5 / 2⟩)
                 , (17, ⟨varLitMap [(7, 1), (8, -1)], 1⟩)
                 , (18, ⟨varLitMap [(7, 1), (8, -1), (9, -2)], 8⟩)
                 , (20, ⟨varLitMap [(7, 0), (8, 0)], 0⟩) ]
               slackVars := [18, 17, 16, 15, 14, 13]
               artificialVars := [19]
               objectiveVar := 20 }
           objectiveResults := [ { objectiveFunction := .max
                                     (varLitMap [(1, 1), (2, 1), (3, 1), (4, 1), (5, -1), (6, 1)])
                                   outcome := .optimal
                                     (varLitMap [(1, 2), (2, 4), (3, 6), (5, 1 / 2), (6, 3)]) }
                               , { objectiveFunction := .min (varLitMap [(2, 1), (3, -2), (6, 3)])
                                   outcome := .optimal
                                     (varLitMap
                                        [(1, 2), (2, -1), (3, 6), (4, 4), (5, 1 / 2), (6, -1)]) } ]
           transforms := [ .fix 1 2
                         , .shift 2 12 (-1)
                         , .addUpperBound 2 4
                         , .split 3 10 11
                         , .addUpperBound 3 6
                         , .shift 5 9 (1 / 2)
                         , .split 6 7 8 ]
           originalVars := varSet [1, 2, 3, 4, 5, 6] }

/-! ## Multiple objectives -/

-- objectives-1 (`solver.ghci`): two objectives over one feasible region (spec 2885)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1)]), .max (varLitMap [(2, 1)])]
      [ .leq (varLitMap [(1, 1), (2, 1)]) 10
      , .leq (varLitMap [(1, 1)]) 6
      , .leq (varLitMap [(2, 1)]) 8 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (3, ⟨varLitMap [(1, -1), (2, -1)], 10⟩)
                 , (4, ⟨varLitMap [(1, -1)], 6⟩)
                 , (5, ⟨varLitMap [(2, -1)], 8⟩) ]
               slackVars := [5, 4, 3]
               artificialVars := []
               objectiveVar := 6 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 6)]) }
                               , { objectiveFunction := .max (varLitMap [(2, 1)])
                                   outcome := .optimal (varLitMap [(2, 8)]) } ]
           transforms := []
           originalVars := varSet [1, 2] }

-- objectives-2 (`solver.ghci`): an empty objective list (spec 2907)
#guard
  twoPhaseSimplex 1000 (varDomainMap [(1, ⟨some 0, none⟩)]) [] [.leq (varLitMap [(1, 1)]) 10]
    == .ok
         { feasibleSystem := some
             { dict := dict [(2, ⟨varLitMap [(1, -1)], 10⟩)]
               slackVars := [2]
               artificialVars := []
               objectiveVar := 3 }
           objectiveResults := []
           transforms := []
           originalVars := varSet [1] }

-- objectives-3 (`solver.ghci`): an infeasible system with two objectives (spec 2912)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1)]), .min (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1)]) 5, .geq (varLitMap [(1, 1)]) 10]
    == .ok
         { feasibleSystem := none
           objectiveResults := []
           transforms := []
           originalVars := varSet [1] }

-- objectives-4 (`solver.ghci`): Max and Min of one function (spec 2924)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1)]), .min (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1)]) 10]
    == .ok
         { feasibleSystem := some
             { dict := dict [(2, ⟨varLitMap [(1, -1)], 10⟩)]
               slackVars := [2]
               artificialVars := []
               objectiveVar := 3 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 10)]) }
                               , { objectiveFunction := .min (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap []) } ]
           transforms := []
           originalVars := varSet [1] }

-- objectives-5 (`solver.ghci`): an unbounded objective among others (spec 2945)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1)]), .min (varLitMap [(1, 1)])]
      []
    == .ok
         { feasibleSystem := some
             { dict := dict [], slackVars := [], artificialVars := [], objectiveVar := 2 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .unbounded }
                               , { objectiveFunction := .min (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap []) } ]
           transforms := []
           originalVars := varSet [1] }

/-! ## Reserved ids and objective-only variables -/

-- reserved-1a (`solver.ghci`): the objective's variables are reserved, so phase two is unbounded (spec 2974): phase one
#guard
  findFeasibleSolutionReserving 1000 (varSet [1, 2]) [.leq (varLitMap [(1, 1)]) 1]
    == .ok
         (some
            { dict := dict [(3, ⟨varLitMap [(1, -1)], 1⟩)]
              slackVars := [3]
              artificialVars := []
              objectiveVar := 4 })

-- reserved-1b (`solver.ghci`): the objective's variables are reserved, so phase two is unbounded (spec 2974): phase two
#guard
  optimizeFeasibleSystem
      1000
      (.max (varLitMap [(1, 1), (2, 1)]))
      { dict := dict [(3, ⟨varLitMap [(1, -1)], 1⟩)]
        slackVars := [3]
        artificialVars := []
        objectiveVar := 4 }
    == .ok .unbounded

-- reserved-2a (`solver.ghci`): without the reservation the slack variable takes the objective's id (phase two then rejects the objective: error-optimize-1 of errors.ghci): phase one
#guard
  findFeasibleSolution 1000 [.leq (varLitMap [(1, 1)]) 1]
    == .ok
         (some
            { dict := dict [(2, ⟨varLitMap [(1, -1)], 1⟩)]
              slackVars := [2]
              artificialVars := []
              objectiveVar := 3 })

-- reserved-7a (`solver.ghci`): an objective variable that is in no constraint and is none of the allocated ids is a free non-negative column: phase one
#guard
  findFeasibleSolution 1000 [.leq (varLitMap [(1, 1)]) 5]
    == .ok
         (some
            { dict := dict [(2, ⟨varLitMap [(1, -1)], 5⟩)]
              slackVars := [2]
              artificialVars := []
              objectiveVar := 3 })

-- reserved-7b (`solver.ghci`): an objective variable that is in no constraint and is none of the allocated ids is a free non-negative column: phase two
#guard
  optimizeFeasibleSystem
      1000
      (.max (varLitMap [(7, 1)]))
      { dict := dict [(2, ⟨varLitMap [(1, -1)], 5⟩)]
        slackVars := [2]
        artificialVars := []
        objectiveVar := 3 }
    == .ok .unbounded

-- reserved-7c (`solver.ghci`): an objective variable that is in no constraint and is none of the allocated ids is a free non-negative column: phase two
#guard
  optimizeFeasibleSystem
      1000
      (.min (varLitMap [(7, 1)]))
      { dict := dict [(2, ⟨varLitMap [(1, -1)], 5⟩)]
        slackVars := [2]
        artificialVars := []
        objectiveVar := 3 }
    == .ok (.optimal (varLitMap []))

-- reserved-7d (`solver.ghci`): an objective variable that is in no constraint and is none of the allocated ids is a free non-negative column: phase two
#guard
  optimizeFeasibleSystem
      1000
      (.max (varLitMap [(1, 1), (7, -1)]))
      { dict := dict [(2, ⟨varLitMap [(1, -1)], 5⟩)]
        slackVars := [2]
        artificialVars := []
        objectiveVar := 3 }
    == .ok (.optimal (varLitMap [(1, 5)]))

-- reserved-8a (`solver.ghci`): the same with artificial variables: phase one
#guard
  findFeasibleSolution 1000 [.geq (varLitMap [(1, 1)]) 1, .leq (varLitMap [(1, 1)]) 5]
    == .ok
         (some
            { dict := dict
                [ (1, ⟨varLitMap [(2, 1)], 1⟩)
                , (3, ⟨varLitMap [(2, -1)], 4⟩)
                , (5, ⟨varLitMap [(2, 0)], 0⟩) ]
              slackVars := [3, 2]
              artificialVars := [4]
              objectiveVar := 5 })

-- reserved-8b (`solver.ghci`): the same with artificial variables: phase two
#guard
  optimizeFeasibleSystem
      1000
      (.max (varLitMap [(1, 1), (7, -1)]))
      { dict := dict
          [ (1, ⟨varLitMap [(2, 1)], 1⟩)
          , (3, ⟨varLitMap [(2, -1)], 4⟩)
          , (5, ⟨varLitMap [(2, 0)], 0⟩) ]
        slackVars := [3, 2]
        artificialVars := [4]
        objectiveVar := 5 }
    == .ok (.optimal (varLitMap [(1, 5)]))

-- reserved-8c (`solver.ghci`): the same with artificial variables: phase two
#guard
  optimizeFeasibleSystem
      1000
      (.min (varLitMap [(1, 1), (7, 1)]))
      { dict := dict
          [ (1, ⟨varLitMap [(2, 1)], 1⟩)
          , (3, ⟨varLitMap [(2, -1)], 4⟩)
          , (5, ⟨varLitMap [(2, 0)], 0⟩) ]
        slackVars := [3, 2]
        artificialVars := [4]
        objectiveVar := 5 }
    == .ok (.optimal (varLitMap [(1, 1)]))

-- reserved-9a (`solver.ghci`): a key with coefficient 0 on the slack variable's id or on the objective variable's id is accepted: phase one
#guard
  findFeasibleSolution 1000 [.leq (varLitMap [(1, 1)]) 5]
    == .ok
         (some
            { dict := dict [(2, ⟨varLitMap [(1, -1)], 5⟩)]
              slackVars := [2]
              artificialVars := []
              objectiveVar := 3 })

-- reserved-9b (`solver.ghci`): a key with coefficient 0 on the slack variable's id or on the objective variable's id is accepted: phase two
#guard
  optimizeFeasibleSystem
      1000
      (.max (varLitMap [(1, 1), (2, 0)]))
      { dict := dict [(2, ⟨varLitMap [(1, -1)], 5⟩)]
        slackVars := [2]
        artificialVars := []
        objectiveVar := 3 }
    == .ok (.optimal (varLitMap [(1, 5)]))

-- reserved-9c (`solver.ghci`): a key with coefficient 0 on the slack variable's id or on the objective variable's id is accepted: phase two
#guard
  optimizeFeasibleSystem
      1000
      (.min (varLitMap [(1, -1), (3, 0)]))
      { dict := dict [(2, ⟨varLitMap [(1, -1)], 5⟩)]
        slackVars := [2]
        artificialVars := []
        objectiveVar := 3 }
    == .ok (.optimal (varLitMap [(1, 5)]))

-- reserved-10a (`solver.ghci`): keys with coefficient 0 on every kind of allocated id, with artificial variables: phase one
#guard
  findFeasibleSolution 1000 [.geq (varLitMap [(1, 1)]) 1, .leq (varLitMap [(1, 1)]) 5]
    == .ok
         (some
            { dict := dict
                [ (1, ⟨varLitMap [(2, 1)], 1⟩)
                , (3, ⟨varLitMap [(2, -1)], 4⟩)
                , (5, ⟨varLitMap [(2, 0)], 0⟩) ]
              slackVars := [3, 2]
              artificialVars := [4]
              objectiveVar := 5 })

-- reserved-10b (`solver.ghci`): keys with coefficient 0 on every kind of allocated id, with artificial variables: phase two
#guard
  optimizeFeasibleSystem
      1000
      (.min (varLitMap [(1, 1), (2, 0), (3, 0), (4, 0), (5, 0)]))
      { dict := dict
          [ (1, ⟨varLitMap [(2, 1)], 1⟩)
          , (3, ⟨varLitMap [(2, -1)], 4⟩)
          , (5, ⟨varLitMap [(2, 0)], 0⟩) ]
        slackVars := [3, 2]
        artificialVars := [4]
        objectiveVar := 5 }
    == .ok (.optimal (varLitMap [(1, 1)]))

-- reserved-10c (`solver.ghci`): keys with coefficient 0 on every kind of allocated id, with artificial variables: phase two
#guard
  optimizeFeasibleSystem
      1000
      (.max (varLitMap [(1, 1), (4, 0)]))
      { dict := dict
          [ (1, ⟨varLitMap [(2, 1)], 1⟩)
          , (3, ⟨varLitMap [(2, -1)], 4⟩)
          , (5, ⟨varLitMap [(2, 0)], 0⟩) ]
        slackVars := [3, 2]
        artificialVars := [4]
        objectiveVar := 5 }
    == .ok (.optimal (varLitMap [(1, 5)]))

-- reserved-3 (`solver.ghci`): an unbounded objective over an objective-only variable (spec 3047)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1), (2, 1)])]
      [.leq (varLitMap [(1, 1)]) 1]
    == .ok
         { feasibleSystem := some
             { dict := dict [(3, ⟨varLitMap [(1, -1)], 1⟩)]
               slackVars := [3]
               artificialVars := []
               objectiveVar := 4 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1), (2, 1)])
                                   outcome := .unbounded } ]
           transforms := []
           originalVars := varSet [1, 2] }

-- reserved-4 (`solver.ghci`): a variable that only appears in a later objective (spec 3060)
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1)]), .max (varLitMap [(1, 1), (2, 1)])]
      [.leq (varLitMap [(1, 1)]) 1]
    == .ok
         { feasibleSystem := some
             { dict := dict [(3, ⟨varLitMap [(1, -1)], 1⟩)]
               slackVars := [3]
               artificialVars := []
               objectiveVar := 4 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 1)]) }
                               , { objectiveFunction := .max (varLitMap [(1, 1), (2, 1)])
                                   outcome := .unbounded } ]
           transforms := []
           originalVars := varSet [1, 2] }

-- reserved-5a (`solver.ghci`): slack ids are allocated above the reserved ids (spec 3071): phase one
#guard
  findFeasibleSolutionReserving 1000 (varSet [5]) [.leq (varLitMap [(1, 1)]) 1]
    == .ok
         (some
            { dict := dict [(6, ⟨varLitMap [(1, -1)], 1⟩)]
              slackVars := [6]
              artificialVars := []
              objectiveVar := 7 })

-- reserved-6a (`solver.ghci`): slack and artificial ids above a reserved set with a gap: phase one
#guard
  findFeasibleSolutionReserving
      1000
      (varSet [2, 9])
      [ .geq (varLitMap [(1, 1), (4, 1)]) 2
      , .leq (varLitMap [(1, 1)]) 5
      , .eq (varLitMap [(4, 1), (6, 1)]) 3 ]
    == .ok
         (some
            { dict := dict
                [ (4, ⟨varLitMap [(1, -1), (10, 1)], 2⟩)
                , (6, ⟨varLitMap [(1, 1), (10, -1)], 1⟩)
                , (11, ⟨varLitMap [(1, -1), (10, 0)], 5⟩)
                , (14, ⟨varLitMap [(1, 0), (10, 0)], 0⟩) ]
              slackVars := [11, 10]
              artificialVars := [12, 13]
              objectiveVar := 14 })

-- reserved-6b (`solver.ghci`): slack and artificial ids above a reserved set with a gap: phase two
#guard
  optimizeFeasibleSystem
      1000
      (.max (varLitMap [(1, 1), (9, -1)]))
      { dict := dict
          [ (4, ⟨varLitMap [(1, -1), (10, 1)], 2⟩)
          , (6, ⟨varLitMap [(1, 1), (10, -1)], 1⟩)
          , (11, ⟨varLitMap [(1, -1), (10, 0)], 5⟩)
          , (14, ⟨varLitMap [(1, 0), (10, 0)], 0⟩) ]
        slackVars := [11, 10]
        artificialVars := [12, 13]
        objectiveVar := 14 }
    == .ok (.optimal (varLitMap [(1, 5), (6, 3)]))

/-! ## Artificial variable construction -/

-- construction-1a (`solver.ghci`): one artificial variable for a GEQ row (spec 2435): phase one
#guard
  findFeasibleSolution 1000 [.geq (varLitMap [(1, 1)]) 2]
    == .ok
         (some
            { dict := dict [(1, ⟨varLitMap [(2, 1)], 2⟩), (4, ⟨varLitMap [(2, 0)], 0⟩)]
              slackVars := [2]
              artificialVars := [3]
              objectiveVar := 4 })

-- construction-2a (`solver.ghci`): no artificial variable for a LEQ row (spec 2441): phase one
#guard
  findFeasibleSolution 1000 [.leq (varLitMap [(1, 1)]) 2]
    == .ok
         (some
            { dict := dict [(2, ⟨varLitMap [(1, -1)], 2⟩)]
              slackVars := [2]
              artificialVars := []
              objectiveVar := 3 })

-- construction-3a (`solver.ghci`): one artificial variable for an EQ row (spec 2447): phase one
#guard
  findFeasibleSolution 1000 [.eq (varLitMap [(1, 1)]) 2]
    == .ok
         (some
            { dict := dict [(1, ⟨varLitMap [], 2⟩), (3, ⟨varLitMap [], 0⟩)]
              slackVars := []
              artificialVars := [2]
              objectiveVar := 3 })

-- construction-4a (`solver.ghci`): a LEQ row with a negative right-hand side needs an artificial variable: phase one
#guard
  findFeasibleSolution
      1000
      [.leq (varLitMap [(1, -1)]) (-2), .geq (varLitMap [(1, 1)]) 0, .eq (varLitMap [(1, 1)]) (-1)]
    == .ok none

-- construction-5a (`solver.ghci`): an infeasible system: phase one ends below zero: phase one
#guard
  findFeasibleSolution 1000 [.geq (varLitMap [(1, 1)]) 3, .leq (varLitMap [(1, 1)]) 2]
    == .ok none

/-! ## Functions the Haskell module does not export -/

-- internal-1 (`solver.ghci`): simplexPivot: an optimal dictionary is returned as it is
#guard
  simplexPivot 1000 3 (dict [(2, ⟨varLitMap [(1, -1)], 1⟩), (3, ⟨varLitMap [(1, -1)], 0⟩)])
    == .ok (some (dict [(2, ⟨varLitMap [(1, -1)], 1⟩), (3, ⟨varLitMap [(1, -1)], 0⟩)]))

-- internal-2 (`solver.ghci`): simplexPivot: one pivot
#guard
  simplexPivot 1000 3 (dict [(2, ⟨varLitMap [(1, -1)], 1⟩), (3, ⟨varLitMap [(1, 1)], 0⟩)])
    == .ok (some (dict [(1, ⟨varLitMap [(2, -1)], 1⟩), (3, ⟨varLitMap [(2, -1)], 1⟩)]))

-- internal-3 (`solver.ghci`): simplexPivot: no row limits the entering variable, so unbounded
#guard
  simplexPivot 1000 3 (dict [(2, ⟨varLitMap [(1, 1)], 1⟩), (3, ⟨varLitMap [(1, 1)], 0⟩)])
    == .ok none

-- internal-4 (`solver.ghci`): simplexPivot: ties in the ratio test go to the least basic variable
#guard
  simplexPivot
      1000
      9
      (dict
         [ (4, ⟨varLitMap [(1, -1), (2, -1)], 2⟩)
         , (5, ⟨varLitMap [(1, -3)], 6⟩)
         , (6, ⟨varLitMap [(1, -2), (2, 1)], 4⟩)
         , (9, ⟨varLitMap [(1, 1), (2, 1)], 0⟩) ])
    == .ok
         (some
            (dict
               [ (1, ⟨varLitMap [(2, -1), (4, -1)], 2⟩)
               , (5, ⟨varLitMap [(2, 3), (4, 3)], 0⟩)
               , (6, ⟨varLitMap [(2, 3), (4, 2)], 0⟩)
               , (9, ⟨varLitMap [(2, 0), (4, -1)], 2⟩) ]))

-- internal-5 (`solver.ghci`): runPhaseOne with a reserved set
#guard
  runPhaseOne 1000 (varSet [3]) [.geq (varLitMap [(1, 1), (2, 1)]) 2, .leq (varLitMap [(1, 1)]) 5]
    == .ok
         (some
            { dict := dict
                [ (1, ⟨varLitMap [(2, -1), (4, 1)], 2⟩)
                , (5, ⟨varLitMap [(2, 1), (4, -1)], 3⟩)
                , (7, ⟨varLitMap [(2, 0), (4, 0)], 0⟩) ]
              slackVars := [5, 4]
              artificialVars := [6]
              objectiveVar := 7 })

-- internal-6 (`solver.ghci`): optimizeAllObjectives unapplies the transforms for each objective
#guard
  optimizeAllObjectives
      1000
      (varSet [1])
      [.shift 1 2 (-5)]
      { dict := dict [(3, ⟨varLitMap [(2, -1)], 15⟩)]
        slackVars := [3]
        artificialVars := []
        objectiveVar := 4 }
      [ (.max (varLitMap [(1, 1)]), .max (varLitMap [(2, 1)]))
      , (.min (varLitMap [(1, 1)]), .min (varLitMap [(2, 1)])) ]
    == .ok
         [ { objectiveFunction := .max (varLitMap [(1, 1)])
             outcome := .optimal (varLitMap [(1, 10)]) }
         , { objectiveFunction := .min (varLitMap [(1, 1)])
             outcome := .optimal (varLitMap [(1, -5)]) } ]

/-! ## pivot -/

-- pivot-1 (`functions.ghci`): the leaving row is solved for the entering variable and substituted into the rest (spec 2470)
#guard
  pivot
      6
      1
      (dict
         [ (4, ⟨varLitMap [(1, -1), (2, -1), (3, 1)], 2⟩)
         , (5, ⟨varLitMap [(1, 1), (2, -2)], 5⟩)
         , (6, ⟨varLitMap [(1, -1), (3, 2)], 4⟩)
         , (7, ⟨varLitMap [(1, 3), (2, 4), (3, -1)], 2⟩) ])
    == .ok
         (dict
            [ (1, ⟨varLitMap [(3, 2), (6, -1)], 4⟩)
            , (4, ⟨varLitMap [(2, -1), (3, -1), (6, 1)], -2⟩)
            , (5, ⟨varLitMap [(2, -2), (3, 2), (6, -1)], 9⟩)
            , (7, ⟨varLitMap [(2, 4), (3, 5), (6, -3)], 14⟩) ])

-- pivot-2 (`functions.ghci`): a fractional pivot coefficient, and a row that does not mention the entering variable
#guard
  pivot
      4
      3
      (dict
         [ (4, ⟨varLitMap [(1, -1), (2, -1), (3, -3 / 4)], 2⟩)
         , (5, ⟨varLitMap [(1, 1), (2, -2)], 5⟩)
         , (6, ⟨varLitMap [(1, -1), (3, 2)], 4⟩)
         , (7, ⟨varLitMap [(1, 3), (2, 4), (3, -1)], 2⟩)
         , (8, ⟨varLitMap [(1, 2 / 3), (2, -5)], 1 / 7⟩) ])
    == .ok
         (dict
            [ (3, ⟨varLitMap [(1, -4 / 3), (2, -4 / 3), (4, -4 / 3)], 8 / 3⟩)
            , (5, ⟨varLitMap [(1, 1), (2, -2)], 5⟩)
            , (6, ⟨varLitMap [(1, -11 / 3), (2, -8 / 3), (4, -8 / 3)], 28 / 3⟩)
            , (7, ⟨varLitMap [(1, 13 / 3), (2, 16 / 3), (4, 4 / 3)], -2 / 3⟩)
            , (8, ⟨varLitMap [(1, 2 / 3), (2, -5)], 1 / 7⟩) ])

-- pivot-3 (`functions.ghci`): an explicit zero coefficient on the entering variable in another row stays a key
#guard
  pivot
      5
      2
      (dict
         [ (4, ⟨varLitMap [(1, -1), (2, -1), (3, 1)], 2⟩)
         , (5, ⟨varLitMap [(1, 1), (2, -2)], 5⟩)
         , (6, ⟨varLitMap [(1, -1), (2, 0), (3, 2)], 4⟩)
         , (7, ⟨varLitMap [(1, 3), (2, 4), (3, -1)], 2⟩) ])
    == .ok
         (dict
            [ (2, ⟨varLitMap [(1, 1 / 2), (5, -1 / 2)], 5 / 2⟩)
            , (4, ⟨varLitMap [(1, -3 / 2), (3, 1), (5, 1 / 2)], -1 / 2⟩)
            , (6, ⟨varLitMap [(1, -1), (3, 2), (5, 0)], 4⟩)
            , (7, ⟨varLitMap [(1, 5), (3, -1), (5, -2)], 12⟩) ])

-- pivot-4 (`functions.ghci`): terms that cancel leave an explicit zero
#guard
  pivot 4 1 (dict [(4, ⟨varLitMap [(1, -1), (2, 1)], 2⟩), (5, ⟨varLitMap [(1, 1), (2, 1)], 3⟩)])
    == .ok (dict [(1, ⟨varLitMap [(2, 1), (4, -1)], 2⟩), (5, ⟨varLitMap [(2, 2), (4, -1)], 5⟩)])

/-! ## collectAllVars and computeObjective -/

-- collect-1 (`functions.ghci`): variables of mixed constraints (spec 1911)
#guard
  collectAllVars
      [.max (varLitMap [(1, 1)])]
      [.leq (varLitMap [(2, 1)]) 10, .geq (varLitMap [(3, 1)]) 5, .eq (varLitMap [(4, 1)]) 7]
    == varSet [1, 2, 3, 4]

-- collect-2 (`functions.ghci`): an empty objective (spec 1920)
#guard collectAllVars [.max (varLitMap [])] [.leq (varLitMap [(1, 1)]) 10] == varSet [1]

-- collect-3 (`functions.ghci`): variables in several places are collected once (spec 1930)
#guard
  collectAllVars
      [.max (varLitMap [(1, 1), (2, 2)])]
      [.leq (varLitMap [(1, 3), (3, 4)]) 10, .geq (varLitMap [(2, 5), (3, 6)]) 5]
    == varSet [1, 2, 3]

-- collect-4 (`functions.ghci`): a zero coefficient still counts, and several objectives
#guard
  collectAllVars
      [.min (varLitMap [(9, 0)]), .max (varLitMap [(4, 1)])]
      [.eq (varLitMap [(2, 1), (7, 0)]) 0]
    == varSet [2, 4, 7, 9]

-- collect-5 (`functions.ghci`): nothing to collect
#guard collectAllVars [] [] == varSet []

-- objective-value-1 (`functions.ghci`): a variable without a value counts as zero
#guard
  computeObjective
      (.max (varLitMap [(1, 2), (2, -3), (3, 1 / 2)]))
      (varLitMap [(1, 4), (3, 6), (5, 100)])
    == 11

-- objective-value-2 (`functions.ghci`): the direction of the objective does not matter
#guard
  computeObjective (.min (varLitMap [(1, -2 / 3), (2, 5)])) (varLitMap [(1, 9 / 4), (2, -1 / 10)])
    == -2

-- objective-value-3 (`functions.ghci`): the empty objective
#guard computeObjective (.max (varLitMap [])) (varLitMap [(1, 4)]) == 0

/-! ## getTransform and generateTransform -/

-- get-transform-1 (`functions.ghci`): non-negative (spec 1940)
#guard getTransform 10 1 ⟨some 0, none⟩ == ([], 0)

-- get-transform-2 (`functions.ghci`): a positive lower bound (spec 1946)
#guard getTransform 10 1 ⟨some 5, none⟩ == ([.shift 1 10 5], 1)

-- get-transform-3 (`functions.ghci`): a fractional positive lower bound (spec 1949)
#guard getTransform 10 1 ⟨some (3 / 2), none⟩ == ([.shift 1 10 (3 / 2)], 1)

-- get-transform-4 (`functions.ghci`): a negative lower bound (spec 1952)
#guard getTransform 10 1 ⟨some (-5), none⟩ == ([.shift 1 10 (-5)], 1)

-- get-transform-5 (`functions.ghci`): a fractional negative lower bound (spec 1955)
#guard getTransform 10 1 ⟨some (-7 / 3), none⟩ == ([.shift 1 10 (-7 / 3)], 1)

-- get-transform-6 (`functions.ghci`): unbounded (spec 1958)
#guard getTransform 10 1 ⟨none, none⟩ == ([.split 1 10 11], 2)

-- get-transform-7 (`functions.ghci`): an upper bound only (spec 1961)
#guard getTransform 10 1 ⟨none, some 5⟩ == ([.split 1 10 11, .addUpperBound 1 5], 2)

-- get-transform-8 (`functions.ghci`): a bounded range (spec 1964)
#guard getTransform 10 1 ⟨some 2, some 10⟩ == ([.shift 1 10 2, .addUpperBound 1 10], 1)

-- get-transform-9 (`functions.ghci`): a bounded range with a negative lower bound (spec 1967)
#guard getTransform 10 1 ⟨some (-5), some 10⟩ == ([.shift 1 10 (-5), .addUpperBound 1 10], 1)

-- get-transform-10 (`functions.ghci`): coincident bounds (spec 1970)
#guard getTransform 10 1 ⟨some 3, some 3⟩ == ([.fix 1 3], 0)

-- get-transform-11 (`functions.ghci`): fixed at zero (spec 1973)
#guard getTransform 10 1 ⟨some 0, some 0⟩ == ([.fix 1 0], 0)

-- get-transform-12 (`functions.ghci`): a fractional coincident bound (spec 1976)
#guard getTransform 10 1 ⟨some (3 / 2), some (3 / 2)⟩ == ([.fix 1 (3 / 2)], 0)

-- get-transform-13 (`functions.ghci`): a negative coincident bound (spec 1979)
#guard getTransform 10 1 ⟨some (-5), some (-5)⟩ == ([.fix 1 (-5)], 0)

-- get-transform-14 (`functions.ghci`): a range from zero keeps only the upper bound
#guard getTransform 10 1 ⟨some 0, some 7⟩ == ([.addUpperBound 1 7], 0)

-- get-transform-15 (`functions.ghci`): a lower bound above the upper bound is not a fix
#guard getTransform 10 1 ⟨some 4, some 3⟩ == ([.shift 1 10 4, .addUpperBound 1 3], 1)

-- generate-transform-1 (`functions.ghci`): non-negative in the domain map (spec 1984)
#guard generateTransform (mapOf [(1, ⟨some 0, none⟩)]) 1 ([], 10) == ([], 10)

-- generate-transform-2 (`functions.ghci`): a positive bound (spec 1988)
#guard generateTransform (mapOf [(1, ⟨some 5, none⟩)]) 1 ([], 10) == ([.shift 1 10 5], 11)

-- generate-transform-3 (`functions.ghci`): unbounded takes two fresh variables (spec 1996)
#guard generateTransform (mapOf [(1, ⟨none, none⟩)]) 1 ([], 10) == ([.split 1 10 11], 12)

-- generate-transform-4 (`functions.ghci`): a variable that is not in the domain map is unbounded (spec 2000)
#guard generateTransform (mapOf []) 1 ([], 10) == ([.split 1 10 11], 12)

-- generate-transform-5 (`functions.ghci`): new transforms go in front of the existing ones (spec 2004)
#guard
  generateTransform (mapOf [(1, ⟨some 5, none⟩)]) 1 ([.addUpperBound 2 3], 10)
    == ([.shift 1 10 5, .addUpperBound 2 3], 11)

-- generate-transform-6 (`functions.ghci`): an upper bound (spec 2009)
#guard generateTransform (mapOf [(1, ⟨some 0, some 10⟩)]) 1 ([], 10) == ([.addUpperBound 1 10], 10)

-- generate-transform-7 (`functions.ghci`): coincident bounds take no fresh variable (spec 2013)
#guard generateTransform (mapOf [(1, ⟨some 3, some 3⟩)]) 1 ([], 10) == ([.fix 1 3], 10)

-- generate-transform-8 (`functions.ghci`): a bounded range in front of existing transforms
#guard
  generateTransform
      (mapOf [(1, ⟨some (-2), some 8⟩), (2, ⟨some 0, none⟩)])
      1
      ([.split 3 10 11, .fix 4 1], 12)
    == ([.shift 1 12 (-2), .addUpperBound 1 8, .split 3 10 11, .fix 4 1], 13)

/-! ## shiftVarInMap and splitVarInMap -/

-- shift-map-1 (`functions.ghci`): the empty map (spec 2111)
#guard shiftVarInMap 1 10 (-5) (varLitMap []) == (varLitMap [], 0)

-- shift-map-2 (`functions.ghci`): unrelated variables (spec 2114)
#guard shiftVarInMap 1 10 (-5) (varLitMap [(2, 5), (3, -7)]) == (varLitMap [(2, 5), (3, -7)], 0)

-- shift-map-3 (`functions.ghci`): a positive coefficient (spec 2118)
#guard
  shiftVarInMap 1 10 (-5) (varLitMap [(1, 3), (2, 5), (3, -7)])
    == (varLitMap [(2, 5), (3, -7), (10, 3)], -15)

-- shift-map-4 (`functions.ghci`): a negative coefficient (spec 2118)
#guard
  shiftVarInMap 1 10 (-5) (varLitMap [(1, -3), (2, 5), (3, -7)])
    == (varLitMap [(2, 5), (3, -7), (10, -3)], 15)

-- shift-map-5 (`functions.ghci`): a fractional coefficient (spec 2118)
#guard
  shiftVarInMap 1 10 (-5 / 7) (varLitMap [(1, 2 / 3), (2, 5), (3, -7)])
    == (varLitMap [(2, 5), (3, -7), (10, 2 / 3)], -10 / 21)

-- shift-map-6 (`functions.ghci`): a zero coefficient (spec 2118)
#guard
  shiftVarInMap 1 10 (-5) (varLitMap [(1, 0), (2, 5), (3, -7)])
    == (varLitMap [(2, 5), (3, -7), (10, 0)], 0)

-- shift-map-7 (`functions.ghci`): the variable is renamed even when the shift is zero (spec 2131)
#guard shiftVarInMap 1 10 0 (varLitMap [(1, 2 / 3)]) == (varLitMap [(10, 2 / 3)], 0)

-- shift-map-8 (`functions.ghci`): a replacement variable that is already a key is overwritten
#guard shiftVarInMap 1 2 3 (varLitMap [(1, 4), (2, 5)]) == (varLitMap [(2, 4)], 12)

-- split-map-1 (`functions.ghci`): the empty map (spec 2145)
#guard splitVarInMap 1 10 11 (varLitMap []) == varLitMap []

-- split-map-2 (`functions.ghci`): unrelated variables (spec 2148)
#guard splitVarInMap 1 10 11 (varLitMap [(2, 5), (3, -7)]) == varLitMap [(2, 5), (3, -7)]

-- split-map-3 (`functions.ghci`): a positive coefficient (spec 2152)
#guard
  splitVarInMap 1 10 11 (varLitMap [(1, 3), (2, 5), (3, -7)])
    == varLitMap [(2, 5), (3, -7), (10, 3), (11, -3)]

-- split-map-4 (`functions.ghci`): a negative coefficient (spec 2152)
#guard
  splitVarInMap 1 10 11 (varLitMap [(1, -3), (2, 5), (3, -7)])
    == varLitMap [(2, 5), (3, -7), (10, -3), (11, 3)]

-- split-map-5 (`functions.ghci`): a fractional coefficient (spec 2152)
#guard
  splitVarInMap 1 10 11 (varLitMap [(1, 2 / 3), (2, 5), (3, -7)])
    == varLitMap [(2, 5), (3, -7), (10, 2 / 3), (11, -2 / 3)]

-- split-map-6 (`functions.ghci`): a zero coefficient (spec 2152)
#guard
  splitVarInMap 1 10 11 (varLitMap [(1, 0), (2, 5), (3, -7)])
    == varLitMap [(2, 5), (3, -7), (10, 0), (11, 0)]

-- split-map-7 (`functions.ghci`): equal replacement variables: the positive one is inserted last
#guard splitVarInMap 1 10 10 (varLitMap [(1, 3)]) == varLitMap [(10, 3)]

/-! ## applyShiftToObjective, applyShiftToConstraint, applySplitToObjective, applySplitToConstraint -/

-- shift-objective-1 (`functions.ghci`): a Max objective (spec 2019)
#guard
  applyShiftToObjective 1 10 (-5) (.max (varLitMap [(1, 3), (2, 5)]))
    == .max (varLitMap [(2, 5), (10, 3)])

-- shift-objective-2 (`functions.ghci`): a Min objective (spec 2023)
#guard
  applyShiftToObjective 1 10 (-3) (.min (varLitMap [(1, -2), (2, 4)]))
    == .min (varLitMap [(2, 4), (10, -2)])

-- shift-objective-3 (`functions.ghci`): the variable is not present (spec 2027)
#guard
  applyShiftToObjective 1 10 (-5) (.max (varLitMap [(2, 5), (3, 7)]))
    == .max (varLitMap [(2, 5), (3, 7)])

-- shift-constraint-1 (`functions.ghci`): a LEQ constraint (spec 2037)
#guard
  applyShiftToConstraint 1 10 (-5) (.leq (varLitMap [(1, 2)]) 10)
    == .leq (varLitMap [(10, 2)]) 20

-- shift-constraint-2 (`functions.ghci`): a GEQ constraint (spec 2043)
#guard
  applyShiftToConstraint 1 10 (-2) (.geq (varLitMap [(1, 3)]) 6)
    == .geq (varLitMap [(10, 3)]) 12

-- shift-constraint-3 (`functions.ghci`): an EQ constraint (spec 2047)
#guard applyShiftToConstraint 1 10 (-1) (.eq (varLitMap [(1, 4)]) 8) == .eq (varLitMap [(10, 4)]) 12

-- shift-constraint-4 (`functions.ghci`): the variable is not present (spec 2051)
#guard
  applyShiftToConstraint 1 10 (-5) (.leq (varLitMap [(2, 5)]) 10)
    == .leq (varLitMap [(2, 5)]) 10

-- shift-constraint-5 (`functions.ghci`): a negative coefficient (spec 2055)
#guard
  applyShiftToConstraint 1 10 (-5) (.leq (varLitMap [(1, -3)]) 10)
    == .leq (varLitMap [(10, -3)]) (-5)

-- shift-constraint-6 (`functions.ghci`): several variables (spec 2061)
#guard
  applyShiftToConstraint 1 10 (-5) (.leq (varLitMap [(1, 2), (2, 3)]) 10)
    == .leq (varLitMap [(2, 3), (10, 2)]) 20

-- shift-constraint-7 (`functions.ghci`): a fractional positive shift
#guard
  applyShiftToConstraint 2 9 (7 / 2) (.geq (varLitMap [(1, 1), (2, -2 / 3)]) (1 / 4))
    == .geq (varLitMap [(1, 1), (9, -2 / 3)]) (31 / 12)

-- split-objective-1 (`functions.ghci`): a Max objective (spec 2067)
#guard
  applySplitToObjective 1 10 11 (.max (varLitMap [(1, 3)]))
    == .max (varLitMap [(10, 3), (11, -3)])

-- split-objective-2 (`functions.ghci`): a Min objective (spec 2072)
#guard
  applySplitToObjective 1 10 11 (.min (varLitMap [(1, -2)]))
    == .min (varLitMap [(10, -2), (11, 2)])

-- split-objective-3 (`functions.ghci`): the variable is not present (spec 2076)
#guard applySplitToObjective 1 10 11 (.max (varLitMap [(2, 5)])) == .max (varLitMap [(2, 5)])

-- split-objective-4 (`functions.ghci`): several variables (spec 2080)
#guard
  applySplitToObjective 1 10 11 (.max (varLitMap [(1, 3), (2, 5)]))
    == .max (varLitMap [(2, 5), (10, 3), (11, -3)])

-- split-constraint-1 (`functions.ghci`): a LEQ constraint (spec 2086)
#guard
  applySplitToConstraint 1 10 11 (.leq (varLitMap [(1, 2)]) 10)
    == .leq (varLitMap [(10, 2), (11, -2)]) 10

-- split-constraint-2 (`functions.ghci`): a GEQ constraint (spec 2090)
#guard
  applySplitToConstraint 1 10 11 (.geq (varLitMap [(1, 3)]) 5)
    == .geq (varLitMap [(10, 3), (11, -3)]) 5

-- split-constraint-3 (`functions.ghci`): an EQ constraint (spec 2094)
#guard
  applySplitToConstraint 1 10 11 (.eq (varLitMap [(1, 4)]) 8)
    == .eq (varLitMap [(10, 4), (11, -4)]) 8

-- split-constraint-4 (`functions.ghci`): the variable is not present (spec 2098)
#guard applySplitToConstraint 1 10 11 (.leq (varLitMap [(2, 5)]) 10) == .leq (varLitMap [(2, 5)]) 10

-- split-constraint-5 (`functions.ghci`): a negative coefficient (spec 2102)
#guard
  applySplitToConstraint 1 10 11 (.leq (varLitMap [(1, -3)]) 10)
    == .leq (varLitMap [(10, -3), (11, 3)]) 10

-- split-constraint-6 (`functions.ghci`): several variables (spec 2106)
#guard
  applySplitToConstraint 1 10 11 (.leq (varLitMap [(1, 2), (2, 3)]) 10)
    == .leq (varLitMap [(2, 3), (10, 2), (11, -2)]) 10

/-! ## applyTransform, applyTransforms and their two halves -/

-- apply-transforms-1 (`functions.ghci`): the shift rewrites the added upper bound (spec 2172)
#guard
  applyTransforms [.shift 1 10 2, .addUpperBound 1 5] (.max (varLitMap [(1, 1)])) []
    == (.max (varLitMap [(10, 1)]), [.leq (varLitMap [(10, 1)]) 3])

-- apply-transforms-2 (`functions.ghci`): two shifts (spec 2198)
#guard
  applyTransforms
      [.shift 1 10 5, .shift 2 11 3]
      (.max (varLitMap [(1, 1), (2, 1)]))
      [.leq (varLitMap [(1, 1), (2, 1)]) 10]
    == (.max (varLitMap [(10, 1), (11, 1)]), [.leq (varLitMap [(10, 1), (11, 1)]) 2])

-- apply-transforms-3 (`functions.ghci`): the last transform is applied first: the order of a fix and a split is visible
#guard
  applyTransforms
      [.split 1 10 11, .addUpperBound 1 4, .fix 2 3, .shift 3 12 (-1)]
      (.min (varLitMap [(1, 1), (2, 2), (3, 3)]))
      [.geq (varLitMap [(1, 1), (2, 1), (3, 1)]) 6, .eq (varLitMap [(2, 5)]) 15]
    == (.min (varLitMap [(10, 1), (11, -1), (12, 3)]),
       [ .leq (varLitMap [(10, 1), (11, -1)]) 4
       , .geq (varLitMap [(10, 1), (11, -1), (12, 1)]) 4
       , .eq (varLitMap []) 0 ])

-- apply-transforms-4 (`functions.ghci`): no transforms
#guard
  applyTransforms [] (.max (varLitMap [(1, 1)])) [.leq (varLitMap [(1, 1)]) 1]
    == (.max (varLitMap [(1, 1)]), [.leq (varLitMap [(1, 1)]) 1])

-- apply-transform-1 (`functions.ghci`): a shift (spec 2182)
#guard
  applyTransform (.shift 1 10 (-5)) (.max (varLitMap [(1, 2)]), [.leq (varLitMap [(1, 1)]) 10])
    == (.max (varLitMap [(10, 2)]), [.leq (varLitMap [(10, 1)]) 15])

-- apply-transform-2 (`functions.ghci`): a split (spec 2190)
#guard
  applyTransform (.split 1 10 11) (.max (varLitMap [(1, 3)]), [.leq (varLitMap [(1, 1)]) 10])
    == (.max (varLitMap [(10, 3), (11, -3)]), [.leq (varLitMap [(10, 1), (11, -1)]) 10])

-- apply-transform-3 (`functions.ghci`): a fix (spec 2207)
#guard
  applyTransform
      (.fix 2 3)
      (.max (varLitMap [(1, 2), (2, 3)]), [.leq (varLitMap [(1, 4), (2, 1)]) 10])
    == (.max (varLitMap [(1, 2)]), [.leq (varLitMap [(1, 4)]) 7])

-- apply-transform-4 (`functions.ghci`): an upper bound
#guard
  applyTransform
      (.addUpperBound 1 (9 / 2))
      (.min (varLitMap [(1, 2)]), [.geq (varLitMap [(1, 1)]) 1])
    == (.min (varLitMap [(1, 2)]), [.leq (varLitMap [(1, 1)]) (9 / 2), .geq (varLitMap [(1, 1)]) 1])

-- transform-objective-1 (`functions.ghci`): a fix on a variable the objective omits (spec 2221)
#guard applyTransformToObjective (.fix 2 3) (.max (varLitMap [(1, 2)])) == .max (varLitMap [(1, 2)])

-- transform-objective-2 (`functions.ghci`): a fix on a variable of a Min objective
#guard
  applyTransformToObjective (.fix 2 3) (.min (varLitMap [(1, 2), (2, 7)]))
    == .min (varLitMap [(1, 2)])

-- transform-objective-3 (`functions.ghci`): an upper bound leaves the objective alone
#guard
  applyTransformToObjective (.addUpperBound 1 5) (.max (varLitMap [(1, 2)]))
    == .max (varLitMap [(1, 2)])

-- transform-objective-4 (`functions.ghci`): a shift
#guard
  applyTransformToObjective (.shift 1 6 4) (.min (varLitMap [(1, 2), (2, 1)]))
    == .min (varLitMap [(2, 1), (6, 2)])

-- transform-objective-5 (`functions.ghci`): a split
#guard
  applyTransformToObjective (.split 2 6 7) (.max (varLitMap [(1, 2), (2, -1 / 2)]))
    == .max (varLitMap [(1, 2), (6, -1 / 2), (7, 1 / 2)])

-- transform-constraints-1 (`functions.ghci`): a fix that leaves a constant constraint (spec 2216)
#guard
  applyTransformToConstraints (.fix 2 2) [.leq (varLitMap [(2, 3)]) 5]
    == [.leq (varLitMap []) (-1)]

-- transform-constraints-2 (`functions.ghci`): an upper bound is added in front
#guard
  applyTransformToConstraints
      (.addUpperBound 3 (5 / 2))
      [.geq (varLitMap [(1, 1)]) 1, .eq (varLitMap [(3, 2)]) 4]
    == [.leq (varLitMap [(3, 1)]) (5 / 2), .geq (varLitMap [(1, 1)]) 1, .eq (varLitMap [(3, 2)]) 4]

-- transform-constraints-3 (`functions.ghci`): a shift is applied to every constraint
#guard
  applyTransformToConstraints
      (.shift 1 8 3)
      [ .leq (varLitMap [(1, 2)]) 10
      , .geq (varLitMap [(2, 1)]) 0
      , .eq (varLitMap [(1, -1), (2, 1)]) 1 ]
    == [ .leq (varLitMap [(8, 2)]) 4
       , .geq (varLitMap [(2, 1)]) 0
       , .eq (varLitMap [(2, 1), (8, -1)]) 4 ]

-- transform-constraints-4 (`functions.ghci`): a split is applied to every constraint
#guard
  applyTransformToConstraints
      (.split 1 8 9)
      [ .leq (varLitMap [(1, 2)]) 10
      , .geq (varLitMap [(2, 1)]) 0
      , .eq (varLitMap [(1, -1), (2, 1)]) 1 ]
    == [ .leq (varLitMap [(8, 2), (9, -2)]) 10
       , .geq (varLitMap [(2, 1)]) 0
       , .eq (varLitMap [(2, 1), (8, -1), (9, 1)]) 1 ]

-- transform-constraints-5 (`functions.ghci`): a fix across the three relations
#guard
  applyTransformToConstraints
      (.fix 1 (-3 / 2))
      [ .leq (varLitMap [(1, 2), (2, 1)]) 10
      , .geq (varLitMap [(2, 1)]) 0
      , .eq (varLitMap [(1, -4)]) 1 ]
    == [.leq (varLitMap [(2, 1)]) 13, .geq (varLitMap [(2, 1)]) 0, .eq (varLitMap []) (-5)]

-- internal-fix-1 (`functions.ghci`): applyFixToConstraint (not exported): the variable is present
#guard
  applyFixToConstraint 2 3 (.geq (varLitMap [(1, 4), (2, -1)]) 10)
    == .geq (varLitMap [(1, 4)]) 13

-- internal-fix-2 (`functions.ghci`): applyFixToConstraint (not exported): the variable is absent
#guard applyFixToConstraint 2 3 (.eq (varLitMap [(1, 4)]) 10) == .eq (varLitMap [(1, 4)]) 10

/-! ## unapplyTransformToVarMap and unapplyTransformsToVarMap -/

-- unapply-1 (`functions.ghci`): an upper bound changes nothing (spec 2227)
#guard unapplyTransformToVarMap (.addUpperBound 1 5) (varLitMap [(1, 7)]) == varLitMap [(1, 7)]

-- unapply-2 (`functions.ghci`): a shift (spec 2232)
#guard unapplyTransformToVarMap (.shift 1 10 (-5)) (varLitMap [(10, 15)]) == varLitMap [(1, 10)]

-- unapply-3 (`functions.ghci`): a split (spec 2241)
#guard
  unapplyTransformToVarMap (.split 1 10 11) (varLitMap [(10, 8), (11, 3)])
    == varLitMap [(1, 5)]

-- unapply-4 (`functions.ghci`): a split with a negative original value (spec 2251)
#guard
  unapplyTransformToVarMap (.split 1 10 11) (varLitMap [(10, 2), (11, 7)])
    == varLitMap [(1, -5)]

-- unapply-5 (`functions.ghci`): a fix (spec 2267)
#guard
  unapplyTransformToVarMap (.fix 1 (3 / 2)) (varLitMap [(5, 7)])
    == varLitMap [(1, 3 / 2), (5, 7)]

-- unapply-6 (`functions.ghci`): a shift whose fresh variable has no value
#guard
  unapplyTransformToVarMap (.shift 1 10 (-5)) (varLitMap [(2, 4)])
    == varLitMap [(1, -5), (2, 4)]

-- unapply-7 (`functions.ghci`): a split with only the negative part valued
#guard
  unapplyTransformToVarMap (.split 1 10 11) (varLitMap [(3, 1), (11, 7 / 2)])
    == varLitMap [(1, -7 / 2), (3, 1)]

-- unapply-all-1 (`functions.ghci`): two shifts (spec 2259)
#guard
  unapplyTransformsToVarMap [.shift 1 10 (-5), .shift 2 11 (-3)] (varLitMap [(10, 15), (11, 8)])
    == varLitMap [(1, 10), (2, 5)]

-- unapply-all-2 (`functions.ghci`): left to right: the second transform reads what the first one wrote
#guard
  unapplyTransformsToVarMap [.shift 2 3 1, .shift 1 2 10] (varLitMap [(3, 4)])
    == varLitMap [(1, 15)]

-- unapply-all-3 (`functions.ghci`): the same transforms in the other order
#guard
  unapplyTransformsToVarMap [.shift 1 2 10, .shift 2 3 1] (varLitMap [(3, 4)])
    == varLitMap [(1, 10), (2, 5)]

-- unapply-all-4 (`functions.ghci`): a split, an upper bound, a fix and a shift
#guard
  unapplyTransformsToVarMap
      [.split 1 10 11, .addUpperBound 1 4, .fix 2 3, .shift 3 12 (-1)]
      (varLitMap [(10, 1 / 2), (11, 2), (12, 6), (20, 9)])
    == varLitMap [(1, -3 / 2), (2, 3), (3, 5), (20, 9)]

/-! ## preprocess and postprocess -/

-- preprocess-1 (`functions.ghci`): non-negative domains need no transform (spec 2274)
#guard
  preprocess
      (varSet [1, 2])
      [.max (varLitMap [(1, 1), (2, 1)])]
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.leq (varLitMap [(1, 1), (2, 1)]) 10]
    == ([.max (varLitMap [(1, 1), (2, 1)])], [.leq (varLitMap [(1, 1), (2, 1)]) 10], [])

-- preprocess-2 (`functions.ghci`): a positive lower bound (spec 2284)
#guard
  preprocess
      (varSet [1])
      [.max (varLitMap [(1, 1)])]
      (varDomainMap [(1, ⟨some 5, none⟩)])
      [.leq (varLitMap [(1, 1)]) 10]
    == ([.max (varLitMap [(2, 1)])], [.leq (varLitMap [(2, 1)]) 5], [.shift 1 2 5])

-- preprocess-3 (`functions.ghci`): fresh variables start above the maximum variable (spec 2328)
#guard
  preprocess
      (varSet [1, 2])
      [.max (varLitMap [(1, 3), (2, -1)])]
      (varDomainMap [(1, ⟨some (-1), none⟩), (2, ⟨some 0, none⟩)])
      [.leq (varLitMap [(1, 3), (2, -1)]) 0]
    == ([.max (varLitMap [(2, -1), (3, 3)])],
       [.leq (varLitMap [(2, -1), (3, 3)]) 3],
       [.shift 1 3 (-1)])

-- preprocess-4 (`functions.ghci`): the upper bound of a range is shifted onto the fresh variable (spec 2352)
#guard
  preprocess (varSet [1]) [.max (varLitMap [(1, 1)])] (varDomainMap [(1, ⟨some 2, some 5⟩)]) []
    == ([.max (varLitMap [(2, 1)])],
       [.leq (varLitMap [(2, 1)]) 3],
       [.shift 1 2 2, .addUpperBound 1 5])

-- preprocess-5 (`functions.ghci`): three objectives and mixed domains (spec 2365)
#guard
  preprocess
      (varSet [1, 2, 3])
      [.max (varLitMap [(1, 1)]), .min (varLitMap [(2, 1)]), .max (varLitMap [(1, 1), (2, -1)])]
      (varDomainMap [(1, ⟨some 1, some 5⟩), (2, ⟨none, none⟩), (3, ⟨some (-2), none⟩)])
      [.leq (varLitMap [(1, 1), (2, 1)]) 10, .geq (varLitMap [(2, 1), (3, -1)]) (-2)]
    == ([ .max (varLitMap [(7, 1)])
        , .min (varLitMap [(5, 1), (6, -1)])
        , .max (varLitMap [(5, -1), (6, 1), (7, 1)]) ],
       [ .leq (varLitMap [(7, 1)]) 4
       , .leq (varLitMap [(5, 1), (6, -1), (7, 1)]) 9
       , .geq (varLitMap [(4, -1), (5, 1), (6, -1)]) (-4) ],
       [.shift 1 7 1, .addUpperBound 1 5, .split 2 5 6, .shift 3 4 (-2)])

-- preprocess-6 (`functions.ghci`): three unbounded variables: the highest variable gets the lowest fresh ids
#guard
  preprocess
      (varSet [1, 2, 3])
      [.max (varLitMap [(1, 1), (2, 2), (3, 3)])]
      (varDomainMap [])
      [.leq (varLitMap [(1, 1), (2, 1), (3, 1)]) 10, .geq (varLitMap [(2, 1)]) (-4)]
    == ([.max (varLitMap [(4, 3), (5, -3), (6, 2), (7, -2), (8, 1), (9, -1)])],
       [ .leq (varLitMap [(4, 1), (5, -1), (6, 1), (7, -1), (8, 1), (9, -1)]) 10
       , .geq (varLitMap [(6, 1), (7, -1)]) (-4) ],
       [.split 1 8 9, .split 2 6 7, .split 3 4 5])

-- preprocess-7 (`functions.ghci`): the given set decides the variables: one outside the system is transformed too
#guard
  preprocess
      (varSet [2, 7])
      [.min (varLitMap [(2, 1)])]
      (varDomainMap [(2, ⟨some 1, none⟩), (7, ⟨none, some 3⟩), (9, ⟨none, none⟩)])
      [.geq (varLitMap [(2, 1), (9, 1)]) 4]
    == ([.min (varLitMap [(10, 1)])],
       [.leq (varLitMap [(8, 1), (9, -1)]) 3, .geq (varLitMap [(9, 1), (10, 1)]) 3],
       [.shift 2 10 1, .split 7 8 9, .addUpperBound 7 3])

-- preprocess-8 (`functions.ghci`): nothing at all
#guard preprocess (varSet []) [] (varDomainMap []) [] == ([], [], [])

-- postprocess-1 (`functions.ghci`): unbounded passes through (spec 2806)
#guard postprocess (varSet [1, 2]) [.shift 1 3 (-5)] .unbounded == .unbounded

-- postprocess-2 (`functions.ghci`): only the original variables are kept (spec 2811)
#guard
  postprocess (varSet [1, 2]) [] (.optimal (varLitMap [(1, 5), (2, 10), (3, 99), (4, 100)]))
    == .optimal (varLitMap [(1, 5), (2, 10)])

-- postprocess-3 (`functions.ghci`): a shift is unapplied (spec 2818)
#guard
  postprocess (varSet [1]) [.shift 1 3 (-5)] (.optimal (varLitMap [(3, 8)]))
    == .optimal (varLitMap [(1, 3)])

-- postprocess-4 (`functions.ghci`): a split is unapplied (spec 2826)
#guard
  postprocess (varSet [1]) [.split 1 3 4] (.optimal (varLitMap [(3, 7), (4, 2)]))
    == .optimal (varLitMap [(1, 5)])

-- postprocess-5 (`functions.ghci`): several transforms (spec 2834)
#guard
  postprocess
      (varSet [1, 2])
      [.shift 1 3 (-3), .split 2 4 5]
      (.optimal (varLitMap [(3, 10), (4, 6), (5, 1)]))
    == .optimal (varLitMap [(1, 7), (2, 5)])

-- postprocess-6 (`functions.ghci`): no original variable has a value (spec 2843)
#guard postprocess (varSet [1]) [] (.optimal (varLitMap [(2, 5)])) == .optimal (varLitMap [])

/-! ## Constant constraints (functions the Haskell module does not export) -/

-- internal-constant-1 (`functions.ghci`): isConstantConstraint: the empty left-hand side
#guard isConstantConstraint (.leq (varLitMap []) 1) == true

-- internal-constant-2 (`functions.ghci`): isConstantConstraint: only zero coefficients
#guard isConstantConstraint (.geq (varLitMap [(1, 0), (4, 0)]) 1) == true

-- internal-constant-3 (`functions.ghci`): isConstantConstraint: a nonzero coefficient after a zero one
#guard isConstantConstraint (.eq (varLitMap [(1, 0), (4, -1 / 3)]) 1) == false

-- internal-contradiction-1 (`functions.ghci`): isContradiction: 0 <= -1
#guard isContradiction (.leq (varLitMap []) (-1)) == true

-- internal-contradiction-2 (`functions.ghci`): isContradiction: 0 <= 0
#guard isContradiction (.leq (varLitMap []) 0) == false

-- internal-contradiction-3 (`functions.ghci`): isContradiction: 0 >= 1/2
#guard isContradiction (.geq (varLitMap []) (1 / 2)) == true

-- internal-contradiction-4 (`functions.ghci`): isContradiction: 0 >= -1
#guard isContradiction (.geq (varLitMap []) (-1)) == false

-- internal-contradiction-5 (`functions.ghci`): isContradiction: 0 = -1
#guard isContradiction (.eq (varLitMap []) (-1)) == true

-- internal-contradiction-6 (`functions.ghci`): isContradiction: 0 = 0
#guard isContradiction (.eq (varLitMap []) 0) == false

-- internal-contradicting-1 (`functions.ghci`): contradictingConstantConstraints: in order, after simplifySystem
#guard
  contradictingConstantConstraints
      [ .leq (varLitMap [(1, 1)]) (-5)
      , .geq (varLitMap [(2, 0)]) 1
      , .leq (varLitMap []) 3
      , .eq (varLitMap []) 2
      , .geq (varLitMap [(2, 0)]) 1
      , .leq (varLitMap []) (-1)
      , .geq (varLitMap []) (-1) ]
    == [.geq (varLitMap [(2, 0)]) 1, .eq (varLitMap []) 2, .eq (varLitMap []) (-1)]

-- internal-contradicting-2 (`functions.ghci`): contradictingConstantConstraints: a LEQ and GEQ pair on one key becomes one equation
#guard
  contradictingConstantConstraints
      [.leq (varLitMap []) 1, .geq (varLitMap []) 1, .geq (varLitMap []) 0]
    == [.eq (varLitMap []) 1]

/-! ## Fuel -/

-- fuel-1 (`fuel.ghci`): page 50 LP, one call of simplexPivot with three pivots (spec 258)
-- the largest pivot number in the Haskell log is 4: fuel 4 is enough
#guard
  twoPhaseSimplex
      4
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 3), (2, 5)])]
      [ .leq (varLitMap [(1, 3), (2, 1)]) 15
      , .leq (varLitMap [(1, 1), (2, 1)]) 7
      , .leq (varLitMap [(2, 1)]) 4
      , .leq (varLitMap [(1, -1), (2, 2)]) 6 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (3, ⟨varLitMap [(1, -3), (2, -1)], 15⟩)
                 , (4, ⟨varLitMap [(1, -1), (2, -1)], 7⟩)
                 , (5, ⟨varLitMap [(2, -1)], 4⟩)
                 , (6, ⟨varLitMap [(1, 1), (2, -2)], 6⟩) ]
               slackVars := [6, 5, 4, 3]
               artificialVars := []
               objectiveVar := 7 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 3), (2, 5)])
                                   outcome := .optimal (varLitMap [(1, 3), (2, 4)]) } ]
           transforms := []
           originalVars := varSet [1, 2] }
-- fuel-1: fuel 3 is not
#guard
  twoPhaseSimplex
      3
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 3), (2, 5)])]
      [ .leq (varLitMap [(1, 3), (2, 1)]) 15
      , .leq (varLitMap [(1, 1), (2, 1)]) 7
      , .leq (varLitMap [(2, 1)]) 4
      , .leq (varLitMap [(1, -1), (2, 2)]) 6 ]
    == .error .outOfFuel
-- fuel-1: more fuel does not change the result
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 3), (2, 5)])]
      [ .leq (varLitMap [(1, 3), (2, 1)]) 15
      , .leq (varLitMap [(1, 1), (2, 1)]) 7
      , .leq (varLitMap [(2, 1)]) 4
      , .leq (varLitMap [(1, -1), (2, 2)]) 6 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (3, ⟨varLitMap [(1, -3), (2, -1)], 15⟩)
                 , (4, ⟨varLitMap [(1, -1), (2, -1)], 7⟩)
                 , (5, ⟨varLitMap [(2, -1)], 4⟩)
                 , (6, ⟨varLitMap [(1, 1), (2, -2)], 6⟩) ]
               slackVars := [6, 5, 4, 3]
               artificialVars := []
               objectiveVar := 7 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 3), (2, 5)])
                                   outcome := .optimal (varLitMap [(1, 3), (2, 4)]) } ]
           transforms := []
           originalVars := varSet [1, 2] }
-- fuel-1: `solve` gives the same answer, and no answer without the fuel
#guard
  solve
      4
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 3), (2, 5)])]
      [ .leq (varLitMap [(1, 3), (2, 1)]) 15
      , .leq (varLitMap [(1, 1), (2, 1)]) 7
      , .leq (varLitMap [(2, 1)]) 4
      , .leq (varLitMap [(1, -1), (2, 2)]) 6 ]
    == some
         { feasibleSystem := some
             { dict := dict
                 [ (3, ⟨varLitMap [(1, -3), (2, -1)], 15⟩)
                 , (4, ⟨varLitMap [(1, -1), (2, -1)], 7⟩)
                 , (5, ⟨varLitMap [(2, -1)], 4⟩)
                 , (6, ⟨varLitMap [(1, 1), (2, -2)], 6⟩) ]
               slackVars := [6, 5, 4, 3]
               artificialVars := []
               objectiveVar := 7 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 3), (2, 5)])
                                   outcome := .optimal (varLitMap [(1, 3), (2, 4)]) } ]
           transforms := []
           originalVars := varSet [1, 2] }
#guard
  solve
      3
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 3), (2, 5)])]
      [ .leq (varLitMap [(1, 3), (2, 1)]) 15
      , .leq (varLitMap [(1, 1), (2, 1)]) 7
      , .leq (varLitMap [(2, 1)]) 4
      , .leq (varLitMap [(1, -1), (2, 2)]) 6 ]
    == none

-- fuel-2 (`fuel.ghci`): an already optimal dictionary needs fuel 1
-- the largest pivot number in the Haskell log is 1: fuel 1 is enough
#guard
  twoPhaseSimplex
      1
      (varDomainMap [(1, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1)]) 15]
    == .ok
         { feasibleSystem := some
             { dict := dict [(2, ⟨varLitMap [(1, -1)], 15⟩)]
               slackVars := [2]
               artificialVars := []
               objectiveVar := 3 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap []) } ]
           transforms := []
           originalVars := varSet [1] }
-- fuel-2: fuel 0 is not
#guard
  twoPhaseSimplex
      0
      (varDomainMap [(1, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1)]) 15]
    == .error .outOfFuel
-- fuel-2: more fuel does not change the result
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1)]) 15]
    == .ok
         { feasibleSystem := some
             { dict := dict [(2, ⟨varLitMap [(1, -1)], 15⟩)]
               slackVars := [2]
               artificialVars := []
               objectiveVar := 3 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap []) } ]
           transforms := []
           originalVars := varSet [1] }
-- fuel-2: `solve` gives the same answer, and no answer without the fuel
#guard
  solve
      1
      (varDomainMap [(1, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1)]) 15]
    == some
         { feasibleSystem := some
             { dict := dict [(2, ⟨varLitMap [(1, -1)], 15⟩)]
               slackVars := [2]
               artificialVars := []
               objectiveVar := 3 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap []) } ]
           transforms := []
           originalVars := varSet [1] }
#guard
  solve
      0
      (varDomainMap [(1, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1)]) 15]
    == none

-- fuel-3 (`fuel.ghci`): phase one and two objectives: every call of simplexPivot gets the whole fuel
-- the largest pivot number in the Haskell log is 3: fuel 3 is enough
#guard
  twoPhaseSimplex
      3
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1), (2, -1), (3, 1)]), .min (varLitMap [(1, 1), (2, -1), (3, 1)])]
      [ .geq (varLitMap [(1, 2), (2, -1), (3, 2)]) 4
      , .geq (varLitMap [(1, 2), (2, -3), (3, 1)]) (-5)
      , .geq (varLitMap [(1, -1), (2, 1), (3, -2)]) (-1) ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(3, 0), (4, 1), (6, 1)], 3⟩)
                 , (2, ⟨varLitMap [(3, 2), (4, 1), (6, 2)], 2⟩)
                 , (5, ⟨varLitMap [(3, -5), (4, -1), (6, -4)], 5⟩)
                 , (8, ⟨varLitMap [(3, 0), (4, 0), (6, 0)], 0⟩) ]
               slackVars := [6, 5, 4]
               artificialVars := [7]
               objectiveVar := 8 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1), (2, -1), (3, 1)])
                                   outcome := .optimal (varLitMap [(1, 3), (2, 2)]) }
                               , { objectiveFunction := .min (varLitMap [(1, 1), (2, -1), (3, 1)])
                                   outcome := .optimal (varLitMap [(1, 17 / 4), (2, 9 / 2)]) } ]
           transforms := []
           originalVars := varSet [1, 2, 3] }
-- fuel-3: fuel 2 is not
#guard
  twoPhaseSimplex
      2
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1), (2, -1), (3, 1)]), .min (varLitMap [(1, 1), (2, -1), (3, 1)])]
      [ .geq (varLitMap [(1, 2), (2, -1), (3, 2)]) 4
      , .geq (varLitMap [(1, 2), (2, -3), (3, 1)]) (-5)
      , .geq (varLitMap [(1, -1), (2, 1), (3, -2)]) (-1) ]
    == .error .outOfFuel
-- fuel-3: more fuel does not change the result
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1), (2, -1), (3, 1)]), .min (varLitMap [(1, 1), (2, -1), (3, 1)])]
      [ .geq (varLitMap [(1, 2), (2, -1), (3, 2)]) 4
      , .geq (varLitMap [(1, 2), (2, -3), (3, 1)]) (-5)
      , .geq (varLitMap [(1, -1), (2, 1), (3, -2)]) (-1) ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(3, 0), (4, 1), (6, 1)], 3⟩)
                 , (2, ⟨varLitMap [(3, 2), (4, 1), (6, 2)], 2⟩)
                 , (5, ⟨varLitMap [(3, -5), (4, -1), (6, -4)], 5⟩)
                 , (8, ⟨varLitMap [(3, 0), (4, 0), (6, 0)], 0⟩) ]
               slackVars := [6, 5, 4]
               artificialVars := [7]
               objectiveVar := 8 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1), (2, -1), (3, 1)])
                                   outcome := .optimal (varLitMap [(1, 3), (2, 2)]) }
                               , { objectiveFunction := .min (varLitMap [(1, 1), (2, -1), (3, 1)])
                                   outcome := .optimal (varLitMap [(1, 17 / 4), (2, 9 / 2)]) } ]
           transforms := []
           originalVars := varSet [1, 2, 3] }
-- fuel-3: `solve` gives the same answer, and no answer without the fuel
#guard
  solve
      3
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1), (2, -1), (3, 1)]), .min (varLitMap [(1, 1), (2, -1), (3, 1)])]
      [ .geq (varLitMap [(1, 2), (2, -1), (3, 2)]) 4
      , .geq (varLitMap [(1, 2), (2, -3), (3, 1)]) (-5)
      , .geq (varLitMap [(1, -1), (2, 1), (3, -2)]) (-1) ]
    == some
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(3, 0), (4, 1), (6, 1)], 3⟩)
                 , (2, ⟨varLitMap [(3, 2), (4, 1), (6, 2)], 2⟩)
                 , (5, ⟨varLitMap [(3, -5), (4, -1), (6, -4)], 5⟩)
                 , (8, ⟨varLitMap [(3, 0), (4, 0), (6, 0)], 0⟩) ]
               slackVars := [6, 5, 4]
               artificialVars := [7]
               objectiveVar := 8 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1), (2, -1), (3, 1)])
                                   outcome := .optimal (varLitMap [(1, 3), (2, 2)]) }
                               , { objectiveFunction := .min (varLitMap [(1, 1), (2, -1), (3, 1)])
                                   outcome := .optimal (varLitMap [(1, 17 / 4), (2, 9 / 2)]) } ]
           transforms := []
           originalVars := varSet [1, 2, 3] }
#guard
  solve
      2
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1), (2, -1), (3, 1)]), .min (varLitMap [(1, 1), (2, -1), (3, 1)])]
      [ .geq (varLitMap [(1, 2), (2, -1), (3, 2)]) 4
      , .geq (varLitMap [(1, 2), (2, -3), (3, 1)]) (-5)
      , .geq (varLitMap [(1, -1), (2, 1), (3, -2)]) (-1) ]
    == none

-- fuel-4 (`fuel.ghci`): an unbounded objective: the last call finds no leaving variable
-- the largest pivot number in the Haskell log is 5: fuel 5 is enough
#guard
  twoPhaseSimplex
      5
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 3), (2, 5)])]
      [ .geq (varLitMap [(1, 3), (2, 1)]) 15
      , .geq (varLitMap [(1, 1), (2, 1)]) 7
      , .geq (varLitMap [(2, 1)]) 4
      , .geq (varLitMap [(1, -1), (2, 2)]) 6 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(3, 2 / 7), (6, -1 / 7)], 24 / 7⟩)
                 , (2, ⟨varLitMap [(3, 1 / 7), (6, 3 / 7)], 33 / 7⟩)
                 , (4, ⟨varLitMap [(3, 3 / 7), (6, 2 / 7)], 8 / 7⟩)
                 , (5, ⟨varLitMap [(3, 1 / 7), (6, 3 / 7)], 5 / 7⟩)
                 , (11, ⟨varLitMap [(3, 0), (6, 0)], 0⟩) ]
               slackVars := [6, 5, 4, 3]
               artificialVars := [7, 8, 9, 10]
               objectiveVar := 11 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 3), (2, 5)])
                                   outcome := .unbounded } ]
           transforms := []
           originalVars := varSet [1, 2] }
-- fuel-4: fuel 4 is not
#guard
  twoPhaseSimplex
      4
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 3), (2, 5)])]
      [ .geq (varLitMap [(1, 3), (2, 1)]) 15
      , .geq (varLitMap [(1, 1), (2, 1)]) 7
      , .geq (varLitMap [(2, 1)]) 4
      , .geq (varLitMap [(1, -1), (2, 2)]) 6 ]
    == .error .outOfFuel
-- fuel-4: more fuel does not change the result
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 3), (2, 5)])]
      [ .geq (varLitMap [(1, 3), (2, 1)]) 15
      , .geq (varLitMap [(1, 1), (2, 1)]) 7
      , .geq (varLitMap [(2, 1)]) 4
      , .geq (varLitMap [(1, -1), (2, 2)]) 6 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(3, 2 / 7), (6, -1 / 7)], 24 / 7⟩)
                 , (2, ⟨varLitMap [(3, 1 / 7), (6, 3 / 7)], 33 / 7⟩)
                 , (4, ⟨varLitMap [(3, 3 / 7), (6, 2 / 7)], 8 / 7⟩)
                 , (5, ⟨varLitMap [(3, 1 / 7), (6, 3 / 7)], 5 / 7⟩)
                 , (11, ⟨varLitMap [(3, 0), (6, 0)], 0⟩) ]
               slackVars := [6, 5, 4, 3]
               artificialVars := [7, 8, 9, 10]
               objectiveVar := 11 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 3), (2, 5)])
                                   outcome := .unbounded } ]
           transforms := []
           originalVars := varSet [1, 2] }
-- fuel-4: `solve` gives the same answer, and no answer without the fuel
#guard
  solve
      5
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 3), (2, 5)])]
      [ .geq (varLitMap [(1, 3), (2, 1)]) 15
      , .geq (varLitMap [(1, 1), (2, 1)]) 7
      , .geq (varLitMap [(2, 1)]) 4
      , .geq (varLitMap [(1, -1), (2, 2)]) 6 ]
    == some
         { feasibleSystem := some
             { dict := dict
                 [ (1, ⟨varLitMap [(3, 2 / 7), (6, -1 / 7)], 24 / 7⟩)
                 , (2, ⟨varLitMap [(3, 1 / 7), (6, 3 / 7)], 33 / 7⟩)
                 , (4, ⟨varLitMap [(3, 3 / 7), (6, 2 / 7)], 8 / 7⟩)
                 , (5, ⟨varLitMap [(3, 1 / 7), (6, 3 / 7)], 5 / 7⟩)
                 , (11, ⟨varLitMap [(3, 0), (6, 0)], 0⟩) ]
               slackVars := [6, 5, 4, 3]
               artificialVars := [7, 8, 9, 10]
               objectiveVar := 11 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 3), (2, 5)])
                                   outcome := .unbounded } ]
           transforms := []
           originalVars := varSet [1, 2] }
#guard
  solve
      4
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 3), (2, 5)])]
      [ .geq (varLitMap [(1, 3), (2, 1)]) 15
      , .geq (varLitMap [(1, 1), (2, 1)]) 7
      , .geq (varLitMap [(2, 1)]) 4
      , .geq (varLitMap [(1, -1), (2, 2)]) 6 ]
    == none

-- fuel-5 (`fuel.ghci`): an infeasible system: only phase one pivots
-- the largest pivot number in the Haskell log is 2: fuel 2 is enough
#guard
  twoPhaseSimplex
      2
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, 1)])]
      [.geq (varLitMap [(1, 1), (2, 1)]) 2, .leq (varLitMap [(1, 1), (2, 1)]) 1]
    == .ok
         { feasibleSystem := none
           objectiveResults := []
           transforms := []
           originalVars := varSet [1, 2] }
-- fuel-5: fuel 1 is not
#guard
  twoPhaseSimplex
      1
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, 1)])]
      [.geq (varLitMap [(1, 1), (2, 1)]) 2, .leq (varLitMap [(1, 1), (2, 1)]) 1]
    == .error .outOfFuel
-- fuel-5: more fuel does not change the result
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, 1)])]
      [.geq (varLitMap [(1, 1), (2, 1)]) 2, .leq (varLitMap [(1, 1), (2, 1)]) 1]
    == .ok
         { feasibleSystem := none
           objectiveResults := []
           transforms := []
           originalVars := varSet [1, 2] }
-- fuel-5: `solve` gives the same answer, and no answer without the fuel
#guard
  solve
      2
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, 1)])]
      [.geq (varLitMap [(1, 1), (2, 1)]) 2, .leq (varLitMap [(1, 1), (2, 1)]) 1]
    == some
         { feasibleSystem := none
           objectiveResults := []
           transforms := []
           originalVars := varSet [1, 2] }
#guard
  solve
      1
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, 1)])]
      [.geq (varLitMap [(1, 1), (2, 1)]) 2, .leq (varLitMap [(1, 1), (2, 1)]) 1]
    == none

-- fuel-6 (`fuel.ghci`): simplexPivot itself: one pivot
-- the largest pivot number in the Haskell log is 2: fuel 2 is enough
#guard
  simplexPivot
      2
      9
      (dict
         [ (4, ⟨varLitMap [(1, -1), (2, -1)], 2⟩)
         , (5, ⟨varLitMap [(1, -3)], 6⟩)
         , (6, ⟨varLitMap [(1, -2), (2, 1)], 4⟩)
         , (9, ⟨varLitMap [(1, 1), (2, 1)], 0⟩) ])
    == .ok
         (some
            (dict
               [ (1, ⟨varLitMap [(2, -1), (4, -1)], 2⟩)
               , (5, ⟨varLitMap [(2, 3), (4, 3)], 0⟩)
               , (6, ⟨varLitMap [(2, 3), (4, 2)], 0⟩)
               , (9, ⟨varLitMap [(2, 0), (4, -1)], 2⟩) ]))
-- fuel-6: fuel 1 is not
#guard
  simplexPivot
      1
      9
      (dict
         [ (4, ⟨varLitMap [(1, -1), (2, -1)], 2⟩)
         , (5, ⟨varLitMap [(1, -3)], 6⟩)
         , (6, ⟨varLitMap [(1, -2), (2, 1)], 4⟩)
         , (9, ⟨varLitMap [(1, 1), (2, 1)], 0⟩) ])
    == .error .outOfFuel
-- fuel-6: more fuel does not change the result
#guard
  simplexPivot
      1000
      9
      (dict
         [ (4, ⟨varLitMap [(1, -1), (2, -1)], 2⟩)
         , (5, ⟨varLitMap [(1, -3)], 6⟩)
         , (6, ⟨varLitMap [(1, -2), (2, 1)], 4⟩)
         , (9, ⟨varLitMap [(1, 1), (2, 1)], 0⟩) ])
    == .ok
         (some
            (dict
               [ (1, ⟨varLitMap [(2, -1), (4, -1)], 2⟩)
               , (5, ⟨varLitMap [(2, 3), (4, 3)], 0⟩)
               , (6, ⟨varLitMap [(2, 3), (4, 2)], 0⟩)
               , (9, ⟨varLitMap [(2, 0), (4, -1)], 2⟩) ]))

-- fuel-7 (`fuel.ghci`): findFeasibleSolution: phase one of the page 49 LP
-- the largest pivot number in the Haskell log is 3: fuel 3 is enough
#guard
  findFeasibleSolution
      3
      [.eq (varLitMap [(1, 1), (3, 2), (4, -2)]) 2, .eq (varLitMap [(2, 1), (3, 1), (4, 4)]) 6]
    == .ok
         (some
            { dict := dict
                [ (1, ⟨varLitMap [(3, -2), (4, 2)], 2⟩)
                , (2, ⟨varLitMap [(3, -1), (4, -4)], 6⟩)
                , (7, ⟨varLitMap [(3, 0), (4, 0)], 0⟩) ]
              slackVars := []
              artificialVars := [5, 6]
              objectiveVar := 7 })
-- fuel-7: fuel 2 is not
#guard
  findFeasibleSolution
      2
      [.eq (varLitMap [(1, 1), (3, 2), (4, -2)]) 2, .eq (varLitMap [(2, 1), (3, 1), (4, 4)]) 6]
    == .error .outOfFuel
-- fuel-7: more fuel does not change the result
#guard
  findFeasibleSolution
      1000
      [.eq (varLitMap [(1, 1), (3, 2), (4, -2)]) 2, .eq (varLitMap [(2, 1), (3, 1), (4, 4)]) 6]
    == .ok
         (some
            { dict := dict
                [ (1, ⟨varLitMap [(3, -2), (4, 2)], 2⟩)
                , (2, ⟨varLitMap [(3, -1), (4, -4)], 6⟩)
                , (7, ⟨varLitMap [(3, 0), (4, 0)], 0⟩) ]
              slackVars := []
              artificialVars := [5, 6]
              objectiveVar := 7 })

-- fuel-8 (`fuel.ghci`): optimizeFeasibleSystem: one pivot
-- the largest pivot number in the Haskell log is 2: fuel 2 is enough
#guard
  optimizeFeasibleSystem
      2
      (.max (varLitMap [(1, 1)]))
      { dict := dict [(2, ⟨varLitMap [(1, -1)], 1⟩), (3, ⟨varLitMap [(1, -1)], 0⟩)]
        slackVars := [2]
        artificialVars := []
        objectiveVar := 3 }
    == .ok (.optimal (varLitMap [(1, 1)]))
-- fuel-8: fuel 1 is not
#guard
  optimizeFeasibleSystem
      1
      (.max (varLitMap [(1, 1)]))
      { dict := dict [(2, ⟨varLitMap [(1, -1)], 1⟩), (3, ⟨varLitMap [(1, -1)], 0⟩)]
        slackVars := [2]
        artificialVars := []
        objectiveVar := 3 }
    == .error .outOfFuel
-- fuel-8: more fuel does not change the result
#guard
  optimizeFeasibleSystem
      1000
      (.max (varLitMap [(1, 1)]))
      { dict := dict [(2, ⟨varLitMap [(1, -1)], 1⟩), (3, ⟨varLitMap [(1, -1)], 0⟩)]
        slackVars := [2]
        artificialVars := []
        objectiveVar := 3 }
    == .ok (.optimal (varLitMap [(1, 1)]))

/-! ## removeArtificialBasics: which variable enters, on which sign, in which order -/

-- gap-remove-1 (`gaps.ghci`): two candidates in a zero artificial row: the least one enters
#guard
  findFeasibleSolution
      1000
      [.eq (varLitMap [(1, 1), (2, 1)]) 0, .leq (varLitMap [(1, 1), (2, 2)]) 0]
    == .ok
         (some
            { dict := dict
                [ (1, ⟨varLitMap [(3, 1)], 0⟩)
                , (2, ⟨varLitMap [(3, -1)], 0⟩)
                , (5, ⟨varLitMap [(3, 0)], 0⟩) ]
              slackVars := [3]
              artificialVars := [4]
              objectiveVar := 5 })

-- gap-remove-2 (`gaps.ghci`): the least candidate has a negative coefficient and still enters
#guard
  findFeasibleSolution
      1000
      [.eq (varLitMap [(1, 1), (2, -1)]) 0, .eq (varLitMap [(1, -1), (2, 1)]) 0]
    == .ok
         (some
            { dict := dict [(1, ⟨varLitMap [(2, 1)], 0⟩), (5, ⟨varLitMap [(2, 0)], 0⟩)]
              slackVars := []
              artificialVars := [3, 4]
              objectiveVar := 5 })

-- gap-remove-3 (`gaps.ghci`): a negative least candidate, three variables
#guard
  findFeasibleSolution
      1000
      [.eq (varLitMap [(1, -2), (2, -1), (3, -1)]) 0, .eq (varLitMap [(1, -2), (2, 1)]) 0]
    == .ok
         (some
            { dict := dict
                [ (1, ⟨varLitMap [(3, -1 / 4)], 0⟩)
                , (2, ⟨varLitMap [(3, -1 / 2)], 0⟩)
                , (6, ⟨varLitMap [(3, 0)], 0⟩) ]
              slackVars := []
              artificialVars := [4, 5]
              objectiveVar := 6 })

-- gap-remove-4 (`gaps.ghci`): artificial basics are removed in creation order: an explicit zero shows it
#guard
  findFeasibleSolution 1000 [.eq (varLitMap [(2, -2)]) 0, .eq (varLitMap [(1, 0), (2, -1)]) 0]
    == .ok
         (some
            { dict := dict [(2, ⟨varLitMap [], 0⟩), (5, ⟨varLitMap [(1, 0)], 0⟩)]
              slackVars := []
              artificialVars := [3, 4]
              objectiveVar := 5 })

/-! ## The ratio test skips a row with a negative constant -/

-- gap-ratio-1 (`gaps.ghci`): optimizeFeasibleSystem: a row with a negative constant does not limit the entering variable
#guard
  optimizeFeasibleSystem
      1000
      (.max (varLitMap [(1, 1)]))
      { dict := dict [(2, ⟨varLitMap [(1, -1)], -2⟩), (3, ⟨varLitMap [(1, -1)], 3⟩)]
        slackVars := [2, 3]
        artificialVars := []
        objectiveVar := 4 }
    == .ok (.optimal (varLitMap [(1, 3)]))

/-! ## displayResults leaves out artificial rows as well as slack rows -/

-- gap-display-1 (`gaps.ghci`): optimizeFeasibleSystem: a basic artificial variable is not reported
#guard
  optimizeFeasibleSystem
      1000
      (.max (varLitMap [(1, 1)]))
      { dict := dict [(2, ⟨varLitMap [(1, -1)], 1⟩), (5, ⟨varLitMap [(1, -1)], 3⟩)]
        slackVars := [2]
        artificialVars := [5]
        objectiveVar := 6 }
    == .ok (.optimal (varLitMap [(1, 1)]))

/-! ## The objective row adds up the terms of a variable -/

-- gap-objective-1 (`gaps.ghci`): optimizeFeasibleSystem: x1 gets 1 from the objective and -2 from the row of the basic x2, so it does not improve the objective
#guard
  optimizeFeasibleSystem
      1000
      (.max (varLitMap [(1, 1), (2, 2)]))
      { dict := dict [(2, ⟨varLitMap [(1, -1)], 4⟩)]
        slackVars := []
        artificialVars := []
        objectiveVar := 3 }
    == .ok (.optimal (varLitMap [(2, 4)]))

/-! ## applyTransforms: the fold direction is visible in the objective -/

-- gap-apply-1 (`gaps.ghci`): chained shifts: the last transform is applied to the objective first
#guard
  applyTransforms [.shift 1 2 5, .shift 2 3 7] (.max (varLitMap [(1, 1), (2, 10)])) []
    == (.max (varLitMap [(2, 1), (3, 10)]), [])

/-! ## Replacement variables that are not fresh -/

-- gap-shift-map-1 (`gaps.ghci`): shiftVarInMap onto the same variable: delete, then insert
#guard shiftVarInMap 1 1 3 (varLitMap [(1, 4), (2, 5)]) == (varLitMap [(1, 4), (2, 5)], 12)

-- gap-split-map-1 (`gaps.ghci`): splitVarInMap whose positive part is the old variable
#guard splitVarInMap 1 1 2 (varLitMap [(1, 3)]) == varLitMap [(1, 3), (2, -3)]

-- gap-split-map-2 (`gaps.ghci`): splitVarInMap whose negative part is the old variable
#guard splitVarInMap 1 2 1 (varLitMap [(1, 3)]) == varLitMap [(1, -3), (2, 3)]

-- gap-unapply-1 (`gaps.ghci`): unapply a shift onto the same variable
#guard unapplyTransformToVarMap (.shift 1 1 5) (varLitMap [(1, 2)]) == varLitMap [(1, 7)]

-- gap-unapply-2 (`gaps.ghci`): unapply a split whose positive part is the original variable
#guard unapplyTransformToVarMap (.split 1 1 2) (varLitMap [(1, 5), (2, 3)]) == varLitMap [(1, 2)]

/-! ## Calls to `error` -/

-- error-pivot-1 (`errors.ghci`): the leaving variable has no row
#guard
  pivot
      7
      1
      (dict
         [ (4, ⟨varLitMap [(1, -1), (2, -1)], 2⟩)
         , (5, ⟨varLitMap [(1, -3)], 6⟩)
         , (9, ⟨varLitMap [(1, 1), (2, 1)], 0⟩) ])
    == .error (.impossible "pivot: Basic variable not found in Dict")

-- error-pivot-2 (`errors.ghci`): the entering variable is not in the leaving row
#guard
  pivot
      5
      2
      (dict
         [ (4, ⟨varLitMap [(1, -1), (2, -1)], 2⟩)
         , (5, ⟨varLitMap [(1, -3)], 6⟩)
         , (9, ⟨varLitMap [(1, 1), (2, 1)], 0⟩) ])
    == .error (.impossible "pivot: non basic variable not found in basic row")

-- error-pivot-3 (`errors.ghci`): both are missing: the leaving row is checked first
#guard
  pivot
      7
      8
      (dict
         [ (4, ⟨varLitMap [(1, -1), (2, -1)], 2⟩)
         , (5, ⟨varLitMap [(1, -3)], 6⟩)
         , (9, ⟨varLitMap [(1, 1), (2, 1)], 0⟩) ])
    == .error (.impossible "pivot: Basic variable not found in Dict")

-- error-simplex-1 (`errors.ghci`): the objective variable has no row
#guard
  simplexPivot
      1000
      8
      (dict
         [ (4, ⟨varLitMap [(1, -1), (2, -1)], 2⟩)
         , (5, ⟨varLitMap [(1, -3)], 6⟩)
         , (9, ⟨varLitMap [(1, 1), (2, 1)], 0⟩) ])
    == .error (.impossible "simplexPivot: objective row missing from the dictionary")

/-! ## optimizeFeasibleSystem rejects an objective with a nonzero coefficient on an id phase one allocated -/

-- error-optimize-1 (`errors.ghci`): a slack variable's id: the system of reserved-2a, found without reserving the objective's x2
#guard
  optimizeFeasibleSystem
      1000
      (.max (varLitMap [(1, 1), (2, 1)]))
      { dict := dict [(2, ⟨varLitMap [(1, -1)], 1⟩)]
        slackVars := [2]
        artificialVars := []
        objectiveVar := 3 }
    == .error (.impossible "optimizeFeasibleSystem: The objective has a nonzero coefficient on a variable id that the feasible system uses for a slack, artificial or objective variable. Build the feasible system with findFeasibleSolutionReserving, reserving the objective's variables.")

-- error-optimize-2 (`errors.ghci`): the objective variable's id
#guard
  optimizeFeasibleSystem
      1000
      (.max (varLitMap [(3, 1)]))
      { dict := dict [(2, ⟨varLitMap [(1, -1)], 1⟩)]
        slackVars := [2]
        artificialVars := []
        objectiveVar := 3 }
    == .error (.impossible "optimizeFeasibleSystem: The objective has a nonzero coefficient on a variable id that the feasible system uses for a slack, artificial or objective variable. Build the feasible system with findFeasibleSolutionReserving, reserving the objective's variables.")

-- error-optimize-3 (`errors.ghci`): an artificial variable's id, which is no longer in the dictionary
#guard
  optimizeFeasibleSystem
      1000
      (.min (varLitMap [(3, 1)]))
      { dict := dict [(1, ⟨varLitMap [(2, 1)], 1⟩), (4, ⟨varLitMap [(2, 0)], 0⟩)]
        slackVars := [2]
        artificialVars := [3]
        objectiveVar := 4 }
    == .error (.impossible "optimizeFeasibleSystem: The objective has a nonzero coefficient on a variable id that the feasible system uses for a slack, artificial or objective variable. Build the feasible system with findFeasibleSolutionReserving, reserving the objective's variables.")

-- error-optimize-4 (`errors.ghci`): a nonzero coefficient on the objective variable's id, next to a key with coefficient 0 on the slack variable's id
#guard
  optimizeFeasibleSystem
      1000
      (.max (varLitMap [(1, 1), (2, 0), (3, 1)]))
      { dict := dict [(2, ⟨varLitMap [(1, -1)], 1⟩)]
        slackVars := [2]
        artificialVars := []
        objectiveVar := 3 }
    == .error (.impossible "optimizeFeasibleSystem: The objective has a nonzero coefficient on a variable id that the feasible system uses for a slack, artificial or objective variable. Build the feasible system with findFeasibleSolutionReserving, reserving the objective's variables.")

/-! ## optimizeFurther: an objective over the variables of the problem -/

-- further-1-first (`further.ghci`): the first call of further-1
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1), (2, 1)]) 4, .leq (varLitMap [(1, 1)]) 3]
    == .ok
         { feasibleSystem := some
             { dict := dict [(3, ⟨varLitMap [(1, -1), (2, -1)], 4⟩), (4, ⟨varLitMap [(1, -1)], 3⟩)]
               slackVars := [4, 3]
               artificialVars := []
               objectiveVar := 5 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 3)]) } ]
           transforms := []
           originalVars := varSet [1, 2] }

-- further-1 (`further.ghci`): no transform (spec 3137)
#guard
  optimizeFurther
      1000
      { feasibleSystem := some
          { dict := dict [(3, ⟨varLitMap [(1, -1), (2, -1)], 4⟩), (4, ⟨varLitMap [(1, -1)], 3⟩)]
            slackVars := [4, 3]
            artificialVars := []
            objectiveVar := 5 }
        objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                outcome := .optimal (varLitMap [(1, 3)]) } ]
        transforms := []
        originalVars := varSet [1, 2] }
      (.max (varLitMap [(2, 1)]))
    == .ok (.ok (some (.optimal (varLitMap [(2, 4)]))))

-- further-2-first (`further.ghci`): the first call of further-2
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, some 3⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1), (2, 1)]) 4]
    == .ok
         { feasibleSystem := some
             { dict := dict [(3, ⟨varLitMap [(1, -1)], 3⟩), (4, ⟨varLitMap [(1, -1), (2, -1)], 4⟩)]
               slackVars := [4, 3]
               artificialVars := []
               objectiveVar := 5 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 3)]) } ]
           transforms := [.addUpperBound 1 3]
           originalVars := varSet [1, 2] }

-- further-2 (`further.ghci`): an upper bound (spec 3145)
#guard
  optimizeFurther
      1000
      { feasibleSystem := some
          { dict := dict [(3, ⟨varLitMap [(1, -1)], 3⟩), (4, ⟨varLitMap [(1, -1), (2, -1)], 4⟩)]
            slackVars := [4, 3]
            artificialVars := []
            objectiveVar := 5 }
        objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                outcome := .optimal (varLitMap [(1, 3)]) } ]
        transforms := [.addUpperBound 1 3]
        originalVars := varSet [1, 2] }
      (.max (varLitMap [(1, 1), (2, 2)]))
    == .ok (.ok (some (.optimal (varLitMap [(2, 4)]))))

-- further-3-first (`further.ghci`): the first call of further-3
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 1, none⟩), (2, ⟨some (-2), none⟩)])
      [.max (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1), (2, 1)]) 4]
    == .ok
         { feasibleSystem := some
             { dict := dict [(5, ⟨varLitMap [(3, -1), (4, -1)], 5⟩)]
               slackVars := [5]
               artificialVars := []
               objectiveVar := 6 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 6), (2, -2)]) } ]
           transforms := [.shift 1 4 1, .shift 2 3 (-2)]
           originalVars := varSet [1, 2] }

-- further-3 (`further.ghci`): shifted variables (spec 3153)
#guard
  optimizeFurther
      1000
      { feasibleSystem := some
          { dict := dict [(5, ⟨varLitMap [(3, -1), (4, -1)], 5⟩)]
            slackVars := [5]
            artificialVars := []
            objectiveVar := 6 }
        objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                outcome := .optimal (varLitMap [(1, 6), (2, -2)]) } ]
        transforms := [.shift 1 4 1, .shift 2 3 (-2)]
        originalVars := varSet [1, 2] }
      (.min (varLitMap [(1, 1), (2, 3)]))
    == .ok (.ok (some (.optimal (varLitMap [(1, 1), (2, -2)]))))

-- further-4-first (`further.ghci`): the first call of further-4
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 1, some 3⟩), (2, ⟨some 0, none⟩)])
      [.min (varLitMap [(2, 1)])]
      [.leq (varLitMap [(1, 1), (2, 1)]) 5]
    == .ok
         { feasibleSystem := some
             { dict := dict [(4, ⟨varLitMap [(3, -1)], 2⟩), (5, ⟨varLitMap [(2, -1), (3, -1)], 4⟩)]
               slackVars := [5, 4]
               artificialVars := []
               objectiveVar := 6 }
           objectiveResults := [ { objectiveFunction := .min (varLitMap [(2, 1)])
                                   outcome := .optimal (varLitMap [(1, 1)]) } ]
           transforms := [.shift 1 3 1, .addUpperBound 1 3]
           originalVars := varSet [1, 2] }

-- further-4 (`further.ghci`): a shifted variable that has an upper bound (spec 3161)
#guard
  optimizeFurther
      1000
      { feasibleSystem := some
          { dict := dict [(4, ⟨varLitMap [(3, -1)], 2⟩), (5, ⟨varLitMap [(2, -1), (3, -1)], 4⟩)]
            slackVars := [5, 4]
            artificialVars := []
            objectiveVar := 6 }
        objectiveResults := [ { objectiveFunction := .min (varLitMap [(2, 1)])
                                outcome := .optimal (varLitMap [(1, 1)]) } ]
        transforms := [.shift 1 3 1, .addUpperBound 1 3]
        originalVars := varSet [1, 2] }
      (.max (varLitMap [(1, -1), (2, 1)]))
    == .ok (.ok (some (.optimal (varLitMap [(1, 1), (2, 4)]))))

-- further-5-first (`further.ghci`): the first call of further-5
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [])
      [.max (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1), (2, 1)]) 5, .leq (varLitMap [(1, 1), (2, -1)]) 1]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (7, ⟨varLitMap [(3, -1), (4, 1), (5, -1), (6, 1)], 5⟩)
                 , (8, ⟨varLitMap [(3, 1), (4, -1), (5, -1), (6, 1)], 1⟩) ]
               slackVars := [8, 7]
               artificialVars := []
               objectiveVar := 9 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 3), (2, 2)]) } ]
           transforms := [.split 1 5 6, .split 2 3 4]
           originalVars := varSet [1, 2] }

-- further-5 (`further.ghci`): split variables (spec 3169)
#guard
  optimizeFurther
      1000
      { feasibleSystem := some
          { dict := dict
              [ (7, ⟨varLitMap [(3, -1), (4, 1), (5, -1), (6, 1)], 5⟩)
              , (8, ⟨varLitMap [(3, 1), (4, -1), (5, -1), (6, 1)], 1⟩) ]
            slackVars := [8, 7]
            artificialVars := []
            objectiveVar := 9 }
        objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                outcome := .optimal (varLitMap [(1, 3), (2, 2)]) } ]
        transforms := [.split 1 5 6, .split 2 3 4]
        originalVars := varSet [1, 2] }
      (.max (varLitMap [(1, 2), (2, 1)]))
    == .ok (.ok (some (.optimal (varLitMap [(1, 3), (2, 2)]))))

-- further-6-first (`further.ghci`): the first call of further-6
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨none, some 3⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1)])]
      [.geq (varLitMap [(1, 1), (2, -1)]) (-4)]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (5, ⟨varLitMap [(3, -1), (4, 1)], 3⟩)
                 , (6, ⟨varLitMap [(2, -1), (3, 1), (4, -1)], 4⟩) ]
               slackVars := [6, 5]
               artificialVars := []
               objectiveVar := 7 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 3)]) } ]
           transforms := [.split 1 3 4, .addUpperBound 1 3]
           originalVars := varSet [1, 2] }

-- further-6 (`further.ghci`): a split variable that has an upper bound (spec 3177)
#guard
  optimizeFurther
      1000
      { feasibleSystem := some
          { dict := dict
              [ (5, ⟨varLitMap [(3, -1), (4, 1)], 3⟩)
              , (6, ⟨varLitMap [(2, -1), (3, 1), (4, -1)], 4⟩) ]
            slackVars := [6, 5]
            artificialVars := []
            objectiveVar := 7 }
        objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                outcome := .optimal (varLitMap [(1, 3)]) } ]
        transforms := [.split 1 3 4, .addUpperBound 1 3]
        originalVars := varSet [1, 2] }
      (.max (varLitMap [(2, 1)]))
    == .ok (.ok (some (.optimal (varLitMap [(1, 3), (2, 7)]))))

-- further-7-first (`further.ghci`): the first call of further-7
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 2, some 2⟩)])
      [.max (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1), (2, 1)]) 5]
    == .ok
         { feasibleSystem := some
             { dict := dict [(3, ⟨varLitMap [(1, -1)], 3⟩)]
               slackVars := [3]
               artificialVars := []
               objectiveVar := 4 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 3), (2, 2)]) } ]
           transforms := [.fix 2 2]
           originalVars := varSet [1, 2] }

-- further-7 (`further.ghci`): a fixed variable (spec 3185)
#guard
  optimizeFurther
      1000
      { feasibleSystem := some
          { dict := dict [(3, ⟨varLitMap [(1, -1)], 3⟩)]
            slackVars := [3]
            artificialVars := []
            objectiveVar := 4 }
        objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                outcome := .optimal (varLitMap [(1, 3), (2, 2)]) } ]
        transforms := [.fix 2 2]
        originalVars := varSet [1, 2] }
      (.max (varLitMap [(2, 1)]))
    == .ok (.ok (some (.optimal (varLitMap [(2, 2)]))))

-- further-8-first (`further.ghci`): the first call of further-8
#guard
  twoPhaseSimplex
      1000
      (varDomainMap
         [(2, ⟨some 1, some 4⟩), (3, ⟨some 2, some 2⟩), (4, ⟨some 0, some 9⟩), (5, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1), (2, 1)]), .min (varLitMap [(4, 1)])]
      [ .leq (varLitMap [(1, 1), (2, 1), (3, 1), (4, 1), (5, 1)]) 12
      , .geq (varLitMap [(1, 1), (5, -1)]) (-3) ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (9, ⟨varLitMap [(6, -1)], 3⟩)
                 , (10, ⟨varLitMap [(4, -1)], 9⟩)
                 , (11, ⟨varLitMap [(4, -1), (5, -1), (6, -1), (7, -1), (8, 1)], 9⟩)
                 , (12, ⟨varLitMap [(5, -1), (7, 1), (8, -1)], 3⟩) ]
               slackVars := [12, 11, 10, 9]
               artificialVars := []
               objectiveVar := 13 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1), (2, 1)])
                                   outcome := .optimal (varLitMap [(1, 6), (2, 4), (3, 2)]) }
                               , { objectiveFunction := .min (varLitMap [(4, 1)])
                                   outcome := .optimal (varLitMap [(1, 0), (2, 1), (3, 2)]) } ]
           transforms := [ .split 1 7 8
                         , .shift 2 6 1
                         , .addUpperBound 2 4
                         , .fix 3 2
                         , .addUpperBound 4 9 ]
           originalVars := varSet [1, 2, 3, 4, 5] }

-- further-8 (`further.ghci`): every kind of transform at once (spec 3193)
#guard
  optimizeFurther
      1000
      { feasibleSystem := some
          { dict := dict
              [ (9, ⟨varLitMap [(6, -1)], 3⟩)
              , (10, ⟨varLitMap [(4, -1)], 9⟩)
              , (11, ⟨varLitMap [(4, -1), (5, -1), (6, -1), (7, -1), (8, 1)], 9⟩)
              , (12, ⟨varLitMap [(5, -1), (7, 1), (8, -1)], 3⟩) ]
            slackVars := [12, 11, 10, 9]
            artificialVars := []
            objectiveVar := 13 }
        objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1), (2, 1)])
                                outcome := .optimal (varLitMap [(1, 6), (2, 4), (3, 2)]) }
                            , { objectiveFunction := .min (varLitMap [(4, 1)])
                                outcome := .optimal (varLitMap [(1, 0), (2, 1), (3, 2)]) } ]
        transforms := [.split 1 7 8, .shift 2 6 1, .addUpperBound 2 4, .fix 3 2, .addUpperBound 4 9]
        originalVars := varSet [1, 2, 3, 4, 5] }
      (.min (varLitMap [(1, 1), (2, -1), (3, 5), (4, 0), (5, 2)]))
    == .ok (.ok (some (.optimal (varLitMap [(1, -3), (2, 4), (3, 2)]))))

-- further-9-first (`further.ghci`): the first call of further-9
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [])
      [.max (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1), (2, 1)]) 5, .leq (varLitMap [(1, 1), (2, -1)]) 1]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (7, ⟨varLitMap [(3, -1), (4, 1), (5, -1), (6, 1)], 5⟩)
                 , (8, ⟨varLitMap [(3, 1), (4, -1), (5, -1), (6, 1)], 1⟩) ]
               slackVars := [8, 7]
               artificialVars := []
               objectiveVar := 9 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 3), (2, 2)]) } ]
           transforms := [.split 1 5 6, .split 2 3 4]
           originalVars := varSet [1, 2] }

-- further-9 (`further.ghci`): the further objective is unbounded (spec 3201)
#guard
  optimizeFurther
      1000
      { feasibleSystem := some
          { dict := dict
              [ (7, ⟨varLitMap [(3, -1), (4, 1), (5, -1), (6, 1)], 5⟩)
              , (8, ⟨varLitMap [(3, 1), (4, -1), (5, -1), (6, 1)], 1⟩) ]
            slackVars := [8, 7]
            artificialVars := []
            objectiveVar := 9 }
        objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                outcome := .optimal (varLitMap [(1, 3), (2, 2)]) } ]
        transforms := [.split 1 5 6, .split 2 3 4]
        originalVars := varSet [1, 2] }
      (.min (varLitMap [(1, 1)]))
    == .ok (.ok (some .unbounded))

-- further-10-first (`further.ghci`): the first call of further-10
#guard
  twoPhaseSimplex 1000 (varDomainMap [(1, ⟨some 2, none⟩)]) [] [.leq (varLitMap [(1, 1)]) 5]
    == .ok
         { feasibleSystem := some
             { dict := dict [(3, ⟨varLitMap [(2, -1)], 3⟩)]
               slackVars := [3]
               artificialVars := []
               objectiveVar := 4 }
           objectiveResults := []
           transforms := [.shift 1 2 2]
           originalVars := varSet [1] }

-- further-10 (`further.ghci`): the first call had no objective (spec 3209)
#guard
  optimizeFurther
      1000
      { feasibleSystem := some
          { dict := dict [(3, ⟨varLitMap [(2, -1)], 3⟩)]
            slackVars := [3]
            artificialVars := []
            objectiveVar := 4 }
        objectiveResults := []
        transforms := [.shift 1 2 2]
        originalVars := varSet [1] }
      (.min (varLitMap [(1, 1)]))
    == .ok (.ok (some (.optimal (varLitMap [(1, 2)]))))

-- further-11-first (`further.ghci`): the first call of further-11
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 2, none⟩), (2, ⟨some 1, none⟩)])
      [.max (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1), (2, 1)]) 6]
    == .ok
         { feasibleSystem := some
             { dict := dict [(5, ⟨varLitMap [(3, -1), (4, -1)], 3⟩)]
               slackVars := [5]
               artificialVars := []
               objectiveVar := 6 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 5), (2, 1)]) } ]
           transforms := [.shift 1 4 2, .shift 2 3 1]
           originalVars := varSet [1, 2] }

-- further-11 (`further.ghci`): coefficient zero on a shifted variable (spec 3217)
#guard
  optimizeFurther
      1000
      { feasibleSystem := some
          { dict := dict [(5, ⟨varLitMap [(3, -1), (4, -1)], 3⟩)]
            slackVars := [5]
            artificialVars := []
            objectiveVar := 6 }
        objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                outcome := .optimal (varLitMap [(1, 5), (2, 1)]) } ]
        transforms := [.shift 1 4 2, .shift 2 3 1]
        originalVars := varSet [1, 2] }
      (.max (varLitMap [(1, 0), (2, 1)]))
    == .ok (.ok (some (.optimal (varLitMap [(1, 2), (2, 4)]))))

-- further-12-first (`further.ghci`): the first call of further-12
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 2, none⟩)])
      [.max (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1)]) 1]
    == .ok
         { feasibleSystem := none
           objectiveResults := []
           transforms := [.shift 1 2 2]
           originalVars := varSet [1] }

-- further-12 (`further.ghci`): the problem is infeasible: no outcome (spec 3225)
#guard
  optimizeFurther
      1000
      { feasibleSystem := none
        objectiveResults := []
        transforms := [.shift 1 2 2]
        originalVars := varSet [1] }
      (.min (varLitMap [(1, 1)]))
    == .ok (.ok none)

-- further-13-first (`further.ghci`): the first call of further-13
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 2, none⟩), (2, ⟨some 0, some 4⟩)])
      [.max (varLitMap [(1, 1), (2, 0)])]
      [.leq (varLitMap [(1, 1)]) 5]
    == .ok
         { feasibleSystem := some
             { dict := dict [(4, ⟨varLitMap [(2, -1)], 4⟩), (5, ⟨varLitMap [(3, -1)], 3⟩)]
               slackVars := [5, 4]
               artificialVars := []
               objectiveVar := 6 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1), (2, 0)])
                                   outcome := .optimal (varLitMap [(1, 5)]) } ]
           transforms := [.shift 1 3 2, .addUpperBound 2 4]
           originalVars := varSet [1, 2] }

-- further-13 (`further.ghci`): a variable that the first call declared with coefficient 0 (spec 3278)
#guard
  optimizeFurther
      1000
      { feasibleSystem := some
          { dict := dict [(4, ⟨varLitMap [(2, -1)], 4⟩), (5, ⟨varLitMap [(3, -1)], 3⟩)]
            slackVars := [5, 4]
            artificialVars := []
            objectiveVar := 6 }
        objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1), (2, 0)])
                                outcome := .optimal (varLitMap [(1, 5)]) } ]
        transforms := [.shift 1 3 2, .addUpperBound 2 4]
        originalVars := varSet [1, 2] }
      (.max (varLitMap [(1, 1), (2, 1)]))
    == .ok (.ok (some (.optimal (varLitMap [(1, 5), (2, 4)]))))

/-! ## optimizeFurther: an objective that mentions a variable the problem never had -/

-- further-shifted-first (`further.ghci`): the first call of further-shifted
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 2, none⟩)])
      [.max (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1)]) 5]
    == .ok
         { feasibleSystem := some
             { dict := dict [(3, ⟨varLitMap [(2, -1)], 3⟩)]
               slackVars := [3]
               artificialVars := []
               objectiveVar := 4 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 5)]) } ]
           transforms := [.shift 1 2 2]
           originalVars := varSet [1] }

-- further-reject-1 (`further.ghci`): the id of the shifted variable (spec 3243)
#guard
  optimizeFurther
      1000
      { feasibleSystem := some
          { dict := dict [(3, ⟨varLitMap [(2, -1)], 3⟩)]
            slackVars := [3]
            artificialVars := []
            objectiveVar := 4 }
        objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                outcome := .optimal (varLitMap [(1, 5)]) } ]
        transforms := [.shift 1 2 2]
        originalVars := varSet [1] }
      (.max (varLitMap [(1, 1), (2, 1)]))
    == .ok (.error (.notOriginalVars (varSet [2])))

-- further-reject-2 (`further.ghci`): the id of the slack variable (spec 3243)
#guard
  optimizeFurther
      1000
      { feasibleSystem := some
          { dict := dict [(3, ⟨varLitMap [(2, -1)], 3⟩)]
            slackVars := [3]
            artificialVars := []
            objectiveVar := 4 }
        objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                outcome := .optimal (varLitMap [(1, 5)]) } ]
        transforms := [.shift 1 2 2]
        originalVars := varSet [1] }
      (.max (varLitMap [(1, 1), (3, -1)]))
    == .ok (.error (.notOriginalVars (varSet [3])))

-- further-reject-3 (`further.ghci`): the id of the objective variable (spec 3243)
#guard
  optimizeFurther
      1000
      { feasibleSystem := some
          { dict := dict [(3, ⟨varLitMap [(2, -1)], 3⟩)]
            slackVars := [3]
            artificialVars := []
            objectiveVar := 4 }
        objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                outcome := .optimal (varLitMap [(1, 5)]) } ]
        transforms := [.shift 1 2 2]
        originalVars := varSet [1] }
      (.min (varLitMap [(4, 1)]))
    == .ok (.error (.notOriginalVars (varSet [4])))

-- further-reject-4 (`further.ghci`): an id that is used for nothing (spec 3243)
#guard
  optimizeFurther
      1000
      { feasibleSystem := some
          { dict := dict [(3, ⟨varLitMap [(2, -1)], 3⟩)]
            slackVars := [3]
            artificialVars := []
            objectiveVar := 4 }
        objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                outcome := .optimal (varLitMap [(1, 5)]) } ]
        transforms := [.shift 1 2 2]
        originalVars := varSet [1] }
      (.max (varLitMap [(9, 1)]))
    == .ok (.error (.notOriginalVars (varSet [9])))

-- further-reject-5 (`further.ghci`): coefficient 0 on the id of the shifted variable (spec 3253)
#guard
  optimizeFurther
      1000
      { feasibleSystem := some
          { dict := dict [(3, ⟨varLitMap [(2, -1)], 3⟩)]
            slackVars := [3]
            artificialVars := []
            objectiveVar := 4 }
        objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                outcome := .optimal (varLitMap [(1, 5)]) } ]
        transforms := [.shift 1 2 2]
        originalVars := varSet [1] }
      (.max (varLitMap [(1, 1), (2, 0)]))
    == .ok (.error (.notOriginalVars (varSet [2])))

-- further-reject-6 (`further.ghci`): coefficient 0 on an id that is used for nothing, and no other key (spec 3253)
#guard
  optimizeFurther
      1000
      { feasibleSystem := some
          { dict := dict [(3, ⟨varLitMap [(2, -1)], 3⟩)]
            slackVars := [3]
            artificialVars := []
            objectiveVar := 4 }
        objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                outcome := .optimal (varLitMap [(1, 5)]) } ]
        transforms := [.shift 1 2 2]
        originalVars := varSet [1] }
      (.min (varLitMap [(9, 0)]))
    == .ok (.error (.notOriginalVars (varSet [9])))

-- further-reject-7 (`further.ghci`): every such variable is reported, and no variable of the problem (spec 3258)
#guard
  optimizeFurther
      1000
      { feasibleSystem := some
          { dict := dict [(3, ⟨varLitMap [(2, -1)], 3⟩)]
            slackVars := [3]
            artificialVars := []
            objectiveVar := 4 }
        objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                outcome := .optimal (varLitMap [(1, 5)]) } ]
        transforms := [.shift 1 2 2]
        originalVars := varSet [1] }
      (.min (varLitMap [(1, 1), (2, 0), (4, 3), (9, -1)]))
    == .ok (.error (.notOriginalVars (varSet [2, 4, 9])))

-- further-accept-1 (`further.ghci`): a variable of the problem is not rejected (spec 3272)
#guard
  optimizeFurther
      1000
      { feasibleSystem := some
          { dict := dict [(3, ⟨varLitMap [(2, -1)], 3⟩)]
            slackVars := [3]
            artificialVars := []
            objectiveVar := 4 }
        objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                outcome := .optimal (varLitMap [(1, 5)]) } ]
        transforms := [.shift 1 2 2]
        originalVars := varSet [1] }
      (.min (varLitMap [(1, 1)]))
    == .ok (.ok (some (.optimal (varLitMap [(1, 2)]))))

-- further-accept-2 (`further.ghci`): coefficient 0 on a variable of the problem (spec 3272)
#guard
  optimizeFurther
      1000
      { feasibleSystem := some
          { dict := dict [(3, ⟨varLitMap [(2, -1)], 3⟩)]
            slackVars := [3]
            artificialVars := []
            objectiveVar := 4 }
        objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                outcome := .optimal (varLitMap [(1, 5)]) } ]
        transforms := [.shift 1 2 2]
        originalVars := varSet [1] }
      (.max (varLitMap [(1, 0)]))
    == .ok (.ok (some (.optimal (varLitMap [(1, 2)]))))

-- further-accept-3 (`further.ghci`): the empty objective (spec 3272)
#guard
  optimizeFurther
      1000
      { feasibleSystem := some
          { dict := dict [(3, ⟨varLitMap [(2, -1)], 3⟩)]
            slackVars := [3]
            artificialVars := []
            objectiveVar := 4 }
        objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                outcome := .optimal (varLitMap [(1, 5)]) } ]
        transforms := [.shift 1 2 2]
        originalVars := varSet [1] }
      (.max (varLitMap []))
    == .ok (.ok (some (.optimal (varLitMap [(1, 2)]))))

-- further-infeasible-first (`further.ghci`): the first call of further-infeasible
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 2, none⟩)])
      [.max (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1)]) 1]
    == .ok
         { feasibleSystem := none
           objectiveResults := []
           transforms := [.shift 1 2 2]
           originalVars := varSet [1] }

-- further-reject-8 (`further.ghci`): rejected though the problem is infeasible (spec 3263)
#guard
  optimizeFurther
      1000
      { feasibleSystem := none
        objectiveResults := []
        transforms := [.shift 1 2 2]
        originalVars := varSet [1] }
      (.max (varLitMap [(1, 1), (2, 1)]))
    == .ok (.error (.notOriginalVars (varSet [2])))

-- further-accept-4 (`further.ghci`): the empty objective over an infeasible problem: no outcome (spec 3263)
#guard
  optimizeFurther
      1000
      { feasibleSystem := none
        objectiveResults := []
        transforms := [.shift 1 2 2]
        originalVars := varSet [1] }
      (.max (varLitMap []))
    == .ok (.ok none)

/-! ## optimizeFurther: fuel -/

-- further-fuel-1-first (`further.ghci`): the first call of further-fuel-1
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 0), (2, 0)])]
      [ .leq (varLitMap [(1, 3), (2, 1)]) 15
      , .leq (varLitMap [(1, 1), (2, 1)]) 7
      , .leq (varLitMap [(2, 1)]) 4
      , .leq (varLitMap [(1, -1), (2, 2)]) 6 ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (3, ⟨varLitMap [(1, -3), (2, -1)], 15⟩)
                 , (4, ⟨varLitMap [(1, -1), (2, -1)], 7⟩)
                 , (5, ⟨varLitMap [(2, -1)], 4⟩)
                 , (6, ⟨varLitMap [(1, 1), (2, -2)], 6⟩) ]
               slackVars := [6, 5, 4, 3]
               artificialVars := []
               objectiveVar := 7 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 0), (2, 0)])
                                   outcome := .optimal (varLitMap []) } ]
           transforms := []
           originalVars := varSet [1, 2] }

-- further-fuel-1 (`further.ghci`): page 50 LP as a further objective: three pivots, none in the first call
-- the largest pivot number in the Haskell log is 4: fuel 4 is enough
#guard
  optimizeFurther
      4
      { feasibleSystem := some
          { dict := dict
              [ (3, ⟨varLitMap [(1, -3), (2, -1)], 15⟩)
              , (4, ⟨varLitMap [(1, -1), (2, -1)], 7⟩)
              , (5, ⟨varLitMap [(2, -1)], 4⟩)
              , (6, ⟨varLitMap [(1, 1), (2, -2)], 6⟩) ]
            slackVars := [6, 5, 4, 3]
            artificialVars := []
            objectiveVar := 7 }
        objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 0), (2, 0)])
                                outcome := .optimal (varLitMap []) } ]
        transforms := []
        originalVars := varSet [1, 2] }
      (.max (varLitMap [(1, 3), (2, 5)]))
    == .ok (.ok (some (.optimal (varLitMap [(1, 3), (2, 4)]))))
-- further-fuel-1: fuel 3 is not
#guard
  optimizeFurther
      3
      { feasibleSystem := some
          { dict := dict
              [ (3, ⟨varLitMap [(1, -3), (2, -1)], 15⟩)
              , (4, ⟨varLitMap [(1, -1), (2, -1)], 7⟩)
              , (5, ⟨varLitMap [(2, -1)], 4⟩)
              , (6, ⟨varLitMap [(1, 1), (2, -2)], 6⟩) ]
            slackVars := [6, 5, 4, 3]
            artificialVars := []
            objectiveVar := 7 }
        objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 0), (2, 0)])
                                outcome := .optimal (varLitMap []) } ]
        transforms := []
        originalVars := varSet [1, 2] }
      (.max (varLitMap [(1, 3), (2, 5)]))
    == .error .outOfFuel
-- further-fuel-1: more fuel does not change the result
#guard
  optimizeFurther
      1000
      { feasibleSystem := some
          { dict := dict
              [ (3, ⟨varLitMap [(1, -3), (2, -1)], 15⟩)
              , (4, ⟨varLitMap [(1, -1), (2, -1)], 7⟩)
              , (5, ⟨varLitMap [(2, -1)], 4⟩)
              , (6, ⟨varLitMap [(1, 1), (2, -2)], 6⟩) ]
            slackVars := [6, 5, 4, 3]
            artificialVars := []
            objectiveVar := 7 }
        objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 0), (2, 0)])
                                outcome := .optimal (varLitMap []) } ]
        transforms := []
        originalVars := varSet [1, 2] }
      (.max (varLitMap [(1, 3), (2, 5)]))
    == .ok (.ok (some (.optimal (varLitMap [(1, 3), (2, 4)]))))

-- further-fuel-2-first (`further.ghci`): the first call of further-fuel-2
#guard
  twoPhaseSimplex
      1000
      (varDomainMap [(1, ⟨some 1, none⟩)])
      [.max (varLitMap [(1, 1)])]
      [ .leq (varLitMap [(1, 1), (2, 1)]) 5
      , .leq (varLitMap [(1, 1), (2, -1)]) 1
      , .geq (varLitMap [(2, 1)]) (-3) ]
    == .ok
         { feasibleSystem := some
             { dict := dict
                 [ (6, ⟨varLitMap [(3, -1), (4, 1), (5, -1)], 4⟩)
                 , (7, ⟨varLitMap [(3, 1), (4, -1), (5, -1)], 0⟩)
                 , (8, ⟨varLitMap [(3, 1), (4, -1)], 3⟩) ]
               slackVars := [8, 7, 6]
               artificialVars := []
               objectiveVar := 9 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 3), (2, 2)]) } ]
           transforms := [.shift 1 5 1, .split 2 3 4]
           originalVars := varSet [1, 2] }

-- further-fuel-2 (`further.ghci`): a shifted and a split variable: the pivots of the further objective only
-- the largest pivot number in the Haskell log is 2: fuel 2 is enough
#guard
  optimizeFurther
      2
      { feasibleSystem := some
          { dict := dict
              [ (6, ⟨varLitMap [(3, -1), (4, 1), (5, -1)], 4⟩)
              , (7, ⟨varLitMap [(3, 1), (4, -1), (5, -1)], 0⟩)
              , (8, ⟨varLitMap [(3, 1), (4, -1)], 3⟩) ]
            slackVars := [8, 7, 6]
            artificialVars := []
            objectiveVar := 9 }
        objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                outcome := .optimal (varLitMap [(1, 3), (2, 2)]) } ]
        transforms := [.shift 1 5 1, .split 2 3 4]
        originalVars := varSet [1, 2] }
      (.min (varLitMap [(1, 2), (2, 1)]))
    == .ok (.ok (some (.optimal (varLitMap [(1, 1), (2, 0)]))))
-- further-fuel-2: fuel 1 is not
#guard
  optimizeFurther
      1
      { feasibleSystem := some
          { dict := dict
              [ (6, ⟨varLitMap [(3, -1), (4, 1), (5, -1)], 4⟩)
              , (7, ⟨varLitMap [(3, 1), (4, -1), (5, -1)], 0⟩)
              , (8, ⟨varLitMap [(3, 1), (4, -1)], 3⟩) ]
            slackVars := [8, 7, 6]
            artificialVars := []
            objectiveVar := 9 }
        objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                outcome := .optimal (varLitMap [(1, 3), (2, 2)]) } ]
        transforms := [.shift 1 5 1, .split 2 3 4]
        originalVars := varSet [1, 2] }
      (.min (varLitMap [(1, 2), (2, 1)]))
    == .error .outOfFuel
-- further-fuel-2: more fuel does not change the result
#guard
  optimizeFurther
      1000
      { feasibleSystem := some
          { dict := dict
              [ (6, ⟨varLitMap [(3, -1), (4, 1), (5, -1)], 4⟩)
              , (7, ⟨varLitMap [(3, 1), (4, -1), (5, -1)], 0⟩)
              , (8, ⟨varLitMap [(3, 1), (4, -1)], 3⟩) ]
            slackVars := [8, 7, 6]
            artificialVars := []
            objectiveVar := 9 }
        objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                outcome := .optimal (varLitMap [(1, 3), (2, 2)]) } ]
        transforms := [.shift 1 5 1, .split 2 3 4]
        originalVars := varSet [1, 2] }
      (.min (varLitMap [(1, 2), (2, 1)]))
    == .ok (.ok (some (.optimal (varLitMap [(1, 1), (2, 0)]))))

end Linear.Simplex.Test
