import Linear.Simplex.Solver.Total
import Test.Support

/-!
# Tests for `Linear.Simplex.Solver.Total`

This file is written by `Test/gen_total_tests.py`. Do not
edit it by hand: change the list of labels there and rerun it.

Every `#guard` runs `twoPhaseSimplexTotal`, the solver without fuel, and
compares the whole result with a result the Haskell library printed. Each one
is a `twoPhaseSimplex` guard of `Test/TwoPhase.lean`, under the same label,
with three changes: the function, no fuel argument, and no `.ok` around the
expected result. The arguments and the expected values are copied from there
by the script, not recomputed. `Test/TwoPhase.lean` says where each Haskell
run is recorded.

That the two functions agree is a theorem (`twoPhaseSimplexTotal_agrees`), so
these tests add no fact about the results. What they show is that the total
solver can be run, and returns these results when it is.

The last section runs `optimizeFurtherTotal` on the result of
`twoPhaseSimplexTotal`. Each of its guards is made from two guards of
`Test/TwoPhase.lean`: the `optimizeFurther` guard of the same label, and the
`twoPhaseSimplex` guard whose result that one is run on (`<name>-first`). The
problem is copied from the second, the objective and the expected answer from
the first, without the fuel and without the outer `.ok`. The `rfl` is the
proof that `result` is the answer of `twoPhaseSimplexTotal` to the problem.
-/

namespace Linear.Simplex.Test

/-! ## Bland's rule: the cycling LP -/

-- bland-1 (`solver.ghci`): the bounded cycling LP, three objectives (spec 104)
#guard
  twoPhaseSimplexTotal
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
    ==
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

/-! ## Optimal -/

-- simple-1 (`solver.ghci`): Max x1 with x1 <= 15 (spec 547)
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
                                   outcome := .optimal (varLitMap [(1, 15)]) } ]
           transforms := []
           originalVars := varSet [1] }

-- made-easy-p50-1 (`solver.ghci`): page 50, Max 3x1 + 5x2 with LEQ rows (spec 298)
#guard
  twoPhaseSimplexTotal
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 3), (2, 5)])]
      [ .leq (varLitMap [(1, 3), (2, 1)]) 15
      , .leq (varLitMap [(1, 1), (2, 1)]) 7
      , .leq (varLitMap [(2, 1)]) 4
      , .leq (varLitMap [(1, -1), (2, 2)]) 6 ]
    ==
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

-- polypaver-1 (`solver.ghci`): region [0, 2.5]^2, Min x1 (spec 689)
#guard
  twoPhaseSimplexTotal
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, 1)])]
      [ .leq (varLitMap [(1, -1), (2, -9 / 10), (3, -1)]) (-4)
      , .geq (varLitMap [(1, -9 / 10), (2, -4 / 5), (3, -1)]) (-5)
      , .geq (varLitMap [(1, 1)]) 0
      , .leq (varLitMap [(1, 1)]) (5 / 2)
      , .geq (varLitMap [(2, 1)]) 0
      , .leq (varLitMap [(2, 1)]) (5 / 2)
      , .leq (varLitMap [(3, 1)]) 0 ]
    ==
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

/-! ## Infeasible -/

-- infeasible-1 (`solver.ghci`): x1 <= 15 and x1 >= 15.01 (spec 582)
#guard
  twoPhaseSimplexTotal
      (varDomainMap [(1, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1)]) 15, .geq (varLitMap [(1, 1)]) (1501 / 100)]
    ==
         { feasibleSystem := none
           objectiveResults := []
           transforms := []
           originalVars := varSet [1] }

-- infeasible-4 (`solver.ghci`): x1 + x2 >= 2 and x1 + x2 <= 1 (spec 610)
#guard
  twoPhaseSimplexTotal
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, 1)])]
      [.geq (varLitMap [(1, 1), (2, 1)]) 2, .leq (varLitMap [(1, 1), (2, 1)]) 1]
    ==
         { feasibleSystem := none
           objectiveResults := []
           transforms := []
           originalVars := varSet [1, 2] }

/-! ## Unbounded -/

-- made-easy-p50-3 (`solver.ghci`): page 50, Max 3x1 + 5x2 with GEQ rows: unbounded (spec 320)
#guard
  twoPhaseSimplexTotal
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 3), (2, 5)])]
      [ .geq (varLitMap [(1, 3), (2, 1)]) 15
      , .geq (varLitMap [(1, 1), (2, 1)]) 7
      , .geq (varLitMap [(2, 1)]) 4
      , .geq (varLitMap [(1, -1), (2, 2)]) 6 ]
    ==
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

/-! ## Artificial variables -/

-- made-easy-p49-1 (`solver.ghci`): page 49, Min x1 + x2 + 2x3 + x4 with EQ rows (spec 386)
#guard
  twoPhaseSimplexTotal
      (varDomainMap
         [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩), (4, ⟨some 0, none⟩)])
      [.min (varLitMap [(1, 1), (2, 1), (3, 2), (4, 1)])]
      [.eq (varLitMap [(1, 1), (3, 2), (4, -2)]) 2, .eq (varLitMap [(2, 1), (3, 1), (4, 4)]) 6]
    ==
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

-- two-phase-3 (`solver.ghci`): Max x1 - x2 + x3 with GEQ rows (spec 364)
#guard
  twoPhaseSimplexTotal
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩), (3, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1), (2, -1), (3, 1)])]
      [ .geq (varLitMap [(1, 2), (2, -1), (3, 2)]) 4
      , .geq (varLitMap [(1, 2), (2, -3), (3, 1)]) (-5)
      , .geq (varLitMap [(1, -1), (2, 1), (3, -2)]) (-1) ]
    ==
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

-- zero-objective-1 (`solver.ghci`): Max of the empty objective after artificial variables (spec 944)
#guard
  twoPhaseSimplexTotal
      (varDomainMap [(1, ⟨some 0, none⟩)])
      [.max (varLitMap [])]
      [.geq (varLitMap [(1, 1)]) 1]
    ==
         { feasibleSystem := some
             { dict := dict [(1, ⟨varLitMap [(2, 1)], 1⟩), (4, ⟨varLitMap [(2, 0)], 0⟩)]
               slackVars := [2]
               artificialVars := [3]
               objectiveVar := 4 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [])
                                   outcome := .optimal (varLitMap [(1, 1)]) } ]
           transforms := []
           originalVars := varSet [1] }

/-! ## Several objectives, and none -/

-- artificial-1 (`solver.ghci`): zero artificial basics stay fixed (spec 186)
#guard
  twoPhaseSimplexTotal
      (varDomainMap [(1, ⟨some 1, some 2⟩), (2, ⟨some 1, some 2⟩)])
      [ .min (varLitMap [(1, 1)])
      , .max (varLitMap [(1, 1)])
      , .min (varLitMap [(2, 1)])
      , .max (varLitMap [(2, 1)]) ]
      [.leq (varLitMap [(1, 1), (2, 1)]) 2, .leq (varLitMap [(1, 2), (2, 2)]) 5]
    ==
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

-- objectives-1 (`solver.ghci`): two objectives over one feasible region (spec 2831)
#guard
  twoPhaseSimplexTotal
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1)]), .max (varLitMap [(2, 1)])]
      [ .leq (varLitMap [(1, 1), (2, 1)]) 10
      , .leq (varLitMap [(1, 1)]) 6
      , .leq (varLitMap [(2, 1)]) 8 ]
    ==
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

-- objectives-5 (`solver.ghci`): an unbounded objective among others (spec 2891)
#guard
  twoPhaseSimplexTotal
      (varDomainMap [(1, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1)]), .min (varLitMap [(1, 1)])]
      []
    ==
         { feasibleSystem := some
             { dict := dict [], slackVars := [], artificialVars := [], objectiveVar := 2 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .unbounded }
                               , { objectiveFunction := .min (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap []) } ]
           transforms := []
           originalVars := varSet [1] }

-- objectives-2 (`solver.ghci`): an empty objective list (spec 2853)
#guard
  twoPhaseSimplexTotal (varDomainMap [(1, ⟨some 0, none⟩)]) [] [.leq (varLitMap [(1, 1)]) 10]
    ==
         { feasibleSystem := some
             { dict := dict [(2, ⟨varLitMap [(1, -1)], 10⟩)]
               slackVars := [2]
               artificialVars := []
               objectiveVar := 3 }
           objectiveResults := []
           transforms := []
           originalVars := varSet [1] }

-- empty-7 (`solver.ghci`): no objectives, no constraints, no domains
#guard
  twoPhaseSimplexTotal (varDomainMap []) [] []
    ==
         { feasibleSystem := some
             { dict := dict [], slackVars := [], artificialVars := [], objectiveVar := 1 }
           objectiveResults := []
           transforms := []
           originalVars := varSet [] }

/-! ## The transforms: shift, split, fix, upper bound, and all at once -/

-- shift-1 (`solver.ghci`): a negative lower bound, Max (spec 1176)
#guard
  twoPhaseSimplexTotal
      (varDomainMap [(1, ⟨some (-5), none⟩)])
      [.max (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1)]) 10]
    ==
         { feasibleSystem := some
             { dict := dict [(3, ⟨varLitMap [(2, -1)], 15⟩)]
               slackVars := [3]
               artificialVars := []
               objectiveVar := 4 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 10)]) } ]
           transforms := [.shift 1 2 (-5)]
           originalVars := varSet [1] }

-- split-1 (`solver.ghci`): an unbounded variable in a box, Max (spec 1197)
#guard
  twoPhaseSimplexTotal
      (varDomainMap [(1, ⟨none, none⟩)])
      [.max (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1)]) 10, .geq (varLitMap [(1, 1)]) (-10)]
    ==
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

-- fix-1 (`solver.ghci`): a fixed variable is substituted out (spec 1354)
#guard
  twoPhaseSimplexTotal
      (varDomainMap [(1, ⟨some 0, some 10⟩), (2, ⟨some 1, some 1⟩)])
      [.max (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1), (2, 1)]) 5]
    ==
         { feasibleSystem := some
             { dict := dict [(3, ⟨varLitMap [(1, -1)], 10⟩), (4, ⟨varLitMap [(1, -1)], 4⟩)]
               slackVars := [4, 3]
               artificialVars := []
               objectiveVar := 5 }
           objectiveResults := [ { objectiveFunction := .max (varLitMap [(1, 1)])
                                   outcome := .optimal (varLitMap [(1, 4), (2, 1)]) } ]
           transforms := [.addUpperBound 1 10, .fix 2 1]
           originalVars := varSet [1, 2] }

-- upper-3 (`solver.ghci`): a non-negative variable and one with only an upper bound (spec 1336)
#guard
  twoPhaseSimplexTotal
      (varDomainMap [(1, ⟨some 0, none⟩), (2, ⟨none, some 10⟩)])
      [.max (varLitMap [(1, 1), (2, 1)])]
      [.leq (varLitMap [(1, 1), (2, 1)]) 20]
    ==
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

-- mixed-6 (`solver.ghci`): every transform at once: fix, shift, split, upper bound, non-negative
#guard
  twoPhaseSimplexTotal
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
    ==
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

/-! ## `optimizeFurtherTotal` on the result of `twoPhaseSimplexTotal` -/

-- further-8 (`further.ghci`): every kind of transform at once (spec 3204)
#guard
  let result :=
    twoPhaseSimplexTotal
      (varDomainMap
         [(2, ⟨some 1, some 4⟩), (3, ⟨some 2, some 2⟩), (4, ⟨some 0, some 9⟩), (5, ⟨some 0, none⟩)])
      [.max (varLitMap [(1, 1), (2, 1)]), .min (varLitMap [(4, 1)])]
      [ .leq (varLitMap [(1, 1), (2, 1), (3, 1), (4, 1), (5, 1)]) 12
      , .geq (varLitMap [(1, 1), (5, -1)]) (-3) ]
  optimizeFurtherTotal result rfl
      (.min (varLitMap [(1, 1), (2, -1), (3, 5), (4, 0), (5, 2)]))
    == .ok (some (.optimal (varLitMap [(1, -3), (2, 4), (3, 2)])))

-- further-9 (`further.ghci`): the further objective is unbounded (spec 3212)
#guard
  let result :=
    twoPhaseSimplexTotal
      (varDomainMap [])
      [.max (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1), (2, 1)]) 5, .leq (varLitMap [(1, 1), (2, -1)]) 1]
  optimizeFurtherTotal result rfl
      (.min (varLitMap [(1, 1)]))
    == .ok (some .unbounded)

-- further-12 (`further.ghci`): the problem is infeasible: no outcome (spec 3236)
#guard
  let result :=
    twoPhaseSimplexTotal
      (varDomainMap [(1, ⟨some 2, none⟩)])
      [.max (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1)]) 1]
  optimizeFurtherTotal result rfl
      (.min (varLitMap [(1, 1)]))
    == .ok none

-- further-13 (`further.ghci`): a variable that the first call declared with coefficient 0 (spec 3289)
#guard
  let result :=
    twoPhaseSimplexTotal
      (varDomainMap [(1, ⟨some 2, none⟩), (2, ⟨some 0, some 4⟩)])
      [.max (varLitMap [(1, 1), (2, 0)])]
      [.leq (varLitMap [(1, 1)]) 5]
  optimizeFurtherTotal result rfl
      (.max (varLitMap [(1, 1), (2, 1)]))
    == .ok (some (.optimal (varLitMap [(1, 5), (2, 4)])))

-- further-reject-7 (`further.ghci`): every such variable is reported, and no variable of the problem (spec 3269)
#guard
  let result :=
    twoPhaseSimplexTotal
      (varDomainMap [(1, ⟨some 2, none⟩)])
      [.max (varLitMap [(1, 1)])]
      [.leq (varLitMap [(1, 1)]) 5]
  optimizeFurtherTotal result rfl
      (.min (varLitMap [(1, 1), (2, 0), (4, 3), (9, -1)]))
    == .error (.notOriginalVars (varSet [2, 4, 9]))

end Linear.Simplex.Test
