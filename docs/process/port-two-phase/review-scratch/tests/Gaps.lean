import Linear.Simplex.Solver.TwoPhase
import Test.Support

/-!
# Tests for `Linear.Simplex.Solver.TwoPhase`

This file is written by `docs/process/port-two-phase/haskell-expected/gen_tests.py`.
Do not edit it by hand: change the `.ghci` scripts there, rerun them against the
Haskell library and rerun the generator.

Every `#guard` calls a Lean function on the arguments a Haskell run printed and
compares the whole result with the result that run printed. The comment above a
`#guard` names its block in the output file (`solver.out`, `functions.out` or
`fuel.out`) by label. "spec N" is the line of `TwoPhaseSpec.hs` a case is taken
from; a case without one is new here.

The Haskell has no fuel. The tests pass 1000, except under "Fuel", where the
amount is the largest pivot number the Haskell logged for that run.
-/

namespace Linear.Simplex.Test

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
    == .ok (.optimal (varLitMap [(1, 3), (4, 3)]))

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
    == .ok (.optimal (varLitMap [(1, 1), (6, 1)]))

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

end Linear.Simplex.Test
