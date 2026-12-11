#!/usr/bin/env python3
"""Solver and proof edits for change 1 (phase one's "unbounded" branch is an `impossible` error): lean_c1.py <dir>."""
import pathlib, sys
root = pathlib.Path(sys.argv[1])
MSG = ("findFeasibleSolution: Objective is unbounded in phase one. This should be impossible. "
       "System that could not be pivoted (in Dict form)")

def edit(path, pairs):
    p = root / path
    s = p.read_text()
    for old, new in pairs:
        assert s.count(old) == 1, (path, s.count(old), old[:70])
        s = s.replace(old, new)
    p.write_text(s)

BRANCH_OLD = '''              "findFeasibleSolution: Objective RHS is positive after pivoting. This should be impossible. System without artificial vars (in Dict form)")
    | none => pure none
'''
BRANCH_NEW = '''              "findFeasibleSolution: Objective RHS is positive after pivoting. This should be impossible. System without artificial vars (in Dict form)")
    | none =>
      -- The phase-one objective is minus a sum of non-negative artificial
      -- variables, so it is at most zero and cannot be unbounded.
      throw
        (.impossible
          "%s")
''' % MSG

# the solver, and the copy of its text that the phase-one proofs cut in two
edit("Linear/Simplex/Solver/TwoPhase.lean", [(BRANCH_OLD, BRANCH_NEW)])
edit("Linear/Simplex/Proofs/PhaseOneDefs.lean", [(BRANCH_OLD, BRANCH_NEW)])

edit("Linear/Simplex/Proofs/PhaseOneFinish.lean", [
('''/-- `phaseOneFinish` when `simplexPivot` answered "unbounded": "infeasible".
`IsPhaseOneStart.not_unbounded` shows this does not happen. -/
theorem phaseOneFinish_of_none (hne : start.artificialVars.isEmpty = false)
    (hrun : simplexPivot fuel start.objectiveVar (phase1System start) = .ok none) :
    phaseOneFinish fuel start = .ok none := by
  rw [phaseOneFinish, ite_eq_right (Bool.ne_true_of_eq_false hne)]
  dsimp only
  rw [hrun, ok_bind, pure_eq]
''',
'''/-- `phaseOneFinish` when `simplexPivot` answered "unbounded": an "impossible"
error. `IsPhaseOneStart.not_unbounded` shows this does not happen. -/
theorem phaseOneFinish_of_none (hne : start.artificialVars.isEmpty = false)
    (hrun : simplexPivot fuel start.objectiveVar (phase1System start) = .ok none) :
    phaseOneFinish fuel start
      = .error (.impossible
          "%s") := by
  rw [phaseOneFinish, ite_eq_right (Bool.ne_true_of_eq_false hne)]
  dsimp only
  rw [hrun, ok_bind]
  rfl
''' % MSG),
])
