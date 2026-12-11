#!/usr/bin/env python3
"""The edits of change 3 to the ghci scripts that record the Haskell runs: scripts_c3.py <haskell-expected dir>."""
import pathlib, sys
here = pathlib.Path(sys.argv[1])

p = here / "solver.ghci"
s = p.read_text()
old = '''phases "reserved-2" "without the reservation the slack variable takes the objective's id"
  [LEQ (M.singleton 1 1) 1]
  [Max (M.fromList [(1, 1), (2, 1)])]
:}
'''
new = '''phases "reserved-2" "without the reservation the slack variable takes the objective's id (phase two then rejects the objective: error-optimize-1 of errors.ghci)"
  [LEQ (M.singleton 1 1) 1]
  []
:}
:{
phases "reserved-7" "an objective variable that is in no constraint and is none of the allocated ids is a free non-negative column"
  [LEQ (M.singleton 1 1) 5]
  [Max (M.singleton 7 1), Min (M.singleton 7 1), Max (M.fromList [(1, 1), (7, -1)])]
:}
:{
phases "reserved-8" "the same with artificial variables"
  [GEQ (M.singleton 1 1) 1, LEQ (M.singleton 1 1) 5]
  [Max (M.fromList [(1, 1), (7, -1)]), Min (M.fromList [(1, 1), (7, 1)])]
:}
'''
assert s.count(old) == 1
p.write_text(s.replace(old, new))

p = here / "errors.ghci"
s = p.read_text()
s = s.replace('''-- Expected values for Test/TwoPhase.lean: the three `error` sites that can be
-- reached from ghci (review round 1, finding 2).''', '''-- Expected values for Test/TwoPhase.lean: the four `error` sites that can be
-- reached from ghci (review round 1, finding 2, and the check of the objective
-- in optimizeFeasibleSystem).''')
assert "the four `error` sites" in s
s = s.rstrip("\\n") + '''
:{
slackOnly :: FeasibleSystem
slackOnly = FeasibleSystem (M.fromList [(2, DictValue (M.fromList [(1, -1)]) 1)]) [2] [] 3

withArtificial :: FeasibleSystem
withArtificial = FeasibleSystem (M.fromList [(1, DictValue (M.fromList [(2, 1)]) 1), (4, DictValue (M.fromList [(2, 0)]) 0)]) [2] [3] 4

optimizeError :: String -> String -> ObjectiveFunction -> FeasibleSystem -> IO ()
optimizeError label description objective feasible =
  errorBlock label description "optimizeFeasibleSystem" [show objective, show feasible] (runNoLoggingT (optimizeFeasibleSystem objective feasible))
:}
putStrLn "## optimizeFeasibleSystem rejects an objective that mentions an id phase one allocated"
optimizeError "error-optimize-1" "a slack variable's id: the system of reserved-2a, found without reserving the objective's x2" (Max (M.fromList [(1, 1), (2, 1)])) slackOnly
optimizeError "error-optimize-2" "the objective variable's id" (Max (M.singleton 3 1)) slackOnly
optimizeError "error-optimize-3" "an artificial variable's id, which is no longer in the dictionary" (Min (M.singleton 3 1)) withArtificial
optimizeError "error-optimize-4" "a key with coefficient 0 counts" (Max (M.fromList [(1, 1), (2, 0)])) slackOnly
'''
p.write_text(s)
