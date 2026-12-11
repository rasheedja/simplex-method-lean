#!/usr/bin/env python3
"""The amendment's edits to the ghci scripts that record the Haskell runs: scripts_amend.py <haskell-expected dir>.
Applies on top of scripts_c3.py."""
import pathlib, sys
here = pathlib.Path(sys.argv[1])

def edit(name, pairs):
    p = here / name
    s = p.read_text()
    for old, new in pairs:
        assert s.count(old) == 1, (name, s.count(old), old[:70])
        s = s.replace(old, new)
    p.write_text(s)

edit("solver.ghci", [
('''phases "reserved-8" "the same with artificial variables"
  [GEQ (M.singleton 1 1) 1, LEQ (M.singleton 1 1) 5]
  [Max (M.fromList [(1, 1), (7, -1)]), Min (M.fromList [(1, 1), (7, 1)])]
:}
''', '''phases "reserved-8" "the same with artificial variables"
  [GEQ (M.singleton 1 1) 1, LEQ (M.singleton 1 1) 5]
  [Max (M.fromList [(1, 1), (7, -1)]), Min (M.fromList [(1, 1), (7, 1)])]
:}
:{
phases "reserved-9" "a key with coefficient 0 on the slack variable's id or on the objective variable's id is accepted"
  [LEQ (M.singleton 1 1) 5]
  [Max (M.fromList [(1, 1), (2, 0)]), Min (M.fromList [(1, -1), (3, 0)])]
:}
:{
phases "reserved-10" "keys with coefficient 0 on every kind of allocated id, with artificial variables"
  [GEQ (M.singleton 1 1) 1, LEQ (M.singleton 1 1) 5]
  [Min (M.fromList [(1, 1), (2, 0), (3, 0), (4, 0), (5, 0)]), Max (M.fromList [(1, 1), (4, 0)])]
:}
'''),
])

edit("errors.ghci", [
('''optimizeError "error-optimize-4" "a key with coefficient 0 counts" (Max (M.fromList [(1, 1), (2, 0)])) slackOnly
''', '''optimizeError "error-optimize-4" "a nonzero coefficient on the objective variable's id, next to a key with coefficient 0 on the slack variable's id" (Max (M.fromList [(1, 1), (2, 0), (3, 1)])) slackOnly
'''),
])
