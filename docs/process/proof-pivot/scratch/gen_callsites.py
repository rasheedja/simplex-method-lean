"""Writes CallSites.lean: CallSitesHeader.lean.in followed by every `twoPhaseSimplex`
case of Test/TwoPhase.lean. Run from the worktree root:

    python3 docs/process/proof-pivot/scratch/gen_callsites.py
"""
import re

HERE = "docs/process/proof-pivot/scratch/"
tests = open("Test/TwoPhase.lean").read()
header = open(HERE + "CallSitesHeader.lean.in").read()

# Every `#guard` whose left-hand side is a call of `twoPhaseSimplex`: the arguments are the
# text up to the `==` line.
blocks = re.findall(r"^#guard\n  twoPhaseSimplex\b(.*?)\n    == ", tests, flags=re.S | re.M)

EXTRA = """/-- Not from the test file: systems that end phase one with artificial variables basic at 0. -/
def extraCases : List Case :=
  let nn (vars : List Var) : VarDomainMap := varDomainMap (vars.map fun v => (v, ⟨some 0, none⟩))
  [ c 1000 (nn [1, 2]) [.max (varLitMap [(1, 1)])]
      [.eq (varLitMap [(1, 1), (2, 1)]) 0, .eq (varLitMap [(1, 1), (2, -1)]) 0]
  , c 1000 (nn [1, 2, 3]) [.max (varLitMap [(3, 1)]), .min (varLitMap [(1, 1), (2, 2)])]
      [.eq (varLitMap [(1, 1), (2, 1), (3, 1)]) 0, .eq (varLitMap [(1, 2), (2, 2), (3, 2)]) 0]
  , c 1000 (nn [1, 2, 3]) [.max (varLitMap [(1, 1), (2, 1), (3, 1)])]
      [ .eq (varLitMap [(1, 1), (2, -1)]) 0, .eq (varLitMap [(2, 1), (3, -1)]) 0
      , .eq (varLitMap [(1, 1), (3, -1)]) 0, .leq (varLitMap [(1, 1)]) 4 ]
  , c 1000 (nn [1, 2]) [.max (varLitMap [(1, 1)]), .min (varLitMap [(2, 1)])]
      [ .eq (varLitMap [(1, 1), (2, 1)]) 2, .eq (varLitMap [(1, 2), (2, 2)]) 4
      , .geq (varLitMap [(1, 1)]) 1 ]
  , c 1000 (nn [1, 2, 3, 4]) [.min (varLitMap [(1, 1), (4, 1)])]
      [ .eq (varLitMap [(1, 1), (2, -1), (3, 1)]) 0, .eq (varLitMap [(1, -1), (2, 1), (4, 1)]) 0
      , .eq (varLitMap [(3, 1), (4, 1)]) 0, .geq (varLitMap [(1, 1), (2, 1)]) 2 ]
  , c 1000 (nn [1, 2, 3]) [.max (varLitMap [(1, 1), (2, -1)])]
      [ .eq (varLitMap [(1, 1), (2, 1), (3, -2)]) 0, .eq (varLitMap [(1, 3), (2, -1), (3, -2)]) 0
      , .eq (varLitMap [(1, 2), (2, -1), (3, -1)]) 0, .leq (varLitMap [(3, 1)]) 5 ]
  , c 1000 (varDomainMap []) [.max (varLitMap [(1, 1)]), .min (varLitMap [(2, 1)])]
      [ .eq (varLitMap [(1, 1), (2, 1)]) 0, .eq (varLitMap [(1, 1), (2, 1), (3, 0)]) 0
      , .leq (varLitMap [(1, 1), (2, -1)]) 3, .geq (varLitMap [(1, 1), (2, -1)]) (-3) ]
  , c 1000 (nn [1, 2, 3]) [.max (varLitMap [(2, 1)])]
      [ .eq (varLitMap [(1, 1), (2, 1)]) 0, .eq (varLitMap [(1, 1), (3, 1)]) 0
      , .eq (varLitMap [(2, 1), (3, -1)]) 0, .eq (varLitMap [(1, 2), (2, 1), (3, 1)]) 0 ]
  ]

#eval extraCases.foldl runCase {}
"""

out = [header]
out.append(f"/-- The {len(blocks)} `twoPhaseSimplex` cases of `Test/TwoPhase.lean`. -/")
out.append("def cases : List Case :=")
for i, args in enumerate(blocks):
    lead = "  [ " if i == 0 else "  , "
    out.append(f"{lead}(c{args})")
out.append("  ]")
out.append("")
out.append("#eval cases.foldl runCase {}")
out.append("")
out.append(EXTRA)
out.append("")
out.append("end CallSites")
open(HERE + "CallSites.lean", "w").write("\n".join(out) + "\n")
print(len(blocks), "cases")
