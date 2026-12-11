"""Writes scratch/Prelude.lean.in: phase one as its planner proved it, for use until the
phase-one library is underneath this branch.

Source: `docs/process/proof-phase-one/scratch/All.lean` of the phase-one worktree, pinned at
commit 576da6f, up to (not including) its Part 6. Changes, all mechanical:

* the field `objective_not_key` is renamed `coeff_objective_eq_zero` (phase-one plan,
  Revision 2 item 2; the committed `PhaseOneDefs.lean` has that name);
* five theorems whose final library statements differ from the scratch ones get a prime, so
  that `PhaseOneLib.lean.in` can state them under their library names;
* the `#print axioms` lines are dropped.

Run from the lean-sound worktree root:

    python3 docs/process/proof-sound/scratch/make_prelude.py
"""
import re, subprocess

PHASE_ONE = "/Users/junaid/Documents/personal/git/simplex-worktrees/lean-phase-one"
SRC = "docs/process/proof-phase-one/scratch/All.lean"
src = subprocess.run(["git", "-C", PHASE_ONE, "show", "576da6f:" + SRC],
                     check=True, capture_output=True, text=True).stdout
cut = src.index("/-! # Part 6: consumer check")
src = src[:cut]
src = re.sub(r"open Linear\.Simplex in\n#print axioms \S+\n", "", src)
src = src.replace("objective_not_key", "coeff_objective_eq_zero")
for name in ["findFeasibleSolutionReserving_none", "findFeasibleSolutionReserving_some",
             "findFeasibleSolutionReserving_error",
             "findFeasibleSolutionReserving_objective_mem_iff", "phaseOneFinish_error",
             "phaseOneStart_ok", "phaseOneStart_spec"]:
    src, n = re.subn(r"\b" + name + r"\b(?!')", name + "'", src)
    assert n >= 1, name
open("docs/process/proof-sound/scratch/Prelude.lean.in", "w").write(src.rstrip() + "\n")
print("prelude lines:", src.count("\n"))
