#!/bin/sh
# Reviewer's check. Run from the lean-sound worktree root, after the planner's
# make_prelude.py and assemble.py:
#   sh docs/process/proof-sound/review-scratch/make_check.sh
#   nix develop -c lake env lean docs/process/proof-sound/review-scratch/Check.lean
# Check.lean is the planner's All.lean with `import Lean` added (for the two commands of
# Deps.lean.in) and Deps.lean.in appended. Line numbers shift by one against All.lean.
R=docs/process/proof-sound/review-scratch
{ echo "import Lean"; cat docs/process/proof-sound/scratch/All.lean "$R/Deps.lean.in"; } > "$R/Check.lean"
