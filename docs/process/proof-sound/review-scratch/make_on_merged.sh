#!/bin/sh
# Reviewer's check: the planner's three parts, unchanged, against the REAL libraries: the
# transforms base (c3f0752) merged with phase one as committed (969ac82). No prelude, no
# PhaseOneLib part. Run from the lean-sound worktree root; compile OnMerged.lean in a tree that
# has both libraries built (the reviewer used a throwaway copy outside the repository; see
# plan-review-round1.md, point 1).
R=docs/process/proof-sound/review-scratch
S=docs/process/proof-sound/scratch
{ printf 'import Lean\nimport Linear\n\nset_option autoImplicit false\n'
  cat "$S/PhaseTwo.lean.in" "$S/Sound.lean.in" "$S/Termination.lean.in" "$S/Axioms.lean.in" \
      "$R/OnMergedTail.lean.in"; } > "$R/OnMerged.lean"
