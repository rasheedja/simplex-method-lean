"""Writes review-scratch/ReviewAll.lean: the planner's scratch/All.lean, unchanged, followed by
review-scratch/Review.lean.in. Scratch files cannot import one another. Nothing outside
review-scratch/ is written. Run from the worktree root:

    python3 docs/process/proof-phase-one/review-scratch/assemble.py
    nix develop -c lake env lean docs/process/proof-phase-one/review-scratch/ReviewAll.lean
"""
BASE = "docs/process/proof-phase-one/"
planner = open(BASE + "scratch/All.lean").read()
review = open(BASE + "review-scratch/Review.lean.in").read()
open(BASE + "review-scratch/ReviewAll.lean", "w").write(planner + "\n" + review)
print("planner lines:", planner.count("\n") + 1, "review lines:", review.count("\n") + 1)
