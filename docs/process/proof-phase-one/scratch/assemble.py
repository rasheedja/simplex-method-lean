"""Writes All.lean: Part0.lean followed by the fragments Part1.lean.in, Part2.lean.in, ...
that exist. Scratch files cannot import one another, so the parts are joined into one file.
Run from the worktree root:

    python3 docs/process/proof-phase-one/scratch/assemble.py
    nix develop -c lake env lean docs/process/proof-phase-one/scratch/All.lean
"""
import os

HERE = "docs/process/proof-phase-one/scratch/"
out = [open(HERE + "Part0.lean").read()]
i = 1
while os.path.exists(HERE + f"Part{i}.lean.in"):
    out.append(open(HERE + f"Part{i}.lean.in").read())
    i += 1
open(HERE + "All.lean", "w").write("\n".join(out))
print("parts:", i)
