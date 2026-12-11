"""Writes scratch/All.lean from the parts, in order. Scratch files cannot import one another.
Run from the lean-sound worktree root:

    python3 docs/process/proof-sound/scratch/make_prelude.py     # once; writes Prelude.lean.in
    python3 docs/process/proof-sound/scratch/assemble.py
    nix develop -c lake env lean docs/process/proof-sound/scratch/All.lean
"""
import os
HERE = "docs/process/proof-sound/scratch/"
PARTS = ["Prelude.lean.in", "PhaseOneLib.lean.in", "PhaseTwo.lean.in", "Sound.lean.in",
         "Termination.lean.in", "Axioms.lean.in"]
out, start = [], 1
for p in PARTS:
    if not os.path.exists(HERE + p):
        continue
    text = open(HERE + p).read()
    print(f"{p}: starts at line {start}, {text.count(chr(10))} lines")
    out.append(text)
    start += text.count("\n")
open(HERE + "All.lean", "w").write("".join(out))
