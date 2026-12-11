#!/usr/bin/env python3
"""Implementation review, point 2 (kernel level). Writes two files that print the same dump
(see Dump.lean.in) of the 50 declarations of the scratch:

  DumpScratch.lean  the planner's scratch/Bland.lean, verbatim after its import line, then
                    the dump. Compile where the scratch still compiles, the base of the
                    branch (worktree lean-sound, proof/sound d9a5086).
  DumpLibrary.lean  `import Linear`, then the dump. Compile in a tree at the reviewed commit.

The two outputs are then compared with `cmp`. Run from anywhere."""
import re
from pathlib import Path
here = Path(__file__).resolve().parent
bland = (here.parent / "scratch/Bland.lean").read_text()
first, rest = bland.split("\n", 1)
assert first == "import Linear.Simplex.Proofs.SimplexPivot"
# the scratch ends with an `example` and four `#print axioms`; keep them out of the dump's output
body, sep, tail = rest.partition("\nend Linear.Simplex\n")
assert sep and "#print axioms" in tail and "theorem" not in tail and "def " not in tail
code = re.sub(r"/-[!-].*?-/", "", body, flags=re.S)
names = re.findall(r"^(?:theorem|def) (\S+)", code, flags=re.M)
assert len(names) == 50 and len(set(names)) == 50, len(names)
dump = (here / "Dump.lean.in").read_text().replace(
    "NAMES", ",\n".join(f"  `Linear.Simplex.{n}" for n in names))
(here / "DumpScratch.lean").write_text("import Lean\nimport Linear\n" + body + sep + dump)
(here / "DumpLibrary.lean").write_text("import Lean\nimport Linear\n" + dump)
print("names:", len(names))
