#!/usr/bin/env python3
"""Reviewer's check for point 1 of plan-review-round1.md: the hypothesis-free composition.

Writes two files, each the planner's `scratch/Bland.lean` (unchanged, without its import
line) followed by `Tail.lean.in` (`solve_correct`, the total solver, the dependency walk):

  A. <lean-sound>/docs/process/proof-sound/review-scratch/SolveCorrect.lean
     `import Linear`, then the soundness development as its reviewer left it
     (`review-scratch/Revision2.lean`, without its header and its four closing lines), then
     Bland, then the tail. Compile on the merged library, branch `proof/phase-one`:

       cd <lean-phase-one> && nix develop -c lake env lean <path to SolveCorrect.lean>

  B. review-scratch/SolveCorrectOnSoundLibrary.lean (next to this script)
     `import Linear`, then Bland, then the tail: for a tree whose library already has
     `Proofs/PhaseTwo.lean`, `Sound.lean` and `Termination.lean` (the `proof/sound`
     worktree, where they are being written). Compile there:

       cd <lean-sound> && nix develop -c lake env lean <path to SolveCorrectOnSoundLibrary.lean>

Run from anywhere.
"""
from pathlib import Path

here = Path(__file__).resolve().parent
worktrees = here.parents[4]          # .../simplex-worktrees
sound_check = worktrees / "lean-sound/docs/process/proof-sound/review-scratch"

bland = (here.parent / "scratch/Bland.lean").read_text()
first, rest = bland.split("\n", 1)
assert first == "import Linear.Simplex.Proofs.SimplexPivot", first
assert "import " not in rest.split("namespace Linear.Simplex")[1]

tail = (here / "Tail.lean.in").read_text()

rev = (sound_check / "Revision2.lean").read_text().split("\n")
assert rev[0] == "import Linear" and rev[2] == "set_option autoImplicit false", rev[:3]
closing = ["open Linear.Simplex in", "#print axioms solve_sound", "open Linear.Simplex in",
           "#print axioms solve_correct_of_simplexPivot"]
while rev and rev[-1] == "":
    rev.pop()
assert rev[-4:] == closing, rev[-4:]
sound_body = "\n".join(rev[3:-4])

header = "import Lean\nimport Linear\n\nset_option autoImplicit false\n"
banner = ("\n/-! # ===== The planner's scratch/Bland.lean, unchanged apart from its import line"
          " ===== -/\n\n")

a = header + sound_body + "\n" + banner + rest + tail
b = "import Lean\nimport Linear\n" + banner + rest + tail
(sound_check / "SolveCorrect.lean").write_text(a)
(here / "SolveCorrectOnSoundLibrary.lean").write_text(b)
print("A:", sound_check / "SolveCorrect.lean", a.count("\n"), "lines")
print("B:", here / "SolveCorrectOnSoundLibrary.lean", b.count("\n"), "lines")
