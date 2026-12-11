#!/usr/bin/env python3
"""Final review, point 5: findings 1 to 7 and P2 of docs/process/proof-bland/review-round1.md
are in the files as proposed.

For each item: the text the review proposes must occur in the file at HEAD, and the text it
replaces must not, both compared after joining lines and squeezing spaces (the proposals are
rewrapped in the files). Reads the files with `git show HEAD:`.

    python3 docs/process/proof-total/review-scratch/check_comment_fixes.py
"""
import re
import subprocess
import sys


def show(path, rev="HEAD"):
    return subprocess.run(["git", "show", f"{rev}:{path}"], check=True, capture_output=True,
                          text=True).stdout


def norm(s):
    return re.sub(r"\s+", " ", s).strip()


P = "Linear/Simplex/Proofs/"
ITEMS = [
    ("finding 1", P + "SimplexPivotTermination.lean",
     ["`2 ^ N` is a bound for the proof, not a cost: it counts every set of variables below "
      "`N` as a possible basis. -/"],
     ["6.96 million", "longest run made 13 pivots", "In the evaluation made for the review"]),
    ("finding 2", P + "MapLemmas.lean",
     ["* Signs of a product on `Rat`: a positive number times a negative one is not positive, "
      "and a positive product whose first factor is not positive has two negative factors. "
      "Not about a stand-in; the termination proof reads the sign of a product of two "
      "coefficients, and `grind` does not decide it. * `signum`:",
      "compares quotients, and core has only the strict forms. * Signs of a product on `Rat`"],
     []),
    ("finding 3", P + "Bland.lean",
     ["`c_e = c*_e + Σ_{i ∈ B} c*_i a_ie` for `e` not basic in `d₁`, which is the case the "
      "argument uses (for a basic `e` the theorem holds without the term `c*_e`). The proof "
      "evaluates"],
     ["`c_e = c*_e + Σ_{i ∈ B} c*_i a_ie`. The proof"]),
    ("finding 4", P + "Bland.lean",
     ["proves that the answers of the loop are true and never uses that the least variable "
      "was chosen, in either selection. This file"],
     ["never uses which variable was chosen"]),
    ("finding 5", P + "Bland.lean",
     ["iteration; in a run they are `E k` and `L k`. In items 1 and 2, `t` is a number, the "
      "parameter of a ray or the length of a step, as in `Proofs/Dict.lean`; it is not the "
      "variable `t` of the argument above."],
     []),
    ("finding 6", P + "Bland.lean",
     ["iteration; after them no proof of this file mentions `simplexPivot.ratioTest`, "
      "`minKey?` or `pivot`. -/"],
     ["after them no proof mentions"]),
    ("finding 7", P + "SimplexPivotTermination.lean",
     ["is not in the statement. Both theorems are also stated with `Dict.Feasible` "
      "(`Proofs/Feasible.lean`), which is written with `Dict.WellFormed` (`Proofs/Dict.lean`) "
      "and `coeff` (`Proofs/LinearExpr.lean`). A reader of either theorem has to read those "
      "three; they are not definitions of this file. `VarsBelow` is about keys"],
     []),
    ("P2, first", P + "SimplexPivot.lean",
     ["for the truth of an answer. One fact is stated for the termination proof all the same, "
      "because it comes out of the proofs here: the tie-break of the ratio test (the last "
      "conjunct of `ratioTest_eq_some`), which `Proofs/Bland.lean` uses. The last conjunct of "
      "`simplexPivot_step` says that the objective constant does not decrease. The "
      "termination proof does not use it: it needs by how much the constant grows, and takes "
      "that from `pivot_constant` (`PivotStep.constants`). ## Conventions"],
     ["Two facts are stated"]),
    ("P2, second", P + "SimplexPivot.lean",
     ["The loop theorems and the termination proof use the first three, and "
      "`simplexPivot_error` uses the row of the fourth. That the constant did not decrease is "
      "used by no later proof. -/ theorem simplexPivot_step"],
     ["The fourth is for the termination proof"]),
    ("P3, code block", P + "Termination.lean",
     ["Correct solve theorem solve_terminates : Terminates solve theorem solve_correct : "
      "Correct solve ```",
      "The hypothesis is written with three definitions of the proof files: `Dict.Feasible` "
      "(`Proofs/Feasible.lean`), `Dict.WellFormed` (`Proofs/Dict.lean`) and `coeff` "
      "(`Proofs/LinearExpr.lean`). A reader of the two conditional theorems has to read "
      "those; they leave the statement when the hypothesis is proved."],
     ["not proved in this development yet", "leaves one open", "whose hypothesis is open"]),
    ("Sound.lean sentence", P + "Sound.lean",
     ["it answers every problem with some fuel (`solve_terminates`), because `simplexPivot` "
      "stops (`Proofs/SimplexPivotTermination.lean`)."],
     ["which is not proved yet"]),
    ("sanity file sentence", "Linear/Simplex/SpecTerminationSanity.lean",
     ["It adds nothing to the specification. One construction of it is used by a solver: the "
      "port's total solver is `totalByDoubling` applied to `solve` (`Solver/Total.lean`). "
      "Every statement below"],
     ["and no solver depends on it"]),
]

bad = 0
for name, path, present, absent in ITEMS:
    text = norm(show(path))
    miss = [p for p in present if norm(p) not in text]
    left = [a for a in absent if norm(a) in text]
    ok = not miss and not left
    bad += 0 if ok else 1
    print(f"{name:22s} {path.split('/')[-1]:32s} {'as proposed' if ok else 'NOT AS PROPOSED'}")
    for m in miss:
        print("    missing:", m[:100])
    for a in left:
        print("    still there:", a[:100])

# what the previous review proves by a line number: the dropped conjunct and its one use
sp = show(P + "SimplexPivot.lean")
print("\n`simplexPivot_error` is in SimplexPivot.lean:", "theorem simplexPivot_error" in sp)
print("`pivot_constant` and `PivotStep.constants` exist:",
      any("theorem pivot_constant" in show(P + f) for f in ("Pivot.lean", "SimplexPivot.lean",
                                                             "Bland.lean")),
      "theorem PivotStep.constants" in show(P + "Bland.lean"))
sys.exit(1 if bad else 0)
