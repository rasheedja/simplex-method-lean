#!/usr/bin/env python3
"""Writes Test/Total.lean from guards of Test/TwoPhase.lean.

Each chosen guard is a `twoPhaseSimplex` guard of Test/TwoPhase.lean. It is
copied with three textual changes and no other:

  * `twoPhaseSimplex` becomes `twoPhaseSimplexTotal`;
  * the fuel argument `1000` is dropped;
  * `== .ok <result>` becomes `== <result>`.

So the arguments and the expected `SimplexResult` are the bytes of
Test/TwoPhase.lean; nothing is recomputed, and Lean is not run here.

    python3 docs/process/proof-total/gen_total_tests.py           # write
    python3 docs/process/proof-total/gen_total_tests.py --check   # compare only

Run from the repository root. `--check` exits 1 if Test/Total.lean differs
from what this script would write.
"""

import sys

SOURCE = "Test/TwoPhase.lean"
TARGET = "Test/Total.lean"

# (section heading, labels of Test/TwoPhase.lean)
GROUPS = [
    ("Bland's rule: the cycling LP", ["bland-1"]),
    ("Optimal", ["simple-1", "made-easy-p50-1", "polypaver-1"]),
    ("Infeasible", ["infeasible-1", "infeasible-4"]),
    ("Unbounded", ["made-easy-p50-3"]),
    ("Artificial variables", ["made-easy-p49-1", "two-phase-3", "artificial-1",
                              "zero-objective-1"]),
    ("Several objectives, and none", ["objectives-1", "objectives-5", "objectives-2",
                                      "empty-7"]),
    ("The transforms: shift, split, fix, upper bound, and all at once",
     ["shift-1", "split-1", "fix-1", "upper-3", "mixed-6"]),
]

HEADER = '''import Linear.Simplex.Solver.Total
import Test.Support

/-!
# Tests for `Linear.Simplex.Solver.Total`

This file is written by `docs/process/proof-total/gen_total_tests.py`. Do not
edit it by hand: change the list of labels there and rerun it.

Every `#guard` runs `twoPhaseSimplexTotal`, the solver without fuel, and
compares the whole result with a result the Haskell library printed. Each one
is a `twoPhaseSimplex` guard of `Test/TwoPhase.lean`, under the same label,
with three changes: the function, no fuel argument, and no `.ok` around the
expected result. The arguments and the expected values are copied from there
by the script, not recomputed. `Test/TwoPhase.lean` says where each Haskell
run is recorded.

That the two functions agree is a theorem (`twoPhaseSimplexTotal_agrees`), so
these tests add no fact about the results. What they show is that the total
solver can be run, and returns these results when it is.
-/

namespace Linear.Simplex.Test
'''

FOOTER = "\nend Linear.Simplex.Test\n"


def blocks(text):
    """label -> the lines of its block, from the comment line to the last line."""
    found = {}
    lines = text.split("\n")
    i = 0
    while i < len(lines):
        line = lines[i]
        if line.startswith("-- ") and " (`" in line and i + 1 < len(lines) \
                and lines[i + 1] == "#guard":
            label = line[3:].split(" ", 1)[0]
            j = i
            while j < len(lines) and lines[j] != "":
                j += 1
            assert label not in found, label
            found[label] = lines[i:j]
            i = j
        else:
            i += 1
    return found


def convert(label, block):
    assert block[1] == "#guard", label
    out = [block[0], block[1]]
    rest = block[2:]
    # the call: on one line with its arguments, or one argument per line
    if rest[0] == "  twoPhaseSimplex":
        assert rest[1] == "      1000", (label, rest[1])
        out.append("  twoPhaseSimplexTotal")
        rest = rest[2:]
    else:
        prefix = "  twoPhaseSimplex 1000 "
        assert rest[0].startswith(prefix), (label, rest[0])
        out.append("  twoPhaseSimplexTotal " + rest[0][len(prefix):])
        rest = rest[1:]
    # the comparison: exactly one line `    == .ok...`
    marks = [k for k, line in enumerate(rest) if line.startswith("    == ")]
    assert len(marks) == 1, (label, marks)
    k = marks[0]
    line = rest[k]
    assert line == "    == .ok" or line.startswith("    == .ok "), (label, line)
    rest[k] = "    ==" + line[len("    == .ok"):]
    for line in rest[:k] + rest[k + 1:]:
        assert "twoPhaseSimplex" not in line and ".ok" not in line and "==" not in line, \
            (label, line)
    return out + rest


def generate():
    source = blocks(open(SOURCE, encoding="utf-8").read())
    parts = [HEADER]
    seen = set()
    for heading, labels in GROUPS:
        parts.append(f"\n/-! ## {heading} -/\n")
        for label in labels:
            assert label not in seen, label
            seen.add(label)
            parts.append("\n" + "\n".join(convert(label, list(source[label]))) + "\n")
    parts.append(FOOTER)
    return "".join(parts), len(seen)


def main():
    text, count = generate()
    if "--check" in sys.argv[1:]:
        same = open(TARGET, encoding="utf-8").read() == text
        print(f"{TARGET}: {count} guards, {'identical to' if same else 'DIFFERS from'} "
              f"the generator's output")
        sys.exit(0 if same else 1)
    open(TARGET, "w", encoding="utf-8").write(text)
    print(f"wrote {TARGET}: {count} guards")


if __name__ == "__main__":
    main()
