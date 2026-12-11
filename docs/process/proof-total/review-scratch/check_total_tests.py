#!/usr/bin/env python3
"""Final review, point 3: every guard of Test/Total.lean is a guard of Test/TwoPhase.lean.

Written without reading the generator's code path: it does not import
gen_total_tests.py. For each `#guard` of Test/Total.lean it takes the guard of
Test/TwoPhase.lean under the same label, cuts both into tokens (so layout does
not matter and every number does), and checks that the first becomes the second
by exactly these edits: the token `twoPhaseSimplex` becomes
`twoPhaseSimplexTotal`, the token `1000` after it goes, and the token `.ok`
after `==` goes. It also reports, for each guard, what the expected value
says (feasible or not, outcomes, artificial variables, number of objectives)
and whether the README's example is one of the guards, byte for byte.

    python3 docs/process/proof-total/review-scratch/check_total_tests.py [<rev>]

Run from the repository root. With <rev>, the files are read with `git show`.
"""

import re
import subprocess
import sys

REV = sys.argv[1] if len(sys.argv) > 1 else None


def read(path):
    if REV:
        return subprocess.run(["git", "show", f"{REV}:{path}"], check=True,
                              capture_output=True, text=True).stdout
    return open(path, encoding="utf-8").read()


TOKEN = re.compile(r"\s+|([A-Za-z_][A-Za-z0-9_'.]*|\.[A-Za-z_][A-Za-z0-9_']*|[0-9]+|:=|==|.)", re.S)


def tokens(text):
    out = []
    for m in TOKEN.finditer(text):
        if m.group(1) is not None:
            out.append(m.group(1))
    return out


def guards(text):
    """label -> (comment lines, guard text). A guard runs from its `#guard` line to the line
    before the next blank line, comment line, `#guard` or section comment. Its comment is the
    run of `-- ` lines just above it, and its label the first word of the first of them; a
    guard with no comment above it takes the label of the guard before it."""
    found = {}
    order = []
    lines = text.split("\n")

    def ends(line):
        return (line.strip() == "" or line.startswith("-- ") or line.startswith("#guard")
                or line.startswith("/-!") or line.startswith("end "))

    i = 0
    while i < len(lines):
        if lines[i] == "#guard" or lines[i].startswith("#guard "):
            c = i
            while c > 0 and lines[c - 1].startswith("-- "):
                c -= 1
            if c < i:
                comment = "\n".join(lines[c:i])
                label = lines[c][3:].split(" ", 1)[0].rstrip(":")
            else:
                # a guard straight after another one: it belongs to the same label
                assert order, i
                comment, label = "", order[-1].split("#")[0]
            j = i + 1
            while j < len(lines) and not ends(lines[j]):
                j += 1
            # one label can head several guards (the fuel cases): number them
            key = label
            k = 2
            while key in found:
                key = f"{label}#{k}"
                k += 1
            found[key] = (comment, "\n".join(lines[i:j]))
            order.append(key)
            i = j
        else:
            i += 1
    return found, order


def main():
    total_text = read("Test/Total.lean")
    two_text = read("Test/TwoPhase.lean")
    total, order = guards(total_text)
    two, _ = guards(two_text)
    n_total = len(re.findall(r"^#guard", total_text, re.M))
    n_two = len(re.findall(r"^#guard", two_text, re.M))
    n_util = len(re.findall(r"^#guard", read("Test/Util.lean"), re.M))
    print(f"guards: Test/Total.lean {n_total}, Test/TwoPhase.lean {n_two}, Test/Util.lean {n_util}")
    assert len(total) == n_total and len(two) == n_two
    bad = 0
    for label in order:
        comment, text = total[label]
        if label not in two:
            print(f"{label}: NO GUARD UNDER THIS LABEL IN Test/TwoPhase.lean")
            bad += 1
            continue
        comment2, text2 = two[label]
        a = tokens(text)
        b = tokens(text2)
        # the three edits, applied to the TwoPhase guard
        assert b[0:2] == ["#", "guard"], b[:3]
        assert b[2] == "twoPhaseSimplex" and b[3] == "1000", (label, b[2:4])
        eq = [k for k, t in enumerate(b) if t == "=="]
        assert len(eq) == 1 and b[eq[0] + 1] == ".ok", (label, eq)
        expect = b[0:2] + ["twoPhaseSimplexTotal"] + b[4:eq[0] + 1] + b[eq[0] + 2:]
        same = a == expect
        same_comment = comment == comment2
        value = a[a.index("==") + 1:]
        text_value = " ".join(value)
        n_obj = text_value.count("objectiveFunction :=")
        feasible = "feasibleSystem := some" in text_value
        optimal = text_value.count(". optimal") + text_value.count(".optimal")
        unbounded = text_value.count(".unbounded")
        art = re.search(r"artificialVars := \[ ([^\]]*)\]", text_value)
        art_n = len([x for x in (art.group(1).split(",") if art else []) if x.strip()])
        print(f"{label}: {'same tokens' if same else 'DIFFERS'}"
              f"{'' if same_comment else ' (COMMENT DIFFERS)'}; "
              f"{len(a)} tokens; {'feasible' if feasible else 'infeasible'}, "
              f"{n_obj} objective result(s), {optimal} optimal, {unbounded} unbounded, "
              f"{art_n} artificial variable(s) left in the system")
        if not same or not same_comment:
            bad += 1
    print(f"guards that are not copies: {bad}")

    readme = read("README.md")
    block = readme.split("```lean\n", 1)[1].split("```", 1)[0]
    hits = [label for label in order if total[label][1] + "\n" == block]
    print(f"README example ({len(block.splitlines())} lines): byte-identical to the guard(s) {hits}")
    sys.exit(1 if bad or len(hits) != 1 else 0)


if __name__ == "__main__":
    main()
