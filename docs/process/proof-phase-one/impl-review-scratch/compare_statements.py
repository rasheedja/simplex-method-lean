"""Reviewer's check: every declaration of the planner's scratch (`scratch/All.lean`, Parts 0 to 5)
and every `theorem` printed in `plan.md` against the library text, by name.

Run from the worktree root:

    python3 docs/process/proof-phase-one/impl-review-scratch/compare_statements.py

A statement is the text from the keyword to the first `:=` outside every bracket (`where` for a
structure), with white space collapsed. Prints, per name: SAME, DIFFERENT (both texts), or MISSING.
Section `variable` binders are not expanded, so DIFFERENT has to be read by hand.
"""
import re, glob, sys

LIB = sorted(glob.glob("Linear/Simplex/Proofs/*.lean"))
SCRATCH = "docs/process/proof-phase-one/scratch/All.lean"
PLAN = "docs/process/proof-phase-one/plan.md"
REVIEW = "docs/process/proof-phase-one/plan-review-round1.md"

def strip_comments(t):
    out, i, depth = [], 0, 0
    while i < len(t):
        if t.startswith("/-", i):
            depth += 1; i += 2; continue
        if t.startswith("-/", i) and depth:
            depth -= 1; i += 2; continue
        if depth:
            if t[i] == "\n": out.append("\n")
            i += 1; continue
        if t.startswith("--", i):
            while i < len(t) and t[i] != "\n": i += 1
            continue
        out.append(t[i]); i += 1
    return "".join(out)

DECL = re.compile(r"^(theorem|def|abbrev|structure) (\S+)", re.M)

def statements(text):
    text = strip_comments(text)
    res = {}
    for m in DECL.finditer(text):
        kind, name = m.group(1), m.group(2)
        i, depth = m.end(), 0
        while i < len(text):
            ch = text[i]
            if ch in "([{⟨": depth += 1
            elif ch in ")]}⟩": depth -= 1
            elif depth == 0 and text.startswith(":=", i): break
            elif depth == 0 and kind == "structure" and text.startswith(" where", i): break
            elif text.startswith("\ntheorem ", i) or text.startswith("\n```", i): break
            i += 1
        res.setdefault(name, []).append(" ".join((kind + " " + name + text[m.end():i]).split()))
    return res

lib = {}
for f in LIB:
    for n, ss in statements(open(f, encoding="utf8").read()).items():
        lib.setdefault(n, []).extend((f.split("/")[-1], s) for s in ss)

def lean_blocks(md):
    return "\n".join(re.findall(r"```lean\n(.*?)```", md, flags=re.S))

def report(title, src):
    print("=" * 8, title)
    same = diff = missing = 0
    for name, ss in src.items():
        if name not in lib:
            missing += 1; print("MISSING  ", name); continue
        libtexts = [s for _, s in lib[name]]
        if any(s in libtexts for s in ss):
            same += 1; continue
        diff += 1
        print("DIFFERENT", name, "(" + lib[name][0][0] + ")")
        print("    source :", ss[0])
        print("    library:", libtexts[0])
    print(f"-- {same} same, {diff} different, {missing} missing, of {len(src)}")

scratch = open(SCRATCH, encoding="utf8").read()
scratch = scratch[:scratch.index("/-! # Part 6")]
report("scratch/All.lean (before Part 6) against the library", statements(scratch))
report("plan.md Lean blocks against the library", statements(lean_blocks(open(PLAN, encoding="utf8").read())))
report("plan-review-round1.md Lean blocks against the library",
       statements(lean_blocks(open(REVIEW, encoding="utf8").read())))
