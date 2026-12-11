"""Writes docs/process/proof-sound/plan.md from scratch/plan.template.md.

A template line `@stmt NAME` becomes the doc comment and the statement of the theorem NAME,
copied from scratch/All.lean, followed by its line number there. A statement runs from
`theorem` to the first `:=` (or `where`) that is outside every bracket, so a `:=` inside a
structure literal does not end it. After writing, the script checks the plan:

* every statement it copied has balanced brackets and is followed in All.lean by `:=`/`where`;
* every theorem of the three new parts is in the plan, and nothing is in it twice.

Run from the lean-sound worktree root, after assemble.py:

    python3 docs/process/proof-sound/scratch/plan_gen.py
"""
import re, sys
HERE = "docs/process/proof-sound/scratch/"
src = open(HERE + "All.lean").read()
OPEN, CLOSE = "([{⟨", ")]}⟩"

def statement(name):
    hits = [m.start() for m in re.finditer(r"^theorem " + re.escape(name) + r"(?=[\s({])", src, re.M)]
    assert len(hits) == 1, (name, hits)
    i = hits[0]
    depth, j = 0, i
    while True:
        ch = src[j]
        if ch in OPEN: depth += 1
        elif ch in CLOSE: depth -= 1
        elif depth == 0 and src.startswith(":=", j): break
        elif depth == 0 and src.startswith(" where\n", j): break
        j += 1
        assert j < i + 4000, name
    stmt = src[i:j].rstrip()
    # the doc comment directly above
    head = src[:i].rstrip("\n")
    doc = ""
    if head.endswith("-/"):
        k = head.rindex("/--")
        if "-/" not in head[k:-2]:
            doc = head[k:] + "\n"
    line = src[:i].count("\n") + 1
    return doc, stmt, line

def balanced(s):
    d = 0
    for ch in s:
        if ch in OPEN: d += 1
        elif ch in CLOSE: d -= 1
        if d < 0: return False
    return d == 0

out, used = [], []
for l in open(HERE + "plan.template.md").read().split("\n"):
    m = re.fullmatch(r"@stmt (\S+)", l)
    if not m:
        out.append(l); continue
    doc, stmt, line = statement(m.group(1))
    assert balanced(stmt), m.group(1)
    used.append(m.group(1))
    out.append(f"{doc}{stmt}\n-- scratch/All.lean:{line}")
plan = "\n".join(out)
open("docs/process/proof-sound/plan.md", "w").write(plan)

# checks
norm = lambda s: re.sub(r"\s+", " ", s).strip()
srcn = norm(src)
for name in used:
    _, stmt, _ = statement(name)
    assert norm(stmt) + " :=" in srcn or norm(stmt) + " where" in srcn, name
    assert plan.count(stmt) == 1, ("twice or missing in plan", name)
new = []
for p in ["PhaseTwo.lean.in", "Sound.lean.in", "Termination.lean.in"]:
    new += re.findall(r"^theorem (\S+)", open(HERE + p).read(), re.M)
missing = [n for n in new if n not in used]
extra = [n for n in used if n not in new]
assert len(used) == len(set(used)), "a statement is in the template twice"
print("statements copied:", len(used), "| theorems of the new parts:", len(new))
print("in the new parts but not in the plan:", missing)
print("in the plan but not of the new parts (phase one, as its library states them):", extra)
assert not missing
print("plan lines:", plan.count("\n") + 1)
