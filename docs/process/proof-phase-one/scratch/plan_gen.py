"""Writes plan.md from plan.template.md: `@@name@@` becomes the statement of `name` as it stands
in scratch/All.lean, `@L:name@` its line number. Run from the worktree root, after assemble.py:

    python3 docs/process/proof-phase-one/scratch/plan_gen.py
"""
import re, sys
sys.path.insert(0, "docs/process/proof-phase-one/scratch")
import plan_extract as extract
t = open("docs/process/proof-phase-one/scratch/plan.template.md").read()
missing = []
def sub_stmt(m):
    name = m.group(1)
    try:
        return extract.stmt(name)
    except AssertionError as e:
        missing.append(name); return "<<MISSING " + name + ">>"
def sub_line(m):
    name = m.group(1)
    try:
        return str(extract.line(name))
    except AssertionError:
        missing.append(name); return "?"
t = re.sub(r"@@([^@\n]+)@@", sub_stmt, t)
t = re.sub(r"@L:([^@\n]+)@", sub_line, t)
open("docs/process/proof-phase-one/plan.md", "w").write(t)
print("missing:", missing)
print(len(t.split("\n")), "lines")
