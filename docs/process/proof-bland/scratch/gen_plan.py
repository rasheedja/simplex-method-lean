#!/usr/bin/env python3
"""Generate ../plan.md from plan.md.in and Bland.lean.

The plan must carry every definition and theorem of the scratch proof with its
exact statement. This script copies them out of `Bland.lean`, so that none is
retyped or truncated, and fails if a declaration of the scratch file is listed
twice or not at all.

Markers in `plan.md.in`, each alone on a line:

    {{def: Name}}                 the definition, with its doc comment and body
    {{theorems: Name1, Name2}}    the statements of these theorems, in this order
    {{section: Name}}             the statements of every theorem of that
                                  `section` of the scratch file, with its
                                  `variable` lines; definitions are skipped
    {{lines: Name}}               the number of lines of that section
    {{total}}                     the number of lines of the scratch file

A statement is the text from `theorem` up to the `:=` that ends its signature.
Each is preceded by a comment giving its line in `Bland.lean`.

Run from anywhere: `python3 docs/process/proof-bland/scratch/gen_plan.py`.
"""
import re
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
src_lines = (here / "Bland.lean").read_text().split("\n")
template = (here / "plan.md.in").read_text()

# ---------------------------------------------------------------- parse scratch

decls = {}       # name -> dict(kind, line, text, section)
order = []       # names in file order
sections = {}    # section name -> dict(start, end, items) ; items are names or variable lines

current = None
in_module_doc = False
i = 0
n = len(src_lines)
while i < n:
    line = src_lines[i]
    # a `/-! … -/` block is prose: the header quotes the main theorem
    if line.startswith("/-!"):
        in_module_doc = True
    if in_module_doc:
        if line.rstrip().endswith("-/"):
            in_module_doc = False
        i += 1
        continue
    m = re.match(r"^section (\w+)$", line)
    if m:
        current = m.group(1)
        sections[current] = {"start": i + 1, "end": None, "items": []}
        i += 1
        continue
    m = re.match(r"^end (\w+)$", line)
    if m and m.group(1) in sections:
        sections[m.group(1)]["end"] = i + 1
        current = None
        i += 1
        continue
    if line.startswith("variable ") and current:
        sections[current]["items"].append(("variable", line))
        i += 1
        continue
    m = re.match(r"^(theorem|def) ([^\s]+)", line)
    if m:
        kind, name = m.group(1), m.group(2)
        start = i
        if kind == "theorem":
            # the signature ends at the first line that ends with `:=` or `:= by`
            j = i
            while not re.search(r":=( by)?$", src_lines[j]):
                j += 1
                if j >= n:
                    sys.exit(f"no end of signature for {name}")
            sig = src_lines[i:j + 1]
            sig[-1] = re.sub(r"\s*:=( by)?$", "", sig[-1])
            text = "\n".join(l for l in sig if l != "")
            i = j + 1
        else:
            # a definition: its doc comment (the block ending just above) and
            # its body, up to the next blank line
            k = i - 1
            while k >= 0 and not src_lines[k].startswith("/--"):
                k -= 1
            j = i
            while j < n and src_lines[j] != "":
                j += 1
            text = "\n".join(src_lines[k:j])
            i = j
        if name in decls:
            sys.exit(f"duplicate declaration {name}")
        decls[name] = {"kind": kind, "line": start + 1, "text": text, "section": current}
        order.append(name)
        if current:
            sections[current]["items"].append(("decl", name))
        continue
    i += 1

# ---------------------------------------------------------------- fill template

used = []


def statement(name):
    d = decls[name]
    used.append(name)
    return f"-- Bland.lean:{d['line']}\n{d['text']}"


def fill(match):
    kind, arg = match.group(1), (match.group(2) or "").strip()
    if kind == "total":
        return str(len(src_lines) - 1)
    if kind == "lines":
        s = sections[arg]
        return str(s["end"] - s["start"] + 1)
    if kind == "def":
        if decls[arg]["kind"] != "def":
            sys.exit(f"{arg} is not a definition")
        used.append(arg)
        return "```lean\n" + decls[arg]["text"] + "\n```"
    if kind == "theorems":
        names = [a.strip() for a in arg.split(",")]
        for a in names:
            if a not in decls or decls[a]["kind"] != "theorem":
                sys.exit(f"{a} is not a theorem of the scratch file")
        return "```lean\n" + "\n\n".join(statement(a) for a in names) + "\n```"
    if kind == "section":
        out = []
        for what, item in sections[arg]["items"]:
            if what == "variable":
                out.append(item)
            elif decls[item]["kind"] == "theorem":
                out.append(statement(item))
        return "```lean\n" + "\n\n".join(out) + "\n```"
    sys.exit(f"unknown marker {kind}")


result = re.sub(r"\{\{(\w+)(?::([^}]*))?\}\}", fill, template)

missing = [a for a in order if a not in used]
twice = sorted({a for a in used if used.count(a) > 1})
if missing:
    sys.exit("declarations of Bland.lean not in the plan: " + ", ".join(missing))
if twice:
    sys.exit("declarations listed twice in the plan: " + ", ".join(twice))

(here.parent / "plan.md").write_text(result)
ndef = sum(1 for a in order if decls[a]["kind"] == "def")
print(f"plan.md written: {ndef} definitions, {len(order) - ndef} theorems, each listed once")
