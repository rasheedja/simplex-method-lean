#!/usr/bin/env python3
"""Writes ../plan.md from plan.template.md. Run after rebuild.sh, from anywhere:

    python3 docs/process/followups/scratch/make_plan.py

Placeholders of the template, each alone on its line:

    {{stmt STAGE FILE NAME}}   the statement of theorem NAME in build/STAGE/Linear/Simplex/FILE,
                               from `theorem` to the `:=` that ends it (the proof is left out)
    {{def STAGE FILE NAME}}    the whole definition NAME with its doc comment, to the next blank line
    {{hs FILE}}                a file of the Haskell scratch directory, verbatim
    {{lean FILE}}              a file of this directory, verbatim
    {{diffpart FILE PATH}}     the part of the unified diff FILE (of this directory) for the file
                               whose path ends in PATH

Nothing in plan.md that shows Lean or Haskell code is typed by hand: it is copied
from the scratch stages, which rebuild.sh builds, and from the Haskell diffs.
"""
import pathlib, re, sys

HERE = pathlib.Path(__file__).resolve().parent
HS = pathlib.Path("/Users/junaid/Documents/personal/git/simplex-method/.local-reviews/followups/scratch")


def source(stage, file):
    """The lines of the file, with the lines of block comments blanked: a module doc may quote
    a statement, and the quote is not the statement."""
    out, depth = [], 0
    for line in (HERE / "build" / stage / "Linear" / "Simplex" / file).read_text().split("\n"):
        opened = depth > 0 or line.startswith("/-!")
        depth += line.count("/-") - line.count("-/")
        out.append("" if opened and not line.startswith("/--") else line)
    return out


def statement(stage, file, name):
    lines = source(stage, file)
    starts = [i for i, l in enumerate(lines) if re.match(rf"theorem {re.escape(name)}(\s|$)", l)]
    if len(starts) != 1:
        raise SystemExit(f"{stage} {file}: {len(starts)} theorems named {name}")
    out = []
    for l in lines[starts[0]:]:
        if l.rstrip().endswith(":= by") or l.rstrip().endswith(":="):
            out.append(re.sub(r"\s*:=( by)?\s*$", "", l))
            break
        if not l.strip():
            raise SystemExit(f"{stage} {file}: statement of {name} does not end in `:=`")
        out.append(l)
    return "\n".join(l for l in out if l.strip())


def definition(stage, file, name):
    lines = (HERE / "build" / stage / "Linear" / "Simplex" / file).read_text().split("\n")
    starts = [i for i, l in enumerate(lines) if re.match(rf"def {re.escape(name)}(\s|$)", l)]
    if len(starts) != 1:
        raise SystemExit(f"{stage} {file}: {len(starts)} definitions named {name}")
    first = starts[0]
    while first > 0 and lines[first - 1].strip() and not lines[first - 1].startswith(("def ", "theorem ")):
        first -= 1
        if lines[first].startswith("/--"):
            break
    last = starts[0]
    while last + 1 < len(lines) and lines[last + 1].strip():
        last += 1
    return "\n".join(lines[first:last + 1])


def expand(line):
    """A placeholder line becomes its text, indented as the placeholder is."""
    m = re.fullmatch(r"\{\{(\w+) (.*)\}\}", line.strip())
    if not m:
        return line
    indent = line[: len(line) - len(line.lstrip())]
    return "\n".join(indent + l if l else l for l in expand_placeholder(m).split("\n"))


def expand_placeholder(m):
    kind, args = m.group(1), m.group(2).split()
    if kind == "stmt":
        return statement(*args)
    if kind == "def":
        return definition(*args)
    if kind == "hs":
        return (HS / args[0]).read_text().rstrip("\n")
    if kind == "lean":
        return (HERE / args[0]).read_text().rstrip("\n")
    if kind == "diffpart":
        parts = re.split(r"(?m)^(?=diff -ru )", (HERE / args[0]).read_text())
        hits = [part for part in parts if part.split("\n", 1)[0].endswith(args[1])]
        if len(hits) != 1:
            raise SystemExit(f"{args[0]}: {len(hits)} parts for {args[1]}")
        # drop the `diff -ru` line and the timestamps of the two header lines
        lines = hits[0].rstrip("\n").split("\n")[1:]
        return "\n".join([re.sub(r"\t.*$", "", l) for l in lines[:2]] + lines[2:])
    raise SystemExit(f"unknown placeholder {line!r}")


template = (HERE / "plan.template.md").read_text().split("\n")
(HERE.parent / "plan.md").write_text("\n".join(expand(l) for l in template))
print(f"wrote {HERE.parent / 'plan.md'}")
