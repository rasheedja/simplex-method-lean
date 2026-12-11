#!/usr/bin/env python3
"""Implementation review, point 2 (text): every definition and theorem of the scratch
`scratch/Bland.lean` against the library at a commit (default HEAD), read with `git show`.

For each declaration: the statement (a theorem's signature up to the `:=` that ends it, with
the `variable` lines in force; a definition's whole text) and, separately, the proof. White
space is normalised; nothing else is. Also lists what else the two new files declare.

    python3 docs/process/proof-bland/impl-review-scratch/compare_text.py [commit]
"""
import re
import subprocess
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
root = here.parents[3]
commit = sys.argv[1] if len(sys.argv) > 1 else "HEAD"
LIB = ["Linear/Simplex/Proofs/MapLemmas.lean", "Linear/Simplex/Proofs/LinearExpr.lean",
       "Linear/Simplex/Proofs/Bland.lean", "Linear/Simplex/Proofs/SimplexPivotTermination.lean"]
NEW = LIB[2:]


def show(path):
    return subprocess.run(["git", "-C", str(root), "show", f"{commit}:{path}"],
                          check=True, capture_output=True, text=True).stdout


def strip_comments(text):
    """Blank out `/-! -/` and `/-- -/` blocks, keeping the line structure."""
    return re.sub(r"/-[!-].*?-/", lambda m: "\n" * m.group(0).count("\n"), text, flags=re.S)


def norm(s):
    return re.sub(r"\s+", " ", s).strip()


START = re.compile(r"^(theorem|def|lemma|abbrev|instance|structure|inductive|axiom|opaque|example|"
                   r"private|protected|noncomputable|unsafe|partial|macro|notation|syntax|"
                   r"infix|infixl|infixr|prefix|postfix|attribute|deriving|elab|initialize)\b")
STOP = re.compile(r"^(theorem|def|end |section|namespace|variable|open |set_option|universe|#|"
                  r"example|/-|@\[)")


def parse(text):
    """name -> (kind, variables in force, statement, proof); and the other top-level lines."""
    lines = strip_comments(text).split("\n")
    decls, others, variables, stack = {}, [], [], []
    i = 0
    while i < len(lines):
        line = lines[i]
        if re.match(r"^section\b", line):
            stack.append(len(variables))
        elif re.match(r"^end\b", line) and stack:
            del variables[stack.pop():]
        elif line.startswith("variable"):
            variables.append(norm(line))
        # an attribute in front (`@[simp] theorem …`) is part of the statement
        m = re.match(r"^(?:@\[[^\]]*\]\s*)?(theorem|def) (\S+)", line)
        if m:
            kind, name = m.groups()
            if line.startswith("@["):
                others.append(line.split("]")[0] + "] on " + name)
            j = i + 1
            while j < len(lines) and not STOP.match(lines[j]):
                j += 1
            block = lines[i:j]
            while block and block[-1].strip() == "":
                block.pop()
            if kind == "def":
                stmt, proof = "\n".join(block), ""
            else:
                k = next((x for x, l in enumerate(block) if re.search(r":=( by)?$", l)), None)
                if k is None:
                    # signature and proof on one line: `theorem foo : T := proof`
                    k = next(x for x, l in enumerate(block) if " := " in l)
                    head, _, tail = block[k].partition(" := ")
                    stmt = "\n".join(block[:k] + [head])
                    proof = tail + "\n" + "\n".join(block[k + 1:])
                else:
                    last = block[k]
                    by = " by" if last.endswith(":= by") else ""
                    stmt = "\n".join(block[:k] + [re.sub(r"\s*:=( by)?$", "", last)])
                    proof = by + "\n" + "\n".join(block[k + 1:])
            assert name not in decls, name
            decls[name] = (kind, tuple(variables), norm(stmt), norm(proof))
            i = j
            continue
        if START.match(line) or re.match(r"^(open |set_option|universe|namespace|#)", line):
            others.append(line.strip())
        i += 1
    return decls, others


scratch, _ = parse((here.parent / "scratch/Bland.lean").read_text())
lib, where, extras = {}, {}, {}
for path in LIB:
    d, others = parse(show(path))
    extras[path] = others
    for name, v in d.items():
        if name in scratch:
            assert name not in lib, name
            lib[name], where[name] = v, path

print(f"commit {commit}; scratch: {sum(1 for v in scratch.values() if v[0] == 'def')} definitions, "
      f"{sum(1 for v in scratch.values() if v[0] == 'theorem')} theorems")
missing = [n for n in scratch if n not in lib]
print("scratch declarations not found in the four library files:", missing or "none")

bad_stmt, bad_vars, bad_proof = [], [], []
for name, (kind, vs, stmt, proof) in scratch.items():
    if name not in lib:
        continue
    lkind, lvs, lstmt, lproof = lib[name]
    if (kind, stmt) != (lkind, lstmt):
        bad_stmt.append(name)
    if vs != lvs:
        bad_vars.append((name, vs, lvs))
    if proof != lproof:
        bad_proof.append(name)
ndef = sum(1 for n in lib if lib[n][0] == "def")
print(f"definitions with identical text: {ndef - sum(1 for n in bad_stmt if scratch[n][0] == 'def')} of {ndef}")
nthm = len(lib) - ndef
print(f"theorems with identical statement: {nthm - sum(1 for n in bad_stmt if scratch[n][0] == 'theorem')} of {nthm}")
print("statements that differ:", bad_stmt or "none")
print("`variable` lines in force that differ:", bad_vars or "none")
print(f"theorems with identical proof text: {nthm - len(bad_proof)} of {nthm}; differing:", bad_proof or "none")

print("\nwhere each landed:")
for path in LIB:
    names = [n for n in scratch if where.get(n) == path]
    print(f"  {path}: {len(names)}")

print("\nthe two new files: declarations that are not the scratch's, and other commands")
for path in NEW:
    d, others = parse(show(path))
    not_scratch = [n for n in d if n not in scratch]
    print(f"  {path}: {len(d)} declarations, not from the scratch: {not_scratch or 'none'}")
    print(f"    other top-level commands: {others}")
    imports = [l for l in show(path).split(chr(10)) if l.startswith("import ")]
    print(f"    imports: {imports}")

print("\nthe two shared files: declarations added since proof/sound")
for path in LIB[:2]:
    base = subprocess.run(["git", "-C", str(root), "show", f"proof/sound:{path}"],
                          check=True, capture_output=True, text=True).stdout
    b, bo = parse(base)
    h, ho = parse(show(path))
    print(f"  {path}: added {[n for n in h if n not in b]}; removed {[n for n in b if n not in h]}; "
          f"changed {[n for n in b if n in h and b[n] != h[n]]}; "
          f"other commands added {[o for o in ho if o not in bo]}")
