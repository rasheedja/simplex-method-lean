#!/usr/bin/env python3
"""invdiff.py A B: constants removed, added and changed (type or value hash) between two inventories."""
import sys
def load(path):
    out = {}
    for line in open(path, encoding="utf-8"):
        parts = line.rstrip("\n").split("\t")
        if len(parts) == 5:
            out[parts[1]] = parts
    return out
a, b = load(sys.argv[1]), load(sys.argv[2])
aux = lambda n: any(t in n for t in ("._", ".match_", ".proof_", ".eq_", ".congr_simp", ".sizeOf", ".injEq", ".inj", ".noConfusion", ".rec", ".casesOn", ".brecOn", ".below", ".recOn", ".binductionOn", ".ctorIdx", ".toCtorIdx", ".ofNat", ".fun_cases", ".induct", ".splitter"))
for title, names in (("removed", sorted(set(a) - set(b))), ("added", sorted(set(b) - set(a)))):
    shown = [n for n in names if not aux(n)]
    print(f"{title}: {len(names)} ({len(names) - len(shown)} generated auxiliaries not shown)")
    for n in shown:
        src = a if title == "removed" else b
        print(f"  {src[n][2]:8} {n}   [{src[n][0]}]")
changed = sorted(n for n in set(a) & set(b) if a[n][3:] != b[n][3:])
shown = [n for n in changed if not aux(n)]
print(f"changed: {len(changed)} ({len(changed) - len(shown)} generated auxiliaries not shown)")
for n in shown:
    what = "statement" if a[n][3] != b[n][3] else "value"
    print(f"  {b[n][2]:8} {n}   [{b[n][0]}]  {what}")
