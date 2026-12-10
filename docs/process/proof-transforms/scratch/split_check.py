#!/usr/bin/env python3
"""Does the plan's split into files work? (Added after the plan was handed over.)

Reorders the declarations of Transforms.lean into the order of the planned
files (MapLemmas additions, LinearExpr additions, Nonneg.lean, Transforms.lean,
Preprocess.lean) and writes two files into the directory given as argument:

  SplitOrder.lean  everything, in the planned order
  NonnegOnly.lean  the library additions and Nonneg.lean, importing only
                   Linear.Simplex.Proofs.LinearExpr

Both must compile without errors:

  python3 docs/process/proof-transforms/scratch/split_check.py /tmp/split
  nix develop -c lake env lean /tmp/split/SplitOrder.lean
  nix develop -c lake env lean /tmp/split/NonnegOnly.lean
"""
import os
import re
import sys

here = os.path.dirname(os.path.abspath(__file__))
out_dir = sys.argv[1] if len(sys.argv) > 1 else "."
src = open(os.path.join(here, "Transforms.lean")).read().split("\n")

START = re.compile(
    r"^(/--|/-!|@\[simp\] theorem |theorem |def |structure |inductive |section |end "
    r"|variable |#print |namespace |set_option |open |import )")
DECL = re.compile(r"^(?:@\[simp\] )?(theorem|def|structure|inductive) (\S+)")

# An item is a module comment, a declaration with its doc comment and body, or
# a one-off command with its continuation lines.
items, i, n = [], 0, len(src)
while i < n:
    if not START.match(src[i]):
        i += 1
        continue
    j, buf = i, []
    if src[i].startswith("/-!"):
        while True:
            buf.append(src[j])
            if "-/" in src[j]:
                break
            j += 1
        items.append(("doc", None, buf))
        i = j + 1
        continue
    if src[i].startswith("/--"):
        while True:
            buf.append(src[j])
            if "-/" in src[j]:
                break
            j += 1
        j += 1
    buf.append(src[j])
    m = DECL.match(src[j])
    j += 1
    if m:
        while j < n and (src[j].startswith(" ") or src[j] == ""):
            buf.append(src[j])
            j += 1
        while buf and buf[-1] == "":
            buf.pop()
        items.append(("decl", m.group(2), buf))
    else:
        while j < n and src[j].startswith(" "):
            buf.append(src[j])
            j += 1
        items.append(("cmd", None, buf))
    i = j

MAP_LEMMAS = ["lt_max?_getD_succ", "nodup_toList_treeSet", "mem_zip_map"]
LINEAR_EXPR = ["holds_iff_of_sub_eq", "holds_congr", "noWorse_iff", "beats_iff",
               "value_congr_of_mentions", "feasible_congr", "isOptimal_congr"]
NONNEG = ["FeasibleNonneg", "IsOptimalNonneg", "IsUnboundedNonneg",
          "feasible_iff_feasibleNonneg", "isOptimal_iff_isOptimalNonneg",
          "isUnbounded_iff_isUnboundedNonneg", "feasibleNonneg_of_nonneg",
          "FeasibleNonneg.of_objs", "FeasibleNonneg.congr"]
TRANSFORMS_FIRST = ["mem_collectAllVars"]
moved = set(MAP_LEMMAS + LINEAR_EXPR + NONNEG + TRANSFORMS_FIRST)
by_name = {x[1]: x for x in items if x[0] == "decl"}
for name in moved:
    assert name in by_name, name

out, k = [], 0
while items[k][0] != "decl":
    out.append(items[k])
    k += 1
header_len = len(out)


def emit(title, group):
    out.append(("doc", None, ["/-! ## SPLIT: " + title + " -/"]))
    out.extend(by_name[name] for name in group)


emit("MapLemmas.lean additions", MAP_LEMMAS)
emit("LinearExpr.lean additions", LINEAR_EXPR)
emit("Nonneg.lean", NONNEG)
library_end = len(out)
emit("Transforms.lean, then Preprocess.lean", TRANSFORMS_FIRST)
out.extend(x for x in items[k:] if not (x[0] == "decl" and x[1] in moved))


def render(chunk):
    return "\n\n".join("\n".join(x[2]) for x in chunk) + "\n"


text = render(out)
kept = sorted(l for l in src if l.strip()) == sorted(
    l for l in text.split("\n") if l.strip() and "SPLIT:" not in l)
assert kept, "the reordering lost or changed a line"

os.makedirs(out_dir, exist_ok=True)
open(os.path.join(out_dir, "SplitOrder.lean"), "w").write(text)
open(os.path.join(out_dir, "NonnegOnly.lean"), "w").write(
    "import Linear.Simplex.Proofs.LinearExpr\n\nnamespace Linear.Simplex\n\n"
    "set_option autoImplicit false\n\nopen Std\n\n"
    + render(out[header_len:library_end]) + "\nend Linear.Simplex\n")
print(f"{len(by_name)} declarations, {len(moved)} moved; wrote SplitOrder.lean and "
      f"NonnegOnly.lean to {out_dir}")
