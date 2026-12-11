"""Lists what each new part uses from phase one (the prelude and PhaseOneLib.lean.in) and from
the other new parts. Run from the lean-sound worktree root."""
import re
HERE = "docs/process/proof-sound/scratch/"
decl = re.compile(r"^(?:theorem|def|structure|abbrev) (\S+)", re.M)
field = re.compile(r"^  ([a-z_A-Z]+) :", re.M)
def names(p):
    return decl.findall(open(HERE + p).read())
prelude, lib = names("Prelude.lean.in"), names("PhaseOneLib.lean.in")
new_parts = ["PhaseTwo.lean.in", "Sound.lean.in", "Termination.lean.in"]
own = {p: names(p) for p in new_parts}
def strip_comments(t):
    t = re.sub(r"/-.*?-/", "", t, flags=re.S)
    return re.sub(r"--.*", "", t)
def used(text, name):
    short = name.split(".")[-1]
    # full name, or dot notation on the last component (h.fresh, hf.insert_objective)
    return re.search(r"(?<![\w.'])" + re.escape(name) + r"(?![\w'])", text) or \
        ("." in name and short not in ("erase", "insert", "symm") and
         re.search(r"\." + re.escape(short) + r"(?![\w'])", text))
for p in new_parts:
    text = strip_comments(open(HERE + p).read())
    print("==", p)
    print("  from the prelude:", sorted(n for n in prelude if used(text, n)))
    print("  from PhaseOneLib:", sorted(n for n in lib if used(text, n)))
    for q in new_parts:
        if q != p:
            u = sorted(n for n in own[q] if used(text, n))
            if u: print(f"  from {q}:", u)
