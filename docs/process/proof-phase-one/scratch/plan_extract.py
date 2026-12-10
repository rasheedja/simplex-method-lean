"""Extract declaration headers from the scratch file, by name."""
import re, sys
SRC = "docs/process/proof-phase-one/scratch/All.lean"
lines = open(SRC).read().split("\n")

def find(name):
    pat = re.compile(r"^(theorem|def|abbrev|structure) " + re.escape(name) + r"(\s|$|\()")
    idx = [i for i, l in enumerate(lines) if pat.match(l)]
    assert len(idx) == 1, (name, idx)
    return idx[0]

def stmt(name):
    i = find(name)
    kind = lines[i].split()[0]
    out = []
    if kind in ("def", "abbrev", "structure"):
        j = i
        while j < len(lines) and lines[j].strip() != "":
            out.append(lines[j]); j += 1
        return "\n".join(out)
    j = i
    while True:
        l = lines[j]
        m = re.search(r"\s*:=( by| rfl)?\s*$", l)
        if m:
            out.append(l[:m.start()]); break
        m2 = re.search(r" :=$", l)
        out.append(l); j += 1
        assert j < i + 40, name
    return "\n".join(x for x in out if x.strip() != "")

def line(name):
    return find(name) + 1

if __name__ == "__main__":
    for n in sys.argv[1:]:
        print(stmt(n)); print("-- line", line(n)); print()
