"""Compares the type dumps of Agreed.out (agreed statements) and Closure.out (library)."""
import re, sys
HERE = "docs/process/proof-sound/impl-review-scratch/"
def dump(path):
    t = open(HERE + path).read()
    i = t.index("TYPE ")
    out = {}
    for block in re.split(r"^TYPE ", t[i:], flags=re.M)[1:]:
        headline, _, body = block.partition("\n")
        name = headline.split()[0]
        if name.startswith("Review."): continue
        out[name] = (headline, body.rstrip())
    return out
lib, agreed = dump("Closure.out"), dump("Agreed.out")
same = [n for n in agreed if n in lib and lib[n] == agreed[n]]
differ = [n for n in agreed if n in lib and lib[n] != agreed[n]]
print("agreed statements:", len(agreed), "; library theorems:", len(lib))
print("identical type (pretty-printed text and hash):", len(same))
print("in the agreed list, missing from the library:", sorted(set(agreed) - set(lib)))
print("in the library, not in the agreed list:", sorted(set(lib) - set(agreed)))
for n in differ:
    print("DIFFERS:", n)
    print("  agreed :", agreed[n][0]); print("   ", agreed[n][1].replace("\n", "\n    "))
    print("  library:", lib[n][0]); print("   ", lib[n][1].replace("\n", "\n    "))
