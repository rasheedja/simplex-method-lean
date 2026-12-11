#!/usr/bin/env python3
"""Writes ../amendment.md from amendment.template.md: the statements, diffs and listings are copied
from the scratch work (build/c3, build/a, the diffs next to this script and the Haskell scratch).
Run after rebuild-amend.sh, while build/ is still there."""
import pathlib, re
here = pathlib.Path(__file__).resolve().parent
hs = pathlib.Path("/Users/junaid/Documents/personal/git/simplex-method/.local-reviews/followups/amendment")

def statement(stage, name):
    text = (here / "build" / stage / "Linear/Simplex/Proofs/PhaseTwo.lean").read_text()
    text = text[text.index("namespace Linear.Simplex"):]  # the module doc quotes statements too
    m = re.search(r"^theorem " + re.escape(name) + r"\b.*?:=(?: by)?$", text, re.S | re.M)
    assert m, (stage, name)
    return re.sub(r"\s*:=(?: by)?$", "", m.group(0))

def hunk(path, needle):
    """The hunks of a unified diff that contain the needle, with the file header."""
    lines = path.read_text().split("\n")
    out, cur, head = [], [], []
    for l in lines:
        if l.startswith("--- ") or l.startswith("+++ ") or l.startswith("diff "):
            if cur and any(needle in x for x in cur): out += head + cur
            cur = []
            if l.startswith("--- "): head = [l]
            elif l.startswith("+++ "): head.append(l)
            continue
        if l.startswith("@@"):
            if cur and any(needle in x for x in cur): out += head + cur; head = []
            cur = [l]
        elif cur: cur.append(l)
    if cur and any(needle in x for x in cur): out += head + cur
    return "\n".join(out).rstrip("\n")

def pair(name, old_name=None):
    return "-- before\n" + statement("c3", old_name or name) + "\n\n-- after\n" + statement("a", name)

subs = {
    "HS_SRC_DIFF": (hs / "hs-src.diff").read_text().rstrip("\n"),
    "HS_TEST_DIFF": (hs / "hs-test.diff").read_text().rstrip("\n"),
    "FUZZ_AMENDED": (hs / "fuzz5-amended.out").read_text().rstrip("\n"),
    "LEAN_SOLVER_DIFF": hunk(here / "a.diff", "clashingTerms (objFunction"),
    "SCRIPTS_DIFF": (here / "a-scripts.diff").read_text().rstrip("\n"),
    "TESTS_DIFF": (here / "a-tests.diff").read_text().rstrip("\n"),
    "INVDIFF": (here / "invdiff-c3-a.out").read_text().rstrip("\n"),
    "ST_SIGNED": pair("coeff_signedObjective_eq_zero", "mem_signedObjective"),
    "ST_VALUE": pair("value_phase2ObjectiveRow_of_sat"),
    "ST_COEFF": pair("coeff_phase2ObjectiveRow_eq_zero"),
    "ST_KEYS": pair("FeasibleSystem.Represents.fresh_of_keys"),
    "ST_CHECK": pair("isEmpty_clashingTerms_iff"),
    "ST_EXAMPLE": pair("FeasibleSystem.Represents.feasible_insert_phase2ObjectiveRow"),
    "ST_OK": pair("optimizeFeasibleSystem_eq_ok_unbounded"),
    "ST_MAIN": "\n\n".join(statement("a", n) for n in ("optimizeFeasibleSystem_optimal",
        "optimizeFeasibleSystem_unbounded", "optimizeFeasibleSystem_error", "exists_dict_optimizeFeasibleSystem_ok")),
}
for n in ("optimizeFeasibleSystem_optimal", "optimizeFeasibleSystem_unbounded", "optimizeFeasibleSystem_error",
          "exists_dict_optimizeFeasibleSystem_ok"):
    assert statement("a", n) == statement("c3", n), n
text = (here / "amendment.template.md").read_text()
for k, v in subs.items():
    assert "@@" + k + "@@" in text, k
    text = text.replace("@@" + k + "@@", v)
assert not re.findall(r"@@[A-Z_]+@@", text), re.findall(r"@@[A-Z_]+@@", text)
(here.parent / "amendment.md").write_text(text)
print("wrote", here.parent / "amendment.md", len(text.split("\n")), "lines")
