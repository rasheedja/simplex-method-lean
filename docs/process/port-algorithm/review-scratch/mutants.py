#!/usr/bin/env python3
"""Reviewer scratch (round 1): do the guards in Test/Util.lean have teeth?

For each mutant, write a file that defines a wrong variant of one library
function in `namespace Linear.Simplex.Test` (where it shadows the real one in
`Linear.Simplex`), followed by the unchanged text of Test/Util.lean, and run
Lean on it. A failing `#guard` is a killed mutant.

Run from the worktree root, inside `nix develop`:

    nix develop -c python3 docs/process/port-algorithm/review-scratch/mutants.py <out-dir>

Nothing is written outside <out-dir>.
"""
import re
import subprocess
import sys
from pathlib import Path

out_dir = Path(sys.argv[1])
out_dir.mkdir(parents=True, exist_ok=True)

util = Path("Linear/Simplex/Util.lean").read_text().splitlines()
tests = Path("Test/Util.lean").read_text().splitlines()
assert tests[0] == "import Test.Support"

# The simplifySystem chain: `constraintKey` up to and including `simplifySystem`.
start = next(i for i, l in enumerate(util) if l.startswith("def constraintKey"))
end = next(i for i, l in enumerate(util) if l.startswith("/-- Converts a `Tableau`"))
chain = "\n".join(util[start:end])


def chain_mutant(old, new):
    assert old in chain, old
    return chain.replace(old, new)


INSERT_WITH = """def insertWith {α β} {cmp : α → α → Ordering} (f : β → β → β) (k : α) (new : β)
    (m : Std.TreeMap α β cmp) : Std.TreeMap α β cmp :=
  m.alter k (fun | none => %s | some old => some (%s))"""

MERGE = """def mergeRelationSummary (new older : RelationSummary) : RelationSummary :=
  { firstKind := %s
    otherKindPresent := older.otherKindPresent || new.firstKind != older.firstKind
    firstKindCount :=
      if new.firstKind == older.firstKind
        then %s
        else older.firstKindCount }"""

TABLEAU = """def tableauInDictionaryForm (t : Tableau) : Dict :=
  t.map (fun basicVar row =>
    let basicVarCoeff := (row.lhs[basicVar]?).getD %s
    { varMapSum := (%s).map (fun _ c => (%s) / basicVarCoeff)
      constant := %s })"""

COMBINE = """def combineVarLitMapSums (a b : VarLitMapSum) : VarLitMapSum :=
  b.foldl (fun acc k v => acc.alter k (fun | none => some v | some old => %s)) a"""

mutants = {
    "control (no mutant)": "",
    "control (unchanged copy of the simplifySystem chain)": chain,
    "insertWith: f old new": INSERT_WITH % ("some new", "f old new"),
    "insertWith: absent key not inserted": INSERT_WITH % ("none", "f new old"),
    "withoutKeys and restrictKeys exchanged": (
        "def withoutKeys (m : Std.TreeMap α β cmp) (ks : Std.TreeSet α cmp) := m.filter (fun k _ => ks.contains k)\n"
        "def restrictKeys (m : Std.TreeMap α β cmp) (ks : Std.TreeSet α cmp) := m.filter (fun k _ => !ks.contains k)"
    ),
    "keysSet: drops the smallest key": "def keysSet (m : Std.TreeMap Var β) : Std.TreeSet Var := Std.TreeSet.ofList (m.keys.drop 1)",
    "unions: last set only": "def unions (ss : List (Std.TreeSet Var)) : Std.TreeSet Var := ss.foldl (fun _ s => s) ∅",
    "signum: no zero case": "def signum (q : SimplexNum) : SimplexNum := if q < 0 then -1 else 1",
    "minimumBy: last minimum wins": (
        "def minimumBy (lt : α → α → Bool) : List α → Option α\n"
        "  | [] => none\n"
        "  | x :: xs => some (xs.foldl (fun best y => if lt best y then best else y) x)"
    ),
    "mapAccumL: right to left": (
        "def mapAccumL (f : σ → α → σ × β) (s : σ) (xs : List α) : σ × List β :=\n"
        "  match xs with\n"
        "  | [] => (s, [])\n"
        "  | x :: xs =>\n"
        "    let (s', ys) := mapAccumL f s xs\n"
        "    let (s'', y) := f s' x\n"
        "    (s'', y :: ys)"
    ),
    "mapAccumLM: right to left": (
        "def mapAccumLM [Monad m] (f : σ → α → m (σ × β)) (s : σ) (xs : List α) : m (σ × List β) :=\n"
        "  match xs with\n"
        "  | [] => pure (s, [])\n"
        "  | x :: xs => do\n"
        "    let (s', ys) ← mapAccumLM f s xs\n"
        "    let (s'', y) ← f s' x\n"
        "    pure (s'', y :: ys)"
    ),
    "mergeRelationSummary: keeps the newer kind": MERGE % ("new.firstKind", "min 2 (older.firstKindCount + 1)"),
    "mergeRelationSummary: count not capped": MERGE % ("older.firstKind", "older.firstKindCount + 1"),
    "tableauInDictionaryForm: no negation": TABLEAU % ("1", "row.lhs.erase basicVar", "c", "row.rhs / basicVarCoeff"),
    "tableauInDictionaryForm: missing coefficient read as 2": TABLEAU % ("2", "row.lhs.erase basicVar", "-c", "row.rhs / basicVarCoeff"),
    "tableauInDictionaryForm: basic variable not erased": TABLEAU % ("1", "row.lhs", "-c", "row.rhs / basicVarCoeff"),
    "tableauInDictionaryForm: constant not divided": TABLEAU % ("1", "row.lhs.erase basicVar", "-c", "row.rhs"),
    "combineVarLitMapSums: old - v": COMBINE % "some (old - v)",
    "combineVarLitMapSums: zero sums dropped": COMBINE % "if old + v == 0 then none else some (old + v)",
    "foldVarLitMap: first map only": "def foldVarLitMap (ms : List VarLitMap) : VarLitMap := (ms.take 1).foldl combineVarLitMapSums ∅",
    "simplifySystem: key ignores rhs": chain_mutant(
        "(constraint.lhs.toList, constraint.rhs)", "(constraint.lhs.toList, 0)"),
    "simplifySystem: key drops zero coefficients": chain_mutant(
        "(constraint.lhs.toList, constraint.rhs)",
        "(constraint.lhs.toList.filter (fun p => p.2 != 0), constraint.rhs)"),
    "simplifySystem: summaries folded right to left": chain_mutant(
        "constraints.foldl\n    (fun acc constraint =>", "constraints.foldr\n    (fun constraint acc =>"),
    "simplifySystem: every repeat of the first kind survives": chain_mutant(
        "else if seenFirstKind == 1 && simplifySystem.repeatsFirstKind summary then [constraint]",
        "else if seenFirstKind != 0 && simplifySystem.repeatsFirstKind summary then [constraint]"),
    "simplifySystem: repeatsFirstKind allows an eq first kind": chain_mutant(
        "summary.otherKindPresent && summary.firstKind != .relationEq && summary.firstKindCount > 1",
        "summary.otherKindPresent && summary.firstKindCount > 1"),
    "simplifySystem: repeatsFirstKind ignores otherKindPresent": chain_mutant(
        "summary.otherKindPresent && summary.firstKind != .relationEq && summary.firstKindCount > 1",
        "summary.firstKind != .relationEq && summary.firstKindCount > 1"),
    "simplifySystem: repeatsFirstKind ignores firstKindCount": chain_mutant(
        "summary.otherKindPresent && summary.firstKind != .relationEq && summary.firstKindCount > 1",
        "summary.otherKindPresent && summary.firstKind != .relationEq"),
    "simplifySystem: seen never updated": chain_mutant(
        "then seen.insert key (seenFirstKind + 1)", "then seen"),
    "simplifySystem: firstOccurrence never turns into eq": chain_mutant(
        "if summary.otherKindPresent || summary.firstKind == .relationEq", "if false"),
    "simplifySystem: other kinds are emitted too": chain_mutant(
        "if constraintKind constraint != summary.firstKind then []", "if false then []"),
    "simplifySystem: default summary used for every key": chain_mutant(
        "summaries.getD key (singleRelationSummary (constraintKind constraint))",
        "singleRelationSummary (constraintKind constraint)"),
}

label_re = re.compile(r"^-- ((?:step0|util)-[A-Za-z0-9-]+)")

for index, (name, definition) in enumerate(mutants.items()):
    header = ["import Test.Support", "namespace Linear.Simplex.Test"]
    header += definition.splitlines()
    header += ["end Linear.Simplex.Test"]
    path = out_dir / f"Mutant{index:02d}.lean"
    path.write_text("\n".join(header + tests[1:]) + "\n")
    proc = subprocess.run(["lake", "env", "lean", str(path)], capture_output=True, text=True)
    failed, other = [], []
    for line in (proc.stdout + proc.stderr).splitlines():
        match = re.match(r"^.*?:(\d+):\d+: error: (.*)$", line)
        if not match:
            continue
        # generated line -> line of Test/Util.lean (1-based)
        original = int(match.group(1)) - len(header) + 1
        label = None
        for back in range(original - 1, 0, -1):
            found = label_re.match(tests[back - 1])
            if found:
                label = found.group(1)
                break
        # A failing `#guard` reports "Expression", the term, "did not evaluate to `true`".
        if match.group(2).strip() == "Expression":
            failed.append(label)
        else:
            other.append((label, match.group(2)))
    verdict = "killed" if failed else "SURVIVED"
    if name.startswith("control"):
        verdict = "ok" if not failed and not other else "CONTROL FAILED"
    print(f"{verdict:9} {name}: {len(failed)} guard(s) fail: {', '.join(failed)}")
    for label, message in other:
        print(f"          non-guard error near {label}: {message}")
