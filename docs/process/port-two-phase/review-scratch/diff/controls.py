#!/usr/bin/env python3
"""Reviewer scratch (round 1): negative controls for the differential check.

The differential check only means something if it would have caught a port
that differs from the Haskell. This script builds wrong ports, each with one
small change, and runs a sample of the same sections against the Haskell
output for that sample. A control passes when its output DIFFERS.

Each wrong port is one file: the text of `TwoPhase.lean` with one replacement,
followed by the text of `Diff.lean`. Nothing tracked is edited.

Usage, from the worktree root:
    python3 docs/process/port-two-phase/review-scratch/diff/controls.py <work-dir>
"""
import concurrent.futures
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[5]
HERE = pathlib.Path(__file__).resolve().parent
WORK = pathlib.Path(sys.argv[1])
WORK.mkdir(parents=True, exist_ok=True)

SAMPLE = [
    ("T1", 4000, "tSection 1 4000"),
    ("T2", 4000, "tSection 2 4000"),
    ("T3", 2000, "tSection 3 2000"),
    ("T5", 1500, "tSection 5 1500"),
    ("T6", 2000, "tSection 6 2000"),
    ("HA", 200, "haSection 200"),
    ("F", 3000, "fSection 3000"),
    ("P", 2000, "pSection 2000"),
    ("S80", 3000, "sSection 80 False 3000"),
    ("S81", 3000, "sSection 81 True 3000"),
    ("PH", 3000, "phSection 3000"),
    ("O2", 3000, "o2Section 3000"),
    ("O3", 2000, "o3Section 2000"),
]

# (name, text in TwoPhase.lean, replacement). Each text must occur exactly once.
MUTANTS = [
    ("control-unchanged", "", ""),
    ("preprocess-fresh-ids-foldl",
     "allVars.toList.foldr (generateTransform domainMap.unVarDomainMap) ([], maxVar + 1)",
     "allVars.toList.foldl (fun acc v => generateTransform domainMap.unVarDomainMap v acc) ([], maxVar + 1)"),
    ("preprocess-constraints-foldl",
     "let transformedConstraints := transforms.foldr applyTransformToConstraints constraints",
     "let transformedConstraints := transforms.foldl (fun acc t => applyTransformToConstraints t acc) constraints"),
    ("preprocess-objectives-foldl",
     "objFunctions.map (fun obj => transforms.foldr applyTransformToObjective obj)",
     "objFunctions.map (fun obj => transforms.foldl (fun acc t => applyTransformToObjective t acc) obj)"),
    ("unapply-foldr",
     "transforms.foldl (fun acc transform => unapplyTransformToVarMap transform acc) valMap",
     "transforms.foldr (fun transform acc => unapplyTransformToVarMap transform acc) valMap"),
    ("generate-append-order",
     "(newTransforms ++ transforms, nextFreshVar + varOffset)",
     "(transforms ++ newTransforms, nextFreshVar + varOffset)"),
    ("ratio-tie-break",
     "a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)",
     "a.1 < b.1 || (a.1 == b.1 && a.2 > b.2)"),
    ("entering-max-key",
     "match (objectiveRow.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? with",
     "match (objectiveRow.varMapSum.filter (fun _ coeff => coeff > 0)).maxKey? with"),
    ("ratio-ignores-negative-constant",
     "if coeff < 0 ∧ row.constant ≥ 0 then some (row.constant / (-coeff), basicVar) else none",
     "if coeff < 0 then some (row.constant / (-coeff), basicVar) else none"),
    ("slack-not-reversed",
     "(equations, slackVarsInCreationOrder.reverse)",
     "(equations, slackVarsInCreationOrder)"),
    ("maxvar-from-variable-constraints",
     "let maxVar := (reservedVars ∪ collectAllVars [] unsimplifiedSystem).max?.getD 0",
     "let maxVar := (reservedVars ∪ collectAllVars [] variableConstraints).max?.getD 0"),
    ("maxvar-ignores-reserved",
     "let maxVar := (reservedVars ∪ collectAllVars [] unsimplifiedSystem).max?.getD 0",
     "let maxVar := (collectAllVars [] unsimplifiedSystem).max?.getD 0"),
    ("artificial-coeff-strict",
     "let coeff : SimplexNum := if r ≥ 0 then 1 else -1",
     "let coeff : SimplexNum := if r > 0 then 1 else -1"),
    ("artificial-rule-drops-r-nonzero",
     "if r ≠ 0 ∧ signum basicVarCoeff ≠ signum r then",
     "if signum basicVarCoeff ≠ signum r then"),
    ("remove-basic-max-key",
     "((withoutKeys row.varMapSum artificialVarSet).filter (fun _ coeff => coeff != 0)).minKey?",
     "((withoutKeys row.varMapSum artificialVarSet).filter (fun _ coeff => coeff != 0)).maxKey?"),
    ("remove-basic-keeps-zero-coeffs",
     "((withoutKeys row.varMapSum artificialVarSet).filter (fun _ coeff => coeff != 0)).minKey?",
     "(withoutKeys row.varMapSum artificialVarSet).minKey?"),
    ("remove-basic-positive-only",
     "((withoutKeys row.varMapSum artificialVarSet).filter (fun _ coeff => coeff != 0)).minKey?",
     "((withoutKeys row.varMapSum artificialVarSet).filter (fun _ coeff => coeff > 0)).minKey?"),
    ("remove-basics-reverse-order",
     "artificialVars.foldlM (runPhaseOne.removeArtificialBasics.removeBasic artificialVarSet)",
     "artificialVars.reverse.foldlM (runPhaseOne.removeArtificialBasics.removeBasic artificialVarSet)"),
    ("remove-basic-always-erases",
     "| some enteringVar => pivot artificialVar enteringVar dict",
     "| some _ => pure (dict.erase artificialVar)"),
    ("remove-artificial-basics-bound-early",
     "let mPhase1Dict ← simplexPivot fuel objectiveVar phase1System\n    match mPhase1Dict with\n    | some phase1Dict =>",
     "let mPhase1Dict ← simplexPivot fuel objectiveVar phase1System\n    match mPhase1Dict with\n    | some phase1Dict =>\n      let _early ← runPhaseOne.removeArtificialBasics artificialVars artificialVarSet phase1Dict"),
    ("fixed-vars-not-reserved",
     "findFeasibleSolutionReserving fuel (objectiveVars ∪ fixedVars) transformedConstraints",
     "findFeasibleSolutionReserving fuel objectiveVars transformedConstraints"),
    ("objective-vars-not-reserved",
     "findFeasibleSolutionReserving fuel (objectiveVars ∪ fixedVars) transformedConstraints",
     "findFeasibleSolutionReserving fuel fixedVars transformedConstraints"),
    ("split-after-upper",
     "| none => (.split var nextFreshVar (nextFreshVar + 1) :: upperTransforms, 2)",
     "| none => (upperTransforms ++ [.split var nextFreshVar (nextFreshVar + 1)], 2)"),
    ("split-var-insert-order",
     "| some coeff => (((coeffs.erase oldVar).insert negVar (-coeff)).insert posVar coeff)",
     "| some coeff => (((coeffs.erase oldVar).insert posVar coeff).insert negVar (-coeff))"),
    ("shift-var-insert-before-erase",
     "| some coeff => ((coeffs.erase oldVar).insert newVar coeff, coeff * shift)",
     "| some coeff => ((coeffs.insert newVar coeff).erase oldVar, coeff * shift)"),
    ("unapply-split-erase-after-insert",
     "((valMap.erase negVar).erase posVar).insert origVar origVal",
     "((valMap.insert origVar origVal).erase negVar).erase posVar"),
    ("phase2-foldl (expected equivalent: + is commutative)",
     "(optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective objFunction).foldr\n    (optimizeFeasibleSystem.phase2ObjectiveRow.substitute phase1Dict)\n    { varMapSum := ∅, constant := 0 }",
     "(optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective objFunction).foldl\n    (fun acc var coeff => optimizeFeasibleSystem.phase2ObjectiveRow.substitute phase1Dict var coeff acc)\n    { varMapSum := ∅, constant := 0 }"),
    ("contradiction-check-skips-simplify",
     "((simplifySystem constraints).filter isConstantConstraint).filter isContradiction",
     "(constraints.filter isConstantConstraint).filter isContradiction"),
    ("pivot-row-keeps-entering-term",
     "((pivot.filterOutEnteringVarTerm enteringVariable dictEntertingRow.varMapSum).insert\n          leavingVariable (-1)).map",
     "(dictEntertingRow.varMapSum.insert\n          leavingVariable (-1)).map"),
    ("display-restores-sign-everywhere",
     "if var = objectiveVar then\n    optimizeFeasibleSystem.displayResults.restoreSign objFunction row.constant\n  else row.constant",
     "optimizeFeasibleSystem.displayResults.restoreSign objFunction row.constant"),
]


# A case line starts with its tag, such as "T1.17 " or "S81.4 ".
CASE = re.compile(r"^[A-Z]+[0-9]*\.[0-9]+ ")


def run(cmd, cwd, stdin=None):
    return subprocess.run(cmd, cwd=cwd, input=stdin, capture_output=True, text=True)


def main():
    port = (ROOT / "Linear/Simplex/Solver/TwoPhase.lean").read_text()
    diff = (HERE / "Diff.lean").read_text()
    imports = "import Linear.Simplex.Spec\nimport Linear.Simplex.Util\n"
    assert port.startswith(imports)
    port_body = port[len(imports):]
    diff_import = "import Linear.Simplex.Solver.TwoPhase\n"
    assert diff.startswith(diff_import)
    diff_body = "\nset_option autoImplicit true\n" + diff[len(diff_import):]

    # Haskell reference for the sample, once.
    reference = WORK / "reference.hs.out"
    if not reference.exists():
        prelude = (HERE / "prelude.ghci").read_text()
        script = prelude + "".join(expr + "\n" for _, _, expr in SAMPLE)
        result = run(["nix", "develop", "-c", "cabal", "repl", "-v0", "lib:simplex-method"],
                     "/Users/junaid/Documents/personal/git/simplex-worktrees/hs-fix", script)
        reference.write_text(result.stdout)
    ref_lines = reference.read_text().splitlines()
    assert all(CASE.match(line) for line in ref_lines) and len(ref_lines) == sum(c for _, c, _ in SAMPLE)

    def one(mutant):
        name, old, new = mutant
        if old:
            assert port_body.count(old) == 1, (name, port_body.count(old))
            body = port_body.replace(old, new)
        else:
            body = port_body
        slug = name.split(" ")[0]
        path = WORK / f"Mut_{slug}.lean"
        path.write_text(imports + body + diff_body)
        out_lines = []
        for sec, count, _ in SAMPLE:
            result = run(["nix", "develop", "-c", "lake", "env", "lean", "--run", str(path), sec, str(count)], ROOT)
            if result.returncode != 0 or ": error" in result.stdout:
                return (name, "DID NOT COMPILE/RUN: " + (result.stdout + result.stderr)[:400].replace("\n", " "), {})
            out_lines.extend(result.stdout.splitlines())
        got_by_tag = {}
        for line in out_lines:
            if CASE.match(line):
                got_by_tag[line.split(" ", 1)[0]] = line
        per_section = {}
        differing = 0
        for ref in ref_lines:
            tag = ref.split(" ", 1)[0]
            if got_by_tag.get(tag) != ref:
                differing += 1
                sec = tag.split(".")[0]
                per_section[sec] = per_section.get(sec, 0) + 1
        print(name, differing, per_section, flush=True)
        return (name, differing, per_section)

    with concurrent.futures.ThreadPoolExecutor(max_workers=5) as pool:
        rows = list(pool.map(one, MUTANTS))

    with open(HERE / "controls.txt", "w") as f:
        f.write(f"sample: {', '.join(f'{s}:{c}' for s, c, _ in SAMPLE)} ({len(ref_lines)} lines)\n")
        f.write("lines that differ from the Haskell output, per wrong port:\n\n")
        for name, differing, per_section in rows:
            detail = ", ".join(f"{k} {v}" for k, v in sorted(per_section.items()))
            f.write(f"{name}: {differing}" + (f"  ({detail})" if detail else "") + "\n")


if __name__ == "__main__":
    main()
