#!/usr/bin/env python3
"""Reviewer's cross-check of Test/TwoPhase.lean against the recorded Haskell
output, written without any of gen_tests.py's code.

For every block of solver.out, functions.out and fuel.out it finds the
`#guard`s that carry the block's label, and compares an "atom sequence" of the
guard with the atom sequence of the block:

  * every number, as an exact fraction (`3 % 2` and `(-3) % 2` in the Haskell,
    `3 / 2` and `-3 / 2` in the Lean);
  * every constructor that carries meaning (LEQ/GEQ/EQ, Max/Min, Just/Nothing,
    Optimal/Unbounded, Shift/Split/Fix/AddUpperBound, True/False);
  * every list bracket;
  * the field names both sides print (dict, slackVars, artificialVars,
    objectiveVar, objectiveFunction, outcome, feasibleSystem, objectiveResults).

The Haskell prints records with field names and the Lean passes most of them
positionally, so the script also checks that the Haskell fields of every record
are in the order the Lean constructors take them.

Run from anywhere: python3 crosscheck.py
"""

import pathlib
import re
import sys
from fractions import Fraction

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[4]
EXPECTED = ROOT / "docs/process/port-two-phase/haskell-expected"
TEST = ROOT / "Test/TwoPhase.lean"

# Functions whose Lean version takes the fuel first (read off TwoPhase.lean).
FUEL_FIRST = {
    "twoPhaseSimplex", "findFeasibleSolution", "findFeasibleSolutionReserving",
    "optimizeFeasibleSystem", "runPhaseOne", "optimizeAllObjectives", "simplexPivot", "solve",
}

# Order of the fields as the Lean constructors / anonymous constructors take them.
RECORD_FIELDS = {
    "LEQ": ["lhs", "rhs"], "GEQ": ["lhs", "rhs"], "EQ": ["lhs", "rhs"],
    "Max": ["objective"], "Min": ["objective"],
    "DictValue": ["varMapSum", "constant"],
    "Bounded": ["lowerBound", "upperBound"],
    "VarDomainMap": ["unVarDomainMap"],
    "FeasibleSystem": ["dict", "slackVars", "artificialVars", "objectiveVar"],
    "Optimal": ["varValMap"],
    "ObjectiveResult": ["objectiveFunction", "outcome"],
    "SimplexResult": ["feasibleSystem", "objectiveResults"],
    "AddUpperBound": ["var", "bound"],
    "Shift": ["originalVar", "shiftedVar", "shiftBy"],
    "Split": ["originalVar", "posVar", "negVar"],
    "Fix": ["var", "value"],
}

HS_CON = {
    "LEQ": "leq", "GEQ": "geq", "EQ": "eq", "Max": "max", "Min": "min",
    "Just": "some", "Nothing": "none", "Optimal": "optimal", "Unbounded": "unbounded",
    "Shift": "shift", "Split": "split", "Fix": "fix", "AddUpperBound": "addUpperBound",
    "True": "true", "False": "false",
}
HS_STRUCTURAL = {"fromList", "DictValue", "Bounded", "VarDomainMap", "FeasibleSystem",
                 "ObjectiveResult", "SimplexResult"}
SHARED_FIELDS = {"dict", "slackVars", "artificialVars", "objectiveVar", "objectiveFunction",
                 "outcome", "feasibleSystem", "objectiveResults"}

LEAN_CON = {
    ".leq": "leq", ".geq": "geq", ".eq": "eq", ".max": "max", ".min": "min",
    "some": "some", "none": "none", ".optimal": "optimal", ".unbounded": "unbounded",
    ".shift": "shift", ".split": "split", ".fix": "fix", ".addUpperBound": "addUpperBound",
    "true": "true", "false": "false",
}
LEAN_STRUCTURAL = {"varLitMap", "varSet", "dict", "varDomainMap", "mapOf"}


def haskell_atoms(text, where):
    """Atom sequence of a Haskell `show`n value; also checks record field order."""
    atoms = []
    stack = []  # one entry per open "{": [record name, fields seen]
    position = 0
    last_name = None
    pattern = re.compile(
        r"\s*(?:"
        r"(?P<rat>\(-(?P<nn>\d+)\) % (?P<nd>\d+)|(?P<pn>\d+) % (?P<pd>\d+))"
        r"|(?P<int>\d+)"
        r"|(?P<name>[A-Za-z_][A-Za-z0-9_']*)"
        r"|(?P<sym>[\[\]{}(),=])"
        r")"
    )
    while position < len(text):
        if text[position:].strip() == "":
            break
        match = pattern.match(text, position)
        if not match:
            raise ValueError(f"{where}: cannot read {text[position:position + 30]!r}")
        position = match.end()
        if match.group("rat"):
            if match.group("nn") is not None:
                atoms.append(Fraction(-int(match.group("nn")), int(match.group("nd"))))
            else:
                atoms.append(Fraction(int(match.group("pn")), int(match.group("pd"))))
        elif match.group("int"):
            atoms.append(Fraction(int(match.group("int"))))
        elif match.group("name"):
            name = match.group("name")
            last_name = name
            if name in HS_CON:
                atoms.append(HS_CON[name])
            elif name in HS_STRUCTURAL:
                pass
            elif name[0].islower():
                # a field name: must be followed by "="
                if not re.match(r"\s*=", text[position:]):
                    raise ValueError(f"{where}: name {name!r} is not a field")
                if not stack:
                    raise ValueError(f"{where}: field {name!r} outside a record")
                stack[-1][1].append(name)
                if name in SHARED_FIELDS:
                    atoms.append("field:" + name)
            else:
                raise ValueError(f"{where}: unknown constructor {name!r}")
        else:
            symbol = match.group("sym")
            if symbol == "{":
                stack.append([last_name, []])
            elif symbol == "}":
                record, fields = stack.pop()
                if RECORD_FIELDS.get(record) != fields:
                    raise ValueError(f"{where}: record {record} has fields {fields}")
            elif symbol in "[]":
                atoms.append(symbol)
    if stack:
        raise ValueError(f"{where}: unbalanced braces")
    return atoms


def lean_atoms(text, where):
    atoms = []
    position = 0
    pattern = re.compile(
        r"\s*(?:"
        r"(?P<rat>(?P<neg>-)?(?P<n>\d+) / (?P<d>\d+))"
        r"|(?P<int>-?\d+)"
        r"|(?P<field>[a-zA-Z]+) :="
        r"|(?P<name>\.?[A-Za-z_][A-Za-z0-9_']*)"
        r"|(?P<sym>[\[\](){}⟨⟩,]|==)"
        r")"
    )
    while position < len(text):
        if text[position:].strip() == "":
            break
        match = pattern.match(text, position)
        if not match:
            raise ValueError(f"{where}: cannot read {text[position:position + 30]!r}")
        position = match.end()
        if match.group("rat"):
            sign = -1 if match.group("neg") else 1
            atoms.append(Fraction(sign * int(match.group("n")), int(match.group("d"))))
        elif match.group("int"):
            atoms.append(Fraction(int(match.group("int"))))
        elif match.group("field"):
            name = match.group("field")
            if name not in SHARED_FIELDS:
                raise ValueError(f"{where}: unexpected field {name!r}")
            atoms.append("field:" + name)
        elif match.group("name"):
            name = match.group("name")
            if name in LEAN_CON:
                atoms.append(LEAN_CON[name])
            elif name in LEAN_STRUCTURAL:
                pass
            else:
                atoms.append("name:" + name)
        else:
            symbol = match.group("sym")
            if symbol in "[]":
                atoms.append(symbol)
            elif symbol == "==":
                atoms.append("==")
    return atoms


def read_blocks():
    blocks = []
    for source in ["solver", "functions", "fuel"]:
        current = None
        for raw in (EXPECTED / f"{source}.out").read_text().splitlines():
            if raw.startswith("== "):
                label, _, description = raw[3:].partition(" | ")
                current = {"source": source, "label": label, "description": description,
                           "fn": None, "args": [], "logs": [], "result": None}
                blocks.append(current)
            elif raw.startswith("fn: "):
                current["fn"] = raw[4:]
            elif raw.startswith("arg: "):
                current["args"].append(raw[5:])
            elif raw.startswith("log: "):
                current["logs"].append(raw[5:])
            elif raw.startswith("result: "):
                current["result"] = raw[8:]
            elif raw.startswith("## "):
                current = None
            else:
                raise ValueError(f"{source}.out: stray line {raw[:50]!r}")
    return blocks


def read_guards():
    """Every `#guard` of the test file with the comment lines directly above it."""
    guards = []
    lines = TEST.read_text().splitlines()
    index = 0
    comments = []
    while index < len(lines):
        line = lines[index]
        if line.startswith("-- "):
            comments.append(line)
            index += 1
        elif line.startswith("#guard"):
            body = [line[len("#guard"):]]
            index += 1
            while index < len(lines) and lines[index].startswith(" "):
                body.append(lines[index])
                index += 1
            guards.append({"comments": comments, "text": "\n".join(body), "line": index})
            # a second guard under the same comment (the two `solve` guards) keeps the comment
            if not (index < len(lines) and lines[index].startswith("#guard")):
                comments = []
        else:
            if line.strip():
                comments = []
            index += 1
    return guards


def main():
    problems = []
    blocks = read_blocks()
    guards = read_guards()
    by_label = {}
    for block in blocks:
        if block["label"] in by_label:
            problems.append(f"duplicate block label {block['label']}")
        by_label[block["label"]] = block
        block["guards"] = []

    headline = re.compile(r"^-- (\S+) \(`(\w+)\.ghci`\): (.*)$")
    follow = re.compile(r"^-- (\S+): (.*)$")
    for guard in guards:
        first = guard["comments"][0] if guard["comments"] else ""
        match = headline.match(first)
        if match:
            label, source, description = match.groups()
            block = by_label.get(label)
            if block is None:
                problems.append(f"guard at line {guard['line']}: no block {label}")
                continue
            if block["source"] != source or block["description"] != description:
                problems.append(f"{label}: source or description differs from the block")
            guard["role"] = "main"
        else:
            match = follow.match(first)
            if not match or match.group(1) not in by_label:
                problems.append(f"guard at line {guard['line']}: no label in {first!r}")
                continue
            label = match.group(1)
            guard["role"] = match.group(2)
        guard["label"] = label
        by_label[label]["guards"].append(guard)

    compared = 0
    numbers = 0
    fuel_report = []
    for block in blocks:
        label = block["label"]
        if not block["guards"]:
            problems.append(f"{label}: block without a guard")
            continue
        haskell_args = block["args"]
        if block["fn"] == "simplexPivot":
            if haskell_args[0].strip() != "1":
                problems.append(f"{label}: simplexPivot not started at pivot 1")
            haskell_args = haskell_args[1:]
        expected_args = []
        for argument in haskell_args:
            expected_args += haskell_atoms(argument, label)
        expected_result = haskell_atoms(block["result"], label)

        pivots = [int(m.group(1)) for m in re.finditer(r'^"simplexPivot: pivot (\d+): ', "\n".join(block["logs"]), re.M)]
        needed = max(pivots) if pivots else None
        is_fuel_block = block["source"] == "fuel"
        if is_fuel_block != bool(block["logs"]):
            problems.append(f"{label}: log lines and source file disagree")

        roles = []
        for guard in block["guards"]:
            atoms = lean_atoms(guard["text"], f"{label} (lean)")
            if atoms.count("==") != 1:
                problems.append(f"{label}: guard does not have exactly one ==")
                continue
            split = atoms.index("==")
            call, result = atoms[:split], atoms[split + 1:]
            function = call[0]
            if not (isinstance(function, str) and function.startswith("name:")):
                problems.append(f"{label}: guard does not start with a function name")
                continue
            function = function[5:]
            call = call[1:]
            fuel = None
            if function in FUEL_FIRST:
                fuel, call = call[0], call[1:]
            if function == "solve":
                if block["fn"] != "twoPhaseSimplex":
                    problems.append(f"{label}: solve guard on a block of {block['fn']}")
            elif function != block["fn"]:
                problems.append(f"{label}: guard calls {function}, block is {block['fn']}")
            if call != expected_args:
                problems.append(f"{label}: ARGUMENTS differ ({function}, fuel {fuel})")
            numbers += sum(1 for atom in call if isinstance(atom, Fraction))

            # the expected value
            if result == ["name:.error", "name:.outOfFuel"]:
                kind = "outOfFuel"
            elif function == "solve" and result == ["none"]:
                kind = "solve-none"
            else:
                if function == "solve":
                    if result[:1] != ["some"]:
                        problems.append(f"{label}: solve guard does not expect some")
                    result = result[1:]
                    kind = "solve-some"
                elif function in FUEL_FIRST or function == "pivot":
                    if result[:1] != ["name:.ok"]:
                        problems.append(f"{label}: {function} guard does not expect .ok")
                    result = result[1:]
                    kind = "ok"
                else:
                    kind = "pure"
                if any(isinstance(atom, str) and atom.startswith("name:") for atom in result):
                    problems.append(f"{label}: unexpected name in the expected value: {result[:6]}")
                if result != expected_result:
                    problems.append(f"{label}: RESULT differs ({function}, fuel {fuel})")
                numbers += sum(1 for atom in result if isinstance(atom, Fraction))
            compared += 1
            roles.append((function, None if fuel is None else int(fuel), kind))

        # which guards a block must have
        if not is_fuel_block:
            want_fuel = 1000 if block["fn"] in FUEL_FIRST else None
            kind = "ok" if (block["fn"] in FUEL_FIRST or block["fn"] == "pivot") else "pure"
            if roles != [(block["fn"], want_fuel, kind)]:
                problems.append(f"{label}: expected one guard with fuel {want_fuel}, got {roles}")
        else:
            want = [(block["fn"], needed, "ok"), (block["fn"], needed - 1, "outOfFuel"), (block["fn"], 1000, "ok")]
            if block["fn"] == "twoPhaseSimplex":
                want += [("solve", needed, "solve-some"), ("solve", needed - 1, "solve-none")]
            if roles != want:
                problems.append(f"{label}: fuel guards are {roles}, wanted {want}")
            fuel_report.append((label, block["fn"], pivots, needed, roles))

    total_guards = len(guards)
    print(f"blocks: {len(blocks)}  guards in the test file: {total_guards}  guards compared: {compared}")
    print(f"numbers compared (arguments and expected values): {numbers}")
    per_source = {}
    for block in blocks:
        per_source.setdefault(block["source"], [0, 0])
        per_source[block["source"]][0] += 1
        per_source[block["source"]][1] += len(block["guards"])
    for source, (count, guard_count) in per_source.items():
        print(f"  {source}.out: {count} blocks, {guard_count} guards")
    print("fuel blocks:")
    for label, function, pivots, needed, roles in fuel_report:
        print(f"  {label} {function}: pivot numbers logged {pivots}, largest {needed}; guards {roles}")
    if problems:
        print(f"{len(problems)} PROBLEMS")
        for problem in problems:
            print("  " + problem)
        return 1
    print("no mismatch")
    return 0


if __name__ == "__main__":
    sys.exit(main())
