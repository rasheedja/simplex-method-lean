#!/usr/bin/env python3
"""Writes Test/TwoPhase.lean from the Haskell output files in this directory.

    python3 gen_tests.py            write Test/TwoPhase.lean
    python3 gen_tests.py --check    exit 1 if Test/TwoPhase.lean is not what would be written
    python3 gen_tests.py --mutate F write to F the same guards with one number of every
                                    expected value changed, so that every guard must fail
    python3 gen_tests.py --from O F write to F the guards of the output file O alone
                                    (for `random.ghci`, whose output is not kept)

The output files (`*.out`) are what the `*.ghci` scripts print when run against
the Haskell library. Each block of an output file is

    == label | description
    fn: the function called
    arg: one line per argument, as the Haskell `show`s it
    log: (fuel.out only) the Info lines the call logged
    result: the result, as the Haskell `show`s it

and becomes one `#guard` that calls the Lean function of the same name on the
same arguments and compares with the same result. Nothing here computes an
expected value: the script only rewrites Haskell syntax as Lean syntax. Two
things are added on the Lean side, because the Haskell has no counterpart:

* the fuel argument, 1000 except in the blocks of `fuel.out`, where it is the
  largest pivot number in the block's log (see `fuel.ghci`);
* `.ok` around the result of a function that returns `Except SolverError _`.

A block of `errors.out` ends in

    error: the text of the exception the Haskell call threw, as a `show`n string

where the others have a `result:` line. Its `#guard` compares with
`.error (.impossible "<that text>")`.
"""

import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
TARGET = HERE.parents[1] / "TwoPhase.lean"
SOURCES = ["solver", "functions", "fuel", "gaps", "errors", "further"]
WIDTH = 100
DEFAULT_FUEL = 1000

# ---------------------------------------------------------------------------
# Reading what Haskell's `show` prints
# ---------------------------------------------------------------------------

TOKEN = re.compile(r"\s*(?:(\d+)|([A-Za-z_][A-Za-z0-9_']*)|(\S))")


def tokenize(text):
    tokens, position = [], 0
    text = text.rstrip()
    while position < len(text):
        match = TOKEN.match(text, position)
        if not match:
            raise ValueError(f"cannot read {text[position:position + 20]!r}")
        number, name, symbol = match.groups()
        if number is not None:
            tokens.append(("int", int(number)))
        elif name is not None:
            tokens.append(("name", name))
        else:
            tokens.append(("sym", symbol))
        position = match.end()
    return tokens


class Parser:
    """A value is one of
    ("int", n), ("rat", numerator, denominator), ("list", [values]),
    ("tuple", [values]), ("con", name, [arguments]), ("rec", name, {field: value}),
    ("fromList", list value)."""

    def __init__(self, text):
        self.tokens = tokenize(text)
        self.index = 0

    def peek(self):
        return self.tokens[self.index] if self.index < len(self.tokens) else ("end", None)

    def take(self):
        token = self.peek()
        self.index += 1
        return token

    def expect(self, symbol):
        token = self.take()
        if token != ("sym", symbol):
            raise ValueError(f"expected {symbol!r}, got {token!r}")

    def at(self, symbol):
        return self.peek() == ("sym", symbol)

    def whole(self):
        value = self.expression()
        if self.peek()[0] != "end":
            raise ValueError(f"unexpected {self.peek()!r}")
        return value

    def expression(self):
        left = self.application()
        if self.at("%"):
            self.take()
            right = self.application()
            if left[0] != "int" or right[0] != "int":
                raise ValueError("% between values that are not integers")
            return ("rat", left[1], right[1])
        return left

    def starts_atom(self):
        kind, value = self.peek()
        if kind == "int":
            return True
        if kind == "name":
            return value == "fromList" or value[0].isupper()
        return kind == "sym" and value in "(["

    def application(self):
        kind, value = self.peek()
        if kind == "name" and value == "fromList":
            self.take()
            return ("fromList", self.atom())
        if kind == "name" and value[0].isupper():
            self.take()
            if self.at("{"):
                return ("rec", value, self.fields())
            arguments = []
            while self.starts_atom():
                arguments.append(self.atom())
            return ("con", value, arguments)
        return self.atom()

    def fields(self):
        self.expect("{")
        fields = {}
        while True:
            kind, name = self.take()
            if kind != "name":
                raise ValueError(f"expected a field name, got {name!r}")
            self.expect("=")
            fields[name] = self.expression()
            if self.at(","):
                self.take()
                continue
            self.expect("}")
            return fields

    def sequence(self, close):
        items = []
        if self.at(close):
            self.take()
            return items
        while True:
            items.append(self.expression())
            if self.at(","):
                self.take()
                continue
            self.expect(close)
            return items

    def atom(self):
        kind, value = self.take()
        if kind == "int":
            return ("int", value)
        if kind == "sym" and value == "-":
            kind, value = self.take()
            if kind != "int":
                raise ValueError("- before something that is not a number")
            return ("int", -value)
        if kind == "sym" and value == "(":
            items = self.sequence(")")
            return items[0] if len(items) == 1 else ("tuple", items)
        if kind == "sym" and value == "[":
            return ("list", self.sequence("]"))
        if kind == "name" and value == "fromList":
            return ("fromList", self.atom())
        if kind == "name" and value[0].isupper():
            if self.at("{"):
                return ("rec", value, self.fields())
            return ("con", value, [])
        raise ValueError(f"unexpected {value!r}")


def parse(text):
    return Parser(text).whole()


# ---------------------------------------------------------------------------
# Laying out Lean text (a small Wadler-style pretty printer)
# ---------------------------------------------------------------------------


def text(string):
    return ("text", string)


def cat(*docs):
    return ("cat", docs)


def line(flat=" "):
    """`flat` when the enclosing group fits on the line, a line break otherwise."""
    return ("line", flat)


def nest(indent, doc):
    return ("nest", indent, doc)


def align(doc):
    """Line breaks inside `doc` indent to the column `doc` starts at."""
    return ("align", doc)


def group(doc):
    return ("group", doc)


def ifflat(flat, broken):
    return ("ifflat", flat, broken)


def fits(room, items):
    """Does the text up to the next line break fit in `room` columns? `items` is a
    stack, top last."""
    items = list(items)
    while room >= 0:
        if not items:
            return True
        indent, mode, doc = items.pop()
        kind = doc[0]
        if kind == "text":
            room -= len(doc[1])
        elif kind == "cat":
            items.extend((indent, mode, part) for part in reversed(doc[1]))
        elif kind == "nest":
            items.append((indent, mode, doc[2]))
        elif kind in ("align", "group"):
            items.append((indent, mode, doc[1]))
        elif kind == "ifflat":
            room -= len(doc[1] if mode == "flat" else doc[2])
        elif kind == "line":
            if mode == "break":
                return True
            room -= len(doc[1])
    return False


def layout(doc, width=WIDTH):
    out, column = [], 0
    stack = [(0, "break", doc)]
    while stack:
        indent, mode, doc = stack.pop()
        kind = doc[0]
        if kind == "text":
            out.append(doc[1])
            column += len(doc[1])
        elif kind == "cat":
            stack.extend((indent, mode, part) for part in reversed(doc[1]))
        elif kind == "nest":
            stack.append((indent + doc[1], mode, doc[2]))
        elif kind == "align":
            stack.append((column, mode, doc[1]))
        elif kind == "ifflat":
            string = doc[1] if mode == "flat" else doc[2]
            out.append(string)
            column += len(string)
        elif kind == "line":
            if mode == "flat":
                out.append(doc[1])
                column += len(doc[1])
            else:
                out.append("\n" + " " * indent)
                column = indent
        elif kind == "group":
            flat = fits(width - column, stack + [(indent, "flat", doc[1])])
            stack.append((indent, "flat" if flat else "break", doc[1]))
    return "".join(out)


def application(head, arguments, indent=2):
    parts = [text(head)]
    for argument in arguments:
        parts.append(nest(indent, cat(line(), argument)))
    return group(cat(*parts))


def parenthesised(doc):
    return cat(text("("), align(doc), text(")"))


def bracketed(open_, items, close):
    """`[a, b]` on one line, or one item per line with leading commas."""
    if not items:
        return text(open_ + close)
    parts = [ifflat(open_, open_ + " "), items[0]]
    for item in items[1:]:
        parts.append(line(""))
        parts.append(text(", "))
        parts.append(item)
    parts.append(ifflat(close, " " + close))
    return group(align(cat(*parts)))


def anonymous(items):
    """`⟨a, b⟩`"""
    parts = [text("⟨"), items[0]]
    for item in items[1:]:
        parts.append(text(","))
        parts.append(line())
        parts.append(item)
    parts.append(text("⟩"))
    return group(align(cat(*parts)))


def tuple_doc(items):
    parts = [text("("), items[0]]
    for item in items[1:]:
        parts.append(text(","))
        parts.append(line())
        parts.append(item)
    parts.append(text(")"))
    return group(align(cat(*parts)))


def structure(fields):
    """`{ a := x, b := y }` on one line, or one field per line."""
    parts = []
    for index, (name, value) in enumerate(fields):
        if index:
            parts.append(line(", "))
        parts.append(cat(text(name + " := "), value))
    return group(align(cat(text("{ "), nest(2, cat(*parts)), text(" }"))))


# ---------------------------------------------------------------------------
# Haskell values as Lean terms, by type
# ---------------------------------------------------------------------------


def L(element):
    return ("list", element)


def M(element):
    return ("maybe", element)


def T(*elements):
    return ("tuple", elements)


def E(left, right):
    return ("either", left, right)


VAR, NUM, BOOL = "Var", "Num", "Bool"
VAR_LIT_MAP, VAR_SET, DICT, DICT_VALUE = "VarLitMap", "VarSet", "Dict", "DictValue"
CONSTRAINT, OBJECTIVE, DOMAIN = "PolyConstraint", "ObjectiveFunction", "VarDomain"
DOMAIN_MAP, RAW_DOMAIN_MAP = "VarDomainMap", "Map Var VarDomain"
FEASIBLE, OUTCOME, OBJECTIVE_RESULT = "FeasibleSystem", "OptimisationOutcome", "ObjectiveResult"
RESULT, TRANSFORM, FURTHER_ERROR = "SimplexResult", "VarTransform", "FurtherObjectiveError"


def maybe_parens(doc, atom):
    return parenthesised(doc) if atom else doc


def unwrap(node, kind, name=None):
    if node[0] != kind or (name is not None and node[1] != name):
        raise ValueError(f"expected {kind} {name or ''}, got {node!r}")
    return node


def entries(node):
    """The list under a `fromList`."""
    return unwrap(unwrap(node, "fromList")[1], "list")[1]


def pair(node, left, right):
    items = unwrap(node, "tuple")[1]
    if len(items) != 2:
        raise ValueError(f"expected a pair, got {node!r}")
    return tuple_doc([render(items[0], left), render(items[1], right)])


def render(node, type_, atom=False):
    """The Lean term for a Haskell value of the given type. `atom` asks for a
    term that can stand as a function argument."""
    if type_ == VAR:
        number = unwrap(node, "int")[1]
        if number < 0:
            raise ValueError("a negative variable id")
        return text(str(number))
    if type_ == NUM:
        _, numerator, denominator = unwrap(node, "rat")
        string = str(numerator) if denominator == 1 else f"{numerator} / {denominator}"
        simple = numerator >= 0 and denominator == 1
        return text(string if simple or not atom else f"({string})")
    if type_ == BOOL:
        return text({"True": "true", "False": "false"}[unwrap(node, "con")[1]])
    if isinstance(type_, tuple) and type_[0] == "list":
        return bracketed("[", [render(item, type_[1]) for item in unwrap(node, "list")[1]], "]")
    if isinstance(type_, tuple) and type_[0] == "maybe":
        unwrap(node, "con")
        if node[1] == "Nothing":
            return text("none")
        return maybe_parens(application("some", [render(node[2][0], type_[1], True)]), atom)
    if isinstance(type_, tuple) and type_[0] == "tuple":
        items = unwrap(node, "tuple")[1]
        if len(items) != len(type_[1]):
            raise ValueError(f"expected {len(type_[1])} components, got {node!r}")
        return tuple_doc([render(item, element) for item, element in zip(items, type_[1])])
    if isinstance(type_, tuple) and type_[0] == "either":
        # Haskell's `Either` is `Except` in the port: `Left` is `.error`, `Right` is `.ok`.
        _, name, arguments = unwrap(node, "con")
        if name not in ("Left", "Right") or len(arguments) != 1:
            raise ValueError(f"expected Left or Right of one value, got {node!r}")
        head, inner = (".error", type_[1]) if name == "Left" else (".ok", type_[2])
        return maybe_parens(application(head, [render(arguments[0], inner, True)]), atom)
    if type_ == FURTHER_ERROR:
        _, name, arguments = unwrap(node, "con", "NotOriginalVars")
        if len(arguments) != 1:
            raise ValueError(f"expected one set of variables, got {node!r}")
        return maybe_parens(application(".notOriginalVars", [render(arguments[0], VAR_SET, True)]), atom)
    if type_ == VAR_LIT_MAP:
        items = [pair(entry, VAR, NUM) for entry in entries(node)]
        return maybe_parens(application("varLitMap", [bracketed("[", items, "]")]), atom)
    if type_ == VAR_SET:
        items = [render(entry, VAR) for entry in entries(node)]
        return maybe_parens(application("varSet", [bracketed("[", items, "]")]), atom)
    if type_ == DICT:
        items = [pair(entry, VAR, DICT_VALUE) for entry in entries(node)]
        return maybe_parens(application("dict", [bracketed("[", items, "]")]), atom)
    if type_ == DICT_VALUE:
        fields = unwrap(node, "rec", "DictValue")[2]
        return anonymous([render(fields["varMapSum"], VAR_LIT_MAP), render(fields["constant"], NUM)])
    if type_ == CONSTRAINT:
        _, name, fields = unwrap(node, "rec")
        head = {"LEQ": ".leq", "GEQ": ".geq", "EQ": ".eq"}[name]
        arguments = [render(fields["lhs"], VAR_LIT_MAP, True), render(fields["rhs"], NUM, True)]
        return maybe_parens(application(head, arguments), atom)
    if type_ == OBJECTIVE:
        _, name, fields = unwrap(node, "rec")
        head = {"Max": ".max", "Min": ".min"}[name]
        return maybe_parens(application(head, [render(fields["objective"], VAR_LIT_MAP, True)]), atom)
    if type_ == DOMAIN:
        fields = unwrap(node, "rec", "Bounded")[2]
        return anonymous([render(fields["lowerBound"], M(NUM)), render(fields["upperBound"], M(NUM))])
    if type_ == DOMAIN_MAP:
        fields = unwrap(node, "rec", "VarDomainMap")[2]
        items = [pair(entry, VAR, DOMAIN) for entry in entries(fields["unVarDomainMap"])]
        return maybe_parens(application("varDomainMap", [bracketed("[", items, "]")]), atom)
    if type_ == RAW_DOMAIN_MAP:
        items = [pair(entry, VAR, DOMAIN) for entry in entries(node)]
        return maybe_parens(application("mapOf", [bracketed("[", items, "]")]), atom)
    if type_ == FEASIBLE:
        fields = unwrap(node, "rec", "FeasibleSystem")[2]
        return structure(
            [
                ("dict", render(fields["dict"], DICT)),
                ("slackVars", render(fields["slackVars"], L(VAR))),
                ("artificialVars", render(fields["artificialVars"], L(VAR))),
                ("objectiveVar", render(fields["objectiveVar"], VAR)),
            ]
        )
    if type_ == OUTCOME:
        if node[0] == "con" and node[1] == "Unbounded":
            return text(".unbounded")
        fields = unwrap(node, "rec", "Optimal")[2]
        return maybe_parens(application(".optimal", [render(fields["varValMap"], VAR_LIT_MAP, True)]), atom)
    if type_ == OBJECTIVE_RESULT:
        fields = unwrap(node, "rec", "ObjectiveResult")[2]
        return structure(
            [
                ("objectiveFunction", render(fields["objectiveFunction"], OBJECTIVE)),
                ("outcome", render(fields["outcome"], OUTCOME)),
            ]
        )
    if type_ == RESULT:
        fields = unwrap(node, "rec", "SimplexResult")[2]
        return structure(
            [
                ("feasibleSystem", render(fields["feasibleSystem"], M(FEASIBLE))),
                ("objectiveResults", render(fields["objectiveResults"], L(OBJECTIVE_RESULT))),
                ("transforms", render(fields["transforms"], L(TRANSFORM))),
                ("originalVars", render(fields["originalVars"], VAR_SET)),
            ]
        )
    if type_ == TRANSFORM:
        _, name, fields = unwrap(node, "rec")
        if name == "AddUpperBound":
            head, arguments = ".addUpperBound", [(fields["var"], VAR), (fields["bound"], NUM)]
        elif name == "Shift":
            head = ".shift"
            arguments = [(fields["originalVar"], VAR), (fields["shiftedVar"], VAR), (fields["shiftBy"], NUM)]
        elif name == "Split":
            head = ".split"
            arguments = [(fields["originalVar"], VAR), (fields["posVar"], VAR), (fields["negVar"], VAR)]
        elif name == "Fix":
            head, arguments = ".fix", [(fields["var"], VAR), (fields["value"], NUM)]
        else:
            raise ValueError(f"unknown transform {name}")
        return maybe_parens(application(head, [render(value, t, True) for value, t in arguments]), atom)
    raise ValueError(f"no rendering for type {type_!r}")


# ---------------------------------------------------------------------------
# The functions under test
# ---------------------------------------------------------------------------

# name: (takes fuel, argument types, result type, returns Except)
# `simplexPivot` is special: its first Haskell argument is the log-only pivot
# number, which is dropped; the Lean function has the fuel in that place.
FUNCTIONS = {
    "twoPhaseSimplex": (True, [DOMAIN_MAP, L(OBJECTIVE), L(CONSTRAINT)], RESULT, True),
    "findFeasibleSolution": (True, [L(CONSTRAINT)], M(FEASIBLE), True),
    "findFeasibleSolutionReserving": (True, [VAR_SET, L(CONSTRAINT)], M(FEASIBLE), True),
    "optimizeFeasibleSystem": (True, [OBJECTIVE, FEASIBLE], OUTCOME, True),
    "optimizeFurther": (True, [RESULT, OBJECTIVE], E(FURTHER_ERROR, M(OUTCOME)), True),
    "runPhaseOne": (True, [VAR_SET, L(CONSTRAINT)], M(FEASIBLE), True),
    "optimizeAllObjectives": (
        True,
        [VAR_SET, L(TRANSFORM), FEASIBLE, L(T(OBJECTIVE, OBJECTIVE))],
        L(OBJECTIVE_RESULT),
        True,
    ),
    "simplexPivot": (True, [VAR, DICT], M(DICT), True),
    "pivot": (False, [VAR, VAR, DICT], DICT, True),
    "preprocess": (
        False,
        [VAR_SET, L(OBJECTIVE), DOMAIN_MAP, L(CONSTRAINT)],
        T(L(OBJECTIVE), L(CONSTRAINT), L(TRANSFORM)),
        False,
    ),
    "postprocess": (False, [VAR_SET, L(TRANSFORM), OUTCOME], OUTCOME, False),
    "computeObjective": (False, [OBJECTIVE, VAR_LIT_MAP], NUM, False),
    "collectAllVars": (False, [L(OBJECTIVE), L(CONSTRAINT)], VAR_SET, False),
    "generateTransform": (False, [RAW_DOMAIN_MAP, VAR, T(L(TRANSFORM), VAR)], T(L(TRANSFORM), VAR), False),
    "getTransform": (False, [VAR, VAR, DOMAIN], T(L(TRANSFORM), VAR), False),
    "applyTransforms": (False, [L(TRANSFORM), OBJECTIVE, L(CONSTRAINT)], T(OBJECTIVE, L(CONSTRAINT)), False),
    "applyTransform": (False, [TRANSFORM, T(OBJECTIVE, L(CONSTRAINT))], T(OBJECTIVE, L(CONSTRAINT)), False),
    "applyTransformToObjective": (False, [TRANSFORM, OBJECTIVE], OBJECTIVE, False),
    "applyTransformToConstraints": (False, [TRANSFORM, L(CONSTRAINT)], L(CONSTRAINT), False),
    "applyShiftToObjective": (False, [VAR, VAR, NUM, OBJECTIVE], OBJECTIVE, False),
    "applyShiftToConstraint": (False, [VAR, VAR, NUM, CONSTRAINT], CONSTRAINT, False),
    "applySplitToObjective": (False, [VAR, VAR, VAR, OBJECTIVE], OBJECTIVE, False),
    "applySplitToConstraint": (False, [VAR, VAR, VAR, CONSTRAINT], CONSTRAINT, False),
    "applyFixToConstraint": (False, [VAR, NUM, CONSTRAINT], CONSTRAINT, False),
    "shiftVarInMap": (False, [VAR, VAR, NUM, VAR_LIT_MAP], T(VAR_LIT_MAP, NUM), False),
    "splitVarInMap": (False, [VAR, VAR, VAR, VAR_LIT_MAP], VAR_LIT_MAP, False),
    "unapplyTransformsToVarMap": (False, [L(TRANSFORM), VAR_LIT_MAP], VAR_LIT_MAP, False),
    "unapplyTransformToVarMap": (False, [TRANSFORM, VAR_LIT_MAP], VAR_LIT_MAP, False),
    "isConstantConstraint": (False, [CONSTRAINT], BOOL, False),
    "isContradiction": (False, [CONSTRAINT], BOOL, False),
    "contradictingConstantConstraints": (False, [L(CONSTRAINT)], L(CONSTRAINT), False),
}

# The exported functions that must have at least one `#guard` each.
REQUIRED = [
    "pivot", "preprocess", "postprocess", "getTransform", "generateTransform", "collectAllVars",
    "computeObjective", "shiftVarInMap", "splitVarInMap", "applyTransforms", "applyTransform",
    "applyTransformToObjective", "applyTransformToConstraints", "applyShiftToObjective",
    "applyShiftToConstraint", "applySplitToObjective", "applySplitToConstraint",
    "unapplyTransformsToVarMap", "unapplyTransformToVarMap", "findFeasibleSolution",
    "optimizeFeasibleSystem", "twoPhaseSimplex", "findFeasibleSolutionReserving",
    "optimizeFurther",
]  # fmt: skip

PIVOT_LINE = re.compile(r'^"simplexPivot: pivot (\d+): ')


def read_blocks(source):
    """The sections and blocks of one output file, in order. `source` is the name
    of an output file of this directory without `.out`, or a path to one."""
    path = source if isinstance(source, pathlib.Path) else HERE / f"{source}.out"
    source = path.stem
    items, block = [], None
    for number, raw in enumerate(path.read_text().splitlines(), 1):
        if raw.startswith("## "):
            block = None
            items.append(("section", raw[3:].strip()))
        elif raw.startswith("== "):
            label, _, description = raw[3:].partition(" | ")
            block = {"source": source, "label": label.strip(), "description": description.strip(),
                     "args": [], "logs": [], "fn": None, "result": None, "error": None}  # fmt: skip
            items.append(("block", block))
        elif block is None:
            raise ValueError(f"{source}.out:{number}: text outside a block: {raw[:60]!r}")
        elif raw.startswith("fn: "):
            block["fn"] = raw[4:].strip()
        elif raw.startswith("arg: "):
            block["args"].append(raw[5:])
        elif raw.startswith("log: "):
            block["logs"].append(raw[5:])
        elif raw.startswith("result: "):
            block["result"] = raw[8:]
        elif raw.startswith("error: "):
            block["error"] = raw[7:]
        else:
            raise ValueError(f"{source}.out:{number}: unexpected line: {raw[:60]!r}")
    for kind, block in items:
        if kind != "block":
            continue
        # exactly one of a result and an error
        if block["fn"] is None or (block["result"] is None) == (block["error"] is None):
            raise ValueError(f"{source}.out: block {block['label']} is incomplete")
    return items


PLAIN_STRING = re.compile(r'"([^"\\]*)"')


def shown_string(shown):
    """The string a Haskell `show` printed. Only strings that `show` prints as
    they are (no quote, no backslash escape) are taken, so the same characters
    between the same quotes are that string as a Lean literal."""
    match = PLAIN_STRING.fullmatch(shown.strip())
    if not match:
        raise ValueError(f"not a plain string: {shown!r}")
    return match.group(1)


def mutate(node):
    """The same value with its first number increased by one, or None if it has
    no number or truth value to change."""
    kind = node[0]
    if kind == "int":
        return ("int", node[1] + 1)
    if kind == "rat":
        return ("rat", node[1] + node[2], node[2])
    if kind == "con" and node[1] in ("True", "False") and not node[2]:
        return ("con", "False" if node[1] == "True" else "True", [])
    if kind == "fromList":
        changed = mutate(node[1])
        return None if changed is None else ("fromList", changed)
    if kind in ("list", "tuple", "con"):
        children = node[1] if kind != "con" else node[2]
        for index, child in enumerate(children):
            changed = mutate(child)
            if changed is not None:
                children = children[:index] + [changed] + children[index + 1:]
                return (kind, children) if kind != "con" else ("con", node[1], children)
        return None
    if kind == "rec":
        for field, child in node[2].items():
            changed = mutate(child)
            if changed is not None:
                return ("rec", node[1], {**node[2], field: changed})
        return None
    raise ValueError(f"cannot mutate {node!r}")


def guard(call, expected):
    return layout(
        group(cat(text("#guard"), nest(2, cat(line(), call, nest(2, cat(line(), text("== "), align(expected)))))))
    )


def call_doc(name, fuel, arguments):
    leading = [] if fuel is None else [text(str(fuel))]
    return application(name, leading + arguments, indent=4)


def block_guards(block, mutating):
    """The Lean text of one block: comment lines and `#guard`s."""
    name = block["fn"]
    takes_fuel, argument_types, result_type, excepts = FUNCTIONS[name]
    shown = block["args"]
    if name == "simplexPivot":
        if shown[0].strip() != "1":
            raise ValueError(f"{block['label']}: simplexPivot must start at pivot 1")
        shown = shown[1:]
    if len(shown) != len(argument_types):
        raise ValueError(f"{block['label']}: {name} takes {len(argument_types)} arguments")
    arguments = [render(parse(value), type_, True) for value, type_ in zip(shown, argument_types)]
    origin = f"-- {block['label']} (`{block['source']}.ghci`): {block['description']}"

    if block["error"] is not None:
        # The Haskell call threw. Its message is the expected message.
        if not excepts:
            raise ValueError(f"{block['label']}: {name} cannot throw in Lean")
        if block["logs"]:
            raise ValueError(f"{block['label']}: a block with an error cannot set the fuel")
        message = shown_string(block["error"])
        if mutating:
            message += " (changed)"
        fuel = DEFAULT_FUEL if takes_fuel else None
        return [origin, guard(call_doc(name, fuel, arguments), text(f'.error (.impossible "{message}")'))]

    result = parse(block["result"])
    if mutating:
        result = mutate(result)
        if result is None:
            return None
    value = render(result, result_type, excepts)
    expected = application(".ok", [value]) if excepts else value

    if not block["logs"]:
        fuel = DEFAULT_FUEL if takes_fuel else None
        return [origin, guard(call_doc(name, fuel, arguments), expected)]

    pivots = [int(m.group(1)) for m in map(PIVOT_LINE.match, block["logs"]) if m]
    if not pivots:
        raise ValueError(f"{block['label']}: no simplexPivot line in the log")
    needed = max(pivots)
    lines = [
        origin,
        f"-- the largest pivot number in the Haskell log is {needed}: fuel {needed} is enough",
        guard(call_doc(name, needed, arguments), expected),
    ]
    if mutating:
        return lines
    lines += [
        f"-- {block['label']}: fuel {needed - 1} is not",
        guard(call_doc(name, needed - 1, arguments), text(".error .outOfFuel")),
        f"-- {block['label']}: more fuel does not change the result",
        guard(call_doc(name, DEFAULT_FUEL, arguments), expected),
    ]
    if name == "twoPhaseSimplex":
        lines += [
            f"-- {block['label']}: `solve` gives the same answer, and no answer without the fuel",
            guard(call_doc("solve", needed, arguments), application("some", [render(result, result_type, True)])),
            guard(call_doc("solve", needed - 1, arguments), text("none")),
        ]
    return lines


HEADER = """\
import Linear.Simplex.Solver.TwoPhase
import Test.Support

/-!
# Tests for `Linear.Simplex.Solver.TwoPhase`

This file is written by `Test/haskell-expected/two-phase/gen_tests.py`.
Do not edit it by hand: change the `.ghci` scripts there, rerun them against the
Haskell library and rerun the generator.

Every `#guard` calls a Lean function on the arguments a Haskell run printed and
compares the whole result with the result that run printed. The comment above a
`#guard` names its block by label and its script; the block is in the output
file of that script (`solver.out` for `solver.ghci`, and so on). "spec N" is
the line of `TwoPhaseSpec.hs` a case is taken from; a case without one is not
in that file.

The Haskell has no fuel. The tests pass 1000, except under "Fuel", where the
amount is the largest pivot number the Haskell logged for that run.

Under "Calls to `error`" the Haskell call threw, and the expected value is
`.error (.impossible _)` with the text of that exception.

`optimizeFurther` returns the Haskell's `Either` as an `Except` inside the
`Except` of the fuel: `.ok (.error _)` is a `Left` and `.ok (.ok _)` a `Right`.
-/

namespace Linear.Simplex.Test
"""

FOOTER = "\nend Linear.Simplex.Test\n"


def generate(mutating=False, sources=SOURCES):
    parts = [HEADER]
    counts = {"blocks": 0, "guards": 0, "skipped": 0}
    used = set()
    labels = set()
    for source in sources:
        for kind, item in read_blocks(source):
            if kind == "section":
                parts.append(f"\n/-! ## {item} -/\n")
                continue
            if item["label"] in labels:
                raise ValueError(f"duplicate label {item['label']}")
            labels.add(item["label"])
            if item["fn"] not in FUNCTIONS:
                raise ValueError(f"{item['label']}: unknown function {item['fn']}")
            lines = block_guards(item, mutating)
            if lines is None:
                counts["skipped"] += 1
                continue
            used.add(item["fn"])
            counts["blocks"] += 1
            counts["guards"] += sum(1 for entry in lines if entry.startswith("#guard"))
            parts.append("\n" + "\n".join(lines) + "\n")
    missing = [name for name in REQUIRED if name not in used]
    if missing and not mutating and sources is SOURCES:
        raise ValueError(f"no block for {missing}")
    parts.append(FOOTER)
    return "".join(parts), counts, used


def main(arguments):
    if arguments[:1] == ["--mutate"]:
        content, counts, _ = generate(mutating=True)
        pathlib.Path(arguments[1]).write_text(content)
        print(f"{counts['guards']} guards that must fail, {counts['skipped']} blocks without a number to change")
        return 0
    if arguments[:1] == ["--from"]:
        content, counts, _ = generate(sources=[pathlib.Path(arguments[1]).resolve()])
        pathlib.Path(arguments[2]).write_text(content)
        print(f"wrote {arguments[2]}: {counts['blocks']} blocks, {counts['guards']} guards")
        return 0
    content, counts, used = generate()
    if arguments[:1] == ["--check"]:
        if TARGET.read_text() != content:
            print(f"{TARGET} is not what the output files give")
            return 1
        print(f"{TARGET.name} matches: {counts['blocks']} blocks, {counts['guards']} guards")
        return 0
    TARGET.write_text(content)
    print(f"wrote {TARGET}: {counts['blocks']} blocks, {counts['guards']} guards, {len(used)} functions")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
