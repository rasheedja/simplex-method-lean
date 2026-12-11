#!/usr/bin/env python3
"""Shows that an edit of a Lean file changed comments only.

For each file, takes the text at a git revision and the text in the working
tree, removes every comment (`/- ... -/`, nested, which covers doc and module
comments, and `-- ...` to the end of the line), drops blank lines and trailing
spaces, and compares what is left. Prints a unified diff of the code that is
left, which is empty when only comments changed.

    python3 docs/process/proof-total/check_comments_only.py <rev> <file>...
"""

import difflib
import subprocess
import sys


def strip_comments(text):
    out = []
    i = 0
    depth = 0
    n = len(text)
    while i < n:
        two = text[i:i + 2]
        if two == "/-":
            depth += 1
            i += 2
        elif two == "-/" and depth > 0:
            depth -= 1
            i += 2
        elif depth > 0:
            if text[i] == "\n":
                out.append("\n")
            i += 1
        elif two == "--":
            while i < n and text[i] != "\n":
                i += 1
        else:
            out.append(text[i])
            i += 1
    assert depth == 0
    lines = [line.rstrip() for line in "".join(out).split("\n")]
    return [line for line in lines if line]


def main():
    rev, files = sys.argv[1], sys.argv[2:]
    bad = 0
    for path in files:
        old = subprocess.run(["git", "show", f"{rev}:{path}"], check=True,
                             capture_output=True, text=True).stdout
        new = open(path, encoding="utf-8").read()
        a, b = strip_comments(old), strip_comments(new)
        diff = list(difflib.unified_diff(a, b, f"{rev}:{path} (code)", f"{path} (code)",
                                         lineterm="", n=1))
        if diff:
            bad += 1
            print(f"{path}: CODE DIFFERS ({len(a)} -> {len(b)} lines of code)")
            print("\n".join(diff))
        else:
            print(f"{path}: comments only ({len(a)} lines of code, identical)")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
