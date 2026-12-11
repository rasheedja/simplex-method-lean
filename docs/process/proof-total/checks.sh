#!/bin/sh
# The checks of the report that need no build. Run from the repository root:
#     sh docs/process/proof-total/checks.sh > docs/process/proof-total/checks.out 2>&1
# `command grep` because `grep` is a shell function on the author's machine.

echo "== 1. Banned words, whole word, in Linear/, Linear.lean, Test/, Test.lean"
command grep -rnw -e sorry -e axiom -e native_decide -e unsafe -e partial \
  Linear Linear.lean Test Test.lean
echo "(exit status of grep: $?; 1 means no hit)"

echo
echo "== 2. Files that must not change: git diff --stat against HEAD (empty means unchanged)"
git diff --stat HEAD -- Linear/Simplex/Spec.lean Linear/Simplex/SpecSanity.lean \
  Linear/Simplex/SpecTermination.lean Linear/Simplex/Types.lean Linear/Simplex/Util.lean \
  Linear/Simplex/Solver/TwoPhase.lean Test/TwoPhase.lean Test/Util.lean Test/Support.lean \
  lakefile.toml lake-manifest.json lean-toolchain flake.nix flake.lock
echo "(end of diff --stat)"
echo "and against fd728b2, the reviewed commit of proof/bland:"
git diff --stat fd728b2 -- Linear/Simplex/Spec.lean Linear/Simplex/SpecSanity.lean \
  Linear/Simplex/SpecTermination.lean Linear/Simplex/Types.lean Linear/Simplex/Util.lean \
  Linear/Simplex/Solver/TwoPhase.lean Test/TwoPhase.lean Test/Util.lean Test/Support.lean \
  lakefile.toml lake-manifest.json lean-toolchain flake.nix flake.lock
echo "(end of diff --stat)"

echo
echo "== 3. Every file that differs from HEAD, outside docs/"
git status --short -- . ':!docs'

echo
echo "== 4. SpecTerminationSanity.lean: the diff, by word"
git diff --word-diff=plain HEAD -- Linear/Simplex/SpecTerminationSanity.lean

echo
echo "== 5. Edited files: what changed outside comments"
python3 docs/process/proof-total/check_comments_only.py HEAD \
  Linear/Simplex/SpecTerminationSanity.lean Linear/Simplex/Proofs/Sound.lean \
  Linear/Simplex/Proofs/SimplexPivot.lean Linear/Simplex/Proofs/SimplexPivotTermination.lean \
  Linear/Simplex/Proofs/MapLemmas.lean Linear/Simplex/Proofs/Bland.lean \
  Linear/Simplex/Proofs/Termination.lean Linear.lean Test.lean
echo "(exit status: $?; 1 because the last three files have code changes, shown above)"

echo
echo "== 6. Test/Total.lean is what the generator writes from Test/TwoPhase.lean"
python3 docs/process/proof-total/gen_total_tests.py --check
echo "(exit status: $?)"

echo
echo "== 7. Guard counts"
for f in Test/TwoPhase.lean Test/Util.lean Test/Total.lean; do
  echo "$f: $(command grep -c '^#guard' "$f")"
done

echo
echo "== 8. The README's Lean example is a guard of Test/Total.lean, verbatim"
python3 - <<'PY'
readme = open("README.md", encoding="utf-8").read()
block = readme.split("```lean\n", 1)[1].split("```", 1)[0]
tests = open("Test/Total.lean", encoding="utf-8").read()
print("first lean block of README.md:", len(block.split("\n")) - 1, "lines, starts with",
      repr(block.split("\n")[0]))
print("occurs in Test/Total.lean:", tests.count(block), "time(s), followed by a blank line:",
      (block + "\n") in tests)
PY
