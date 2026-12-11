#!/bin/sh
# Rebuilds the amended stage from the planner's stage 3 and checks it. Run from anywhere:
#     sh docs/process/followups/amendment-scratch/rebuild-amend.sh
# build/c3 is the planner's stage 3 (the base commit b487869 plus lean_c1.py, lean_c2.py,
# lean_c3.py, scripts_c3.py, haskell-out/c3 and gen_tests.py); it is made if it is missing.
# build/a is build/c3 plus lean_amend.py and scripts_amend.py, with Test/TwoPhase.lean written
# by the unchanged gen_tests.py from haskell-out/a/*.out: what the amended recording scripts
# print on the Haskell of stage 3 plus hs_amend.py.
# Written next to this script: a.diff (Linear/ against stage 3), a-tests.diff, a-scripts.diff,
# a-build.log, inventory-c3.out, inventory-a.out, invdiff-c3-a.out, axioms-a.out.
# Delete build/ afterwards: it holds two .lake directories.
set -e
W=/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups
A=$W/docs/process/followups/amendment-scratch
S=$W/docs/process/followups/scratch
E=docs/process/port-two-phase/haskell-expected
B=$A/build
build() {
  ( cd "$B/$1" && { nix develop "$W" -c lake build; nix develop "$W" -c lake build Test; } > "$A/$1-build.log" 2>&1 \
      && echo "$1: built, $(grep -v "Git tree .* is dirty" "$A/$1-build.log" | grep -c -e warning -e error) lines with warning or error (nix's note that the worktree is dirty not counted)" )
  ( cd "$B/$1" && nix develop "$W" -c lake env lean docs/process/proof-bland/impl-review-scratch/Inventory.lean \
      2>/dev/null > "$A/inventory-$1.out" )
}
if [ ! -d "$B/c3/.lake" ]; then
  rm -rf "$B/c3"; mkdir -p "$B/c3"
  ( cd "$W" && git archive b487869 Linear Linear.lean Test Test.lean lakefile.toml lake-manifest.json lean-toolchain \
      $E docs/process/proof-total docs/process/proof-bland/impl-review-scratch/Inventory.lean | tar -x -C "$B/c3" )
  for n in 1 2 3; do python3 "$S/lean_c$n.py" "$B/c3"; done
  python3 "$S/scripts_c3.py" "$B/c3/$E"
  cp "$S/haskell-out/c3/"*.out "$B/c3/$E/"
  ( cd "$B/c3" && python3 "$E/gen_tests.py" )
fi
build c3
rm -rf "$B/a"
rsync -a "$B/c3/" "$B/a/"
python3 "$A/lean_amend.py" "$B/a"
python3 "$A/scripts_amend.py" "$B/a/$E"
cp "$A/haskell-out/a/"*.out "$B/a/$E/"
( cd "$B/a" && python3 "$E/gen_tests.py" )
build a
strip() { sed -E 's/^((---|\+\+\+) [^[:space:]]+)[[:space:]].*$/\1/'; }
( cd "$B" && { diff -ru c3/Linear a/Linear || true; } | strip > "$A/a.diff" )
( cd "$B" && { diff -u c3/Test/TwoPhase.lean a/Test/TwoPhase.lean || true; } | strip > "$A/a-tests.diff" )
( cd "$B" && { diff -u c3/$E/solver.ghci a/$E/solver.ghci || true; diff -u c3/$E/errors.ghci a/$E/errors.ghci || true; } | strip > "$A/a-scripts.diff" )
python3 "$S/invdiff.py" "$A/inventory-c3.out" "$A/inventory-a.out" > "$A/invdiff-c3-a.out"
( cd "$B/a" && nix develop "$W" -c lake env lean docs/process/proof-total/Axioms.lean 2>/dev/null > "$A/axioms-a.out" )
diff "$B/a/docs/process/proof-total/axioms.out" "$A/axioms-a.out" && echo "axioms: as recorded in docs/process/proof-total/axioms.out"
grep -rnw -e sorry -e axiom -e native_decide -e unsafe -e partial "$B/a/Linear" "$B/a/Linear.lean" "$B/a/Test" "$B/a/Test.lean" || echo "banned words: none"
for f in Linear/Simplex/Spec.lean Linear/Simplex/SpecSanity.lean Linear/Simplex/SpecTermination.lean \
    Linear/Simplex/SpecTerminationSanity.lean Linear/Simplex/Types.lean Linear/Simplex/Util.lean \
    Linear/Simplex/Proofs/Termination.lean Linear/Simplex/Solver/Total.lean Linear/Simplex/Proofs/Sound.lean \
    Linear/Simplex/Proofs/Fuel.lean Test/Total.lean Test/Util.lean Test/Support.lean; do
  cmp -s "$B/c3/$f" "$B/a/$f" && echo "as in stage 3: $f" || echo "CHANGED against stage 3: $f"
done
( cd "$W" && for f in Linear/Simplex/Spec.lean Linear/Simplex/SpecSanity.lean Linear/Simplex/SpecTermination.lean \
    Linear/Simplex/SpecTerminationSanity.lean Linear/Simplex/Types.lean Linear/Simplex/Util.lean \
    Linear/Simplex/Proofs/Termination.lean Linear/Simplex/Solver/Total.lean Test/Total.lean Test/Util.lean Test/Support.lean; do
  git show b487869:$f | cmp -s - "$B/a/$f" && echo "as in the base commit: $f" || echo "CHANGED against the base commit: $f"
done )
python3 - "$B/a" <<'PY'
import sys
n = 0
for f in ("Linear/Simplex/Proofs/PhaseTwo.lean", "Linear/Simplex/Solver/TwoPhase.lean"):
    n += sum(1 for l in open(sys.argv[1] + "/" + f, encoding="utf-8").read().split("\n") if len(l) > 100 and '"' not in l)
print("lines over 100 columns outside string literals:", n)
PY
