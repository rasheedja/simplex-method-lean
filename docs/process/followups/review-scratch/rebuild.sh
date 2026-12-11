#!/bin/sh
# Rebuilds the planner's three scratch stages from the worktree and checks them.
# Run from the repository root:
#     sh docs/process/followups/scratch/rebuild.sh
# It writes docs/process/followups/scratch/build/{base,c1,c2,c3} (copies of the
# library, each with its own .lake; delete the directory afterwards) and, next
# to this script, for each stage N:
#     cN.diff          Linear/ against the stage before (base, c1, c2)
#     cN-tests.diff    Test/TwoPhase.lean against the stage before
#     cN-build.log     lake build, then lake build Test
#     inventory-*.out, invdiff-*.out   kernel-level statement inventory and its differences
#     axioms-c3.out    docs/process/proof-total/Axioms.lean on the last stage
# Stage N is stage N-1 plus lean_cN.py. Its Test/TwoPhase.lean is written by the
# unchanged gen_tests.py from haskell-out/cN/*.out: what the recording scripts
# print on the Haskell with changes 1..N (for c3 the scripts as edited by
# scripts_c3.py).
set -e
W=$(pwd)
L=$W/docs/process/followups/review-scratch
B=$L/build
E=docs/process/port-two-phase/haskell-expected
rm -rf "$B"
mkdir -p "$B/base"
rsync -a Linear Linear.lean Test Test.lean lakefile.toml lake-manifest.json lean-toolchain "$B/base/"
mkdir -p "$B/base/$E"
rsync -a "$E/" "$B/base/$E/"

build() {
  ( cd "$B/$1" && { nix develop "$W" -c lake build; nix develop "$W" -c lake build Test; } > "$L/$1-build.log" 2>&1 \
      && echo "$1: built, $(grep -c -e warning -e error "$L/$1-build.log") lines with warning or error" )
  ( cd "$B/$1" && nix develop "$W" -c lake env lean "$W/docs/process/proof-bland/impl-review-scratch/Inventory.lean" \
      2>/dev/null > "$L/inventory-$1.out" )
}

build base
prev=base
for n in 1 2 3; do
  rsync -a --exclude .lake "$B/$prev/" "$B/c$n/"
  rsync -a "$B/$prev/.lake" "$B/c$n/"
  python3 "$L/lean_c$n.py" "$B/c$n"
  if [ "$n" = 3 ]; then python3 "$L/scripts_c3.py" "$B/c$n/$E"; fi
  cp "$L/planner-haskell-out/c$n/"*.out "$B/c$n/$E/"
  ( cd "$B/c$n" && python3 "$E/gen_tests.py" )
  build "c$n"
  # the file times are dropped from the diff headers, so that a rerun writes the same files
  ( cd "$B" && { diff -ru "$prev/Linear" "c$n/Linear" || true; } \
      | sed -E 's/^((---|\+\+\+) [^[:space:]]+)[[:space:]].*$/\1/' > "$L/c$n.diff" )
  ( cd "$B" && { diff -u "$prev/Test/TwoPhase.lean" "c$n/Test/TwoPhase.lean" || true; } \
      | sed -E 's/^((---|\+\+\+) [^[:space:]]+)[[:space:]].*$/\1/' > "$L/c$n-tests.diff" )
  python3 "$L/invdiff.py" "$L/inventory-$prev.out" "$L/inventory-c$n.out" > "$L/invdiff-$prev-c$n.out"
  prev=c$n
done
python3 "$L/invdiff.py" "$L/inventory-base.out" "$L/inventory-c3.out" > "$L/invdiff-base-c3.out"
( cd "$B/c3" && nix develop "$W" -c lake env lean "$W/docs/process/proof-total/Axioms.lean" 2>/dev/null > "$L/axioms-c3.out" )
diff "$W/docs/process/proof-total/axioms.out" "$L/axioms-c3.out" && echo "axioms: as recorded in docs/process/proof-total/axioms.out"
grep -rnw -e sorry -e axiom -e native_decide -e unsafe -e partial "$B/c3/Linear" "$B/c3/Linear.lean" "$B/c3/Test" "$B/c3/Test.lean" || echo "banned words: none"
for f in Linear/Simplex/Spec.lean Linear/Simplex/SpecSanity.lean Linear/Simplex/SpecTermination.lean \
    Linear/Simplex/SpecTerminationSanity.lean Linear/Simplex/Types.lean Linear/Simplex/Util.lean \
    Linear/Simplex/Proofs/Termination.lean Linear/Simplex/Solver/Total.lean Test/Total.lean Test/Util.lean; do
  cmp -s "$f" "$B/c3/$f" && echo "unchanged in c3: $f" || echo "CHANGED in c3: $f"
done
