#!/bin/sh
# build-one.sh <commit>: clean build of both targets in the export, inventory, axioms
W=/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups
R=/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/followups/impl-review-lean
cd $R/build/$1
{ nix develop $W -c lake build; echo "lake build exit $?"; nix develop $W -c lake build Test; echo "lake build Test exit $?"; } > $R/$1-build.log 2>&1
nix develop $W -c lake env lean docs/process/proof-bland/impl-review-scratch/Inventory.lean 2>/dev/null > $R/inventory-$1.out
nix develop $W -c lake env lean docs/process/proof-total/Axioms.lean 2>/dev/null > $R/axioms-$1.out
nix develop $W -c lake env lean $R/SixAxioms.lean 2>/dev/null > $R/six-axioms-$1.out
echo "$1: $(grep -c 'exit 0' $R/$1-build.log) of 2 targets built; lines with warning or error, nix's dirty-tree note not counted: $(grep -v 'Git tree .* is dirty' $R/$1-build.log | grep -c -i -e warning -e error); axioms file $(cmp -s docs/process/proof-total/axioms.out $R/axioms-$1.out && echo as recorded || echo DIFFERS)"
