#!/bin/sh
# build-stage.sh <stage dir under build/>: lake build and lake build Test, log next to this script
W=/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups
A=/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/followups/amendment-scratch
cd $A/build/$1 && { nix develop $W -c lake build; nix develop $W -c lake build Test; } > $A/$1-build.log 2>&1
echo "$1: exit $?, $(grep -c -e warning -e error $A/$1-build.log) lines with warning or error"
