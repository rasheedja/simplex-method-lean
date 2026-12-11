#!/bin/sh
# reapply.sh [target]: resets build/a's sources to stage 3, applies lean_amend.py, builds the target (default: everything)
A=/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/followups/amendment-scratch
W=/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups
cd $A && rsync -a --exclude .lake build/c3/Linear/ build/a/Linear/ && python3 lean_amend.py build/a && cd build/a && nix develop $W -c lake build $1 2>&1 | grep -v "^trace\|^fetching\|is dirty"
