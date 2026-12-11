#!/bin/sh
# post.sh <lean commit>: the generator's mutation check and the 600 random systems, in the export
R=/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/followups/impl-review-lean
E=docs/process/port-two-phase/haskell-expected
cd $R/build/$1
python3 $E/gen_tests.py --mutate $R/Mutated-$1.lean > $R/mutate-$1.log 2>&1
nix develop /Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups -c lake env lean -DmaxErrors=100000 $R/Mutated-$1.lean > $R/mutated-$1.out 2>/dev/null
echo "$1 mutation: $(tail -1 $R/mutate-$1.log); guards in the mutated file: $(grep -c '^#guard' $R/Mutated-$1.lean); errors reported: $(grep -c ': error' $R/mutated-$1.out); distinct guard lines with an error: $(grep ': error' $R/mutated-$1.out | cut -d: -f2 | sort -u | wc -l | tr -d ' ')"
python3 $E/gen_tests.py --from $R/recorded-$1/random.out $R/Random-$1.lean > $R/random-gen-$1.log 2>&1
nix develop /Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups -c lake env lean -DmaxErrors=100000 $R/Random-$1.lean > $R/random-$1.out 2>/dev/null
echo "$1 random: $(tail -1 $R/random-gen-$1.log | sed 's/.*Random/Random/'); lines of output from Lean: $(wc -l < $R/random-$1.out | tr -d ' ')"
