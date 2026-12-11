#!/bin/sh
# record.sh <lean commit> <haskell commit>: runs the Lean commit's recording scripts on the export of the Haskell commit
R=/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/followups/impl-review-lean
E=docs/process/port-two-phase/haskell-expected
mkdir -p $R/recorded-$1
cd $R/build/hs-$2
for s in solver functions fuel gaps errors; do
  nix develop /Users/junaid/Documents/personal/git/simplex-worktrees/hs-followups -c cabal repl -v0 lib:simplex-method < $R/build/$1/$E/$s.ghci > $R/recorded-$1/$s.out 2> $R/recorded-$1/$s.err
  cmp -s $R/recorded-$1/$s.out $R/build/$1/$E/$s.out && echo "$1 on $2: $s.out as committed" || echo "$1 on $2: $s.out DIFFERS"
done
nix develop /Users/junaid/Documents/personal/git/simplex-worktrees/hs-followups -c cabal repl -v0 lib:simplex-method < $R/build/$1/$E/random.ghci > $R/recorded-$1/random.out 2> $R/recorded-$1/random.err
echo "$1 on $2: random.out $(grep -c '^== ' $R/recorded-$1/random.out) blocks"
for s in util step0; do
  nix develop /Users/junaid/Documents/personal/git/simplex-worktrees/hs-followups -c cabal repl -v0 lib:simplex-method < $R/build/$1/docs/process/port-algorithm/haskell-expected/$s.ghci > $R/recorded-$1/$s.out 2> $R/recorded-$1/$s.err
  cmp -s $R/recorded-$1/$s.out $R/build/$1/docs/process/port-algorithm/haskell-expected/$s.out && echo "$1 on $2: port-algorithm $s.out as committed" || echo "$1 on $2: port-algorithm $s.out DIFFERS"
done
