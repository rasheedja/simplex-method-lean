#!/bin/sh
# Usage: run-hs.sh <out-file> '<driver expression>' ...
# Runs prelude.ghci followed by the driver expressions in the Haskell checkout.
# Two `cabal repl` starts at the same moment can collide on package.conf.inplace
# ("repl failed"); that run prints nothing, so it is simply tried again.
D="$(cd "$(dirname "$0")" && pwd)"
OUT="$1"
shift
TMP="$(mktemp)"
cat "$D/prelude.ghci" > "$TMP"
printf '%s\n' "$@" >> "$TMP"
cd /Users/junaid/Documents/personal/git/simplex-worktrees/hs-fix || exit 1
for attempt in 1 2 3 4 5 6; do
  nix develop -c cabal repl -v0 lib:simplex-method < "$TMP" > "$OUT" 2> "$OUT.err"
  if grep -q 'repl failed' "$OUT.err" && [ ! -s "$OUT" ]; then sleep 7; else break; fi
done
rm -f "$TMP"
