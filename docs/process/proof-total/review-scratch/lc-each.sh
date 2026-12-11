#!/bin/sh
# usage: lc-each.sh <outdir>   (run from a built tree, inside `lake env`)
out="$1"
for m in Linear $(find Linear -name '*.lean' | sed 's/\.lean$//' | tr '/' '.' | sort); do
  leanchecker "$m" >"$out/lc-stdout.txt" 2>"$out/lc-err.txt"
  echo "$? $m $(head -c 200 "$out/lc-err.txt")"
done
