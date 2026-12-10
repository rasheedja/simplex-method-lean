#!/bin/sh
# Prints one line per section from results/*.txt, then the total.
D="$(cd "$(dirname "$0")" && pwd)"
cd "$D/results" || exit 1
field() { grep "^$2" "$1" | head -1 | sed 's/.*: //'; }
printf '%-4s %8s %-10s %8s %8s %8s %8s %7s %7s %7s %5s %s\n' sec lines verdict infeas artif unb opt exc div0 nonterm mono maxk
tot=0
for s in T1 T2 T3 T4 T5 T6 T7 T8 T9 X1 X2 X3 HC HK HA F P S80 S81 PH O2 O3; do
  f="$s.txt"
  maxk=$(grep -o 'k=[0-9]*' "$f" | sed 's/k=//' | sort -n | tail -1)
  printf '%-4s %8s %-10s %8s %8s %8s %8s %7s %7s %7s %5s %s\n' "$s" "$(field $f 'haskell lines')" "$(field $f verdict)" "$(field $f infeasible)" "$(field $f 'feasible with')" "$(field $f 'lines with an unb')" "$(field $f 'lines with an opt')" "$(field $f EXC)" "$(field $f SKIPDIV0)" "$(field $f NONTERM)" "$(field $f MONO-FAIL)" "$maxk"
  tot=$((tot + $(field $f 'haskell lines')))
done
echo "total lines: $tot"
