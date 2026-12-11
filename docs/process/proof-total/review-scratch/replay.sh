for m in $(find Linear -name '*.lean' | sed 's/\.lean$//' | tr / .); do
  nix develop -c lake env leanchecker "$m" || echo "FAILED $m"
done
