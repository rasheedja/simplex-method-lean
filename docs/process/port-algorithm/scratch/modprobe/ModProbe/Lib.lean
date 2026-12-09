import Std.Data.TreeMap
structure Row where
  m : Std.TreeMap Nat Rat
  c : Rat
private def hiddenHelper (r : Row) : Rat := r.c + 1
def outer (r : Row) : Rat := inner r 2
where inner (r : Row) (k : Rat) : Rat := r.c * k
