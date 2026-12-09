import Std.Data.TreeMap
import Std.Data.TreeSet
/-! Probe 2: the parts of ApiProbe.lean that were masked by literal elaboration. -/
open Std

#synth Ord (Nat × Nat)
#synth LT (Nat × Nat)
#synth Min (Nat × Nat)
#synth Ord (List Nat)
#synth LT (List Nat)
#synth Std.TransOrd (Nat × Nat)
#synth Std.TransOrd (List Nat)
#synth Ord Int
#check @Rat.blt
#check @Rat.instDecidableLt
#check @Rat.instDecidableLe
#check @lexOrd
#check @List.compareLex
#check @compareOfLessAndEq
#check @Std.TransCmp
#check @Std.LawfulEqCmp
#check @compareLex
#check @compareOn

def mk (l : List (Nat × Rat)) : TreeMap Nat Rat := TreeMap.ofList l
def m1 := mk [(3, 1), (1, 2), (3, 7)]      -- last wins?
def m2 := mk [(1, 10), (2, 20)]
#eval m1.toList
#eval (m1.mergeWith (fun _ a b => a - b) m2).toList              -- arg order: (t₁ value, t₂ value)?
#eval m1.minEntry?
#eval m1.minKey?
#eval m1.maxKey?
#eval (m1.filter fun _ v => v > 2).toList
#eval (m1.map fun _ v => v * 2).toList
#eval m1.foldl (fun acc k _ => acc ++ [k]) ([] : List Nat)
#eval m1.foldr (fun k _ acc => k :: acc) ([] : List Nat)
#eval (m1.alter 9 fun | none => some 5 | some v => some (v + 5)).toList
#eval (m1.erase 3).toList
#eval (m1.keys, m1.values)
def s1 : TreeSet Nat := .ofList [5, 1, 3]
#eval (m1.eraseMany s1).toList
#eval m1 == mk [(1, 2), (3, 7)]
#eval mk [(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7)] == mk [(7,7),(6,6),(5,5),(4,4),(3,3),(2,2),(1,1)]
#eval (mk [(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7)]).toList == (mk [(7,7),(6,6),(5,5),(4,4),(3,3),(2,2),(1,1)]).toList
-- Rat printing, to translate Haskell `3 % 4`
#eval ((3 : Rat) / 4, (-7 : Rat) / 2, (6 : Rat) / 3)
#eval repr m1
-- a zero-coefficient key is kept
#eval (mk [(1, 0)]).toList
-- #guard works on Bool with interpreter
#guard (mk [(1, 2)]).toList == [(1, (2 : Rat))]
