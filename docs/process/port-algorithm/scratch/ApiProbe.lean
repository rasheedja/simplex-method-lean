import Std.Data.TreeMap
import Std.Data.TreeSet
/-! Probe: what Lean 4.36 core/Std provides for the port. Each `#check`/`#eval`
line is independent; an error on a line means "missing". -/
open Std

-- 1. Rat: order, Ord, decidable eq, division, sign
#synth Ord Rat
#synth DecidableEq Rat
#synth LT Rat
#synth Min Rat
#synth Max Rat
#synth Std.TransOrd Rat
#synth Std.LawfulEqOrd Rat
#eval ((1 : Rat) / 0)                 -- Lean: total; Haskell: throws
#eval ((3 : Rat) / 4, (-(3:Rat)/4).num, (2:Rat) < 3, compare (2:Rat) 3)
#check @Rat.sign
#check @Rat.signum
#check @Rat.abs

-- 2. Ord on pairs / lists (for `minimum` on (ratio, var) and for map keys)
#synth Ord (Rat × Nat)
#synth Min (Rat × Nat)
#synth LT (Rat × Nat)
#synth Ord (List (Nat × Rat))
#synth Ord (List (Nat × Rat) × Rat)
#synth Std.TransOrd (Rat × Nat)
#synth Std.TransOrd (List (Nat × Rat))
#synth Std.TransOrd (List (Nat × Rat) × Rat)
#synth Std.LawfulEqOrd (List (Nat × Rat) × Rat)
#synth DecidableEq (List (Nat × Rat) × Rat)
#synth Std.TransOrd Nat
#synth Std.LawfulEqOrd Nat
#check @List.min?
#check @List.max?
#eval [(3,1),(2,5),(2,4)].map (fun (p : Nat × Nat) => p) |>.min?   -- needs Min (Nat × Nat)

-- 3. TreeMap / TreeSet operations
def m1 : TreeMap Nat Rat := .ofList [(3, 1), (1, 2), (3, 7)]      -- last wins?
def m2 : TreeMap Nat Rat := .ofList [(1, 10), (2, 20)]
#eval m1.toList
#eval (m1.mergeWith (fun _ a b => a - b) m2).toList              -- arg order: (t₁ value, t₂ value)?
#eval m1.minEntry?
#eval m1.minKey?
#eval m1.maxKey?
#eval (m1.filter fun _ v => v > 1).toList
#eval (m1.map fun _ v => v * 2).toList
#eval m1.foldl (fun acc k _ => acc ++ [k]) ([] : List Nat)
#eval m1.foldr (fun k _ acc => k :: acc) ([] : List Nat)           -- foldr arg order: key, value, acc
#eval (m1.alter 9 fun | none => some 5 | some v => some (v + 5)).toList
#eval (m1.erase 3).toList
#eval (m1.keys, m1.values)
#check @TreeMap.restrictKeys
#check @TreeMap.withoutKeys
#check @TreeMap.insertWith
#check @TreeMap.unionWith
#check @TreeMap.keysSet
#check @TreeMap.mapAccumL
#check @List.mapAccumL
#check @TreeMap.getD
#check @TreeMap.insertMany
#check @TreeMap.eraseMany
def s1 : TreeSet Nat := .ofList [5, 1, 3]
#eval (s1.max?, s1.min?, s1.toList, (s1 ∪ TreeSet.ofList [9]).toList, s1.isEmpty)
#eval (s1.merge (TreeSet.ofList [0])).toList
#eval (m1.eraseMany s1).toList
#check @TreeSet.unions
#synth BEq (TreeMap Nat Rat)
#synth DecidableEq (TreeMap Nat Rat)
#synth Ord (TreeMap Nat Rat)
#synth Repr (TreeMap Nat Rat)
#synth BEq (TreeSet Nat)
#eval m1 == TreeMap.ofList [(1, 2), (3, 7)]
-- BEq on TreeMap is extensional (different insertion order, same contents)?
#eval (TreeMap.ofList [(1,(1:Rat)),(2,2),(3,3),(4,4),(5,5)] : TreeMap Nat Rat) == .ofList [(5,5),(4,4),(3,3),(2,2),(1,1)]
