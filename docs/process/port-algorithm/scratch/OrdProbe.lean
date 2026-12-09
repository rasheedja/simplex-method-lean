import Std.Data.TreeMap
/-! Probe: is a hand-written `Ord Rat` lawful for free, and does TreeMap accept the key? -/
open Std
instance : Ord Rat := ⟨fun a b => compareOfLessAndEq a b⟩
instance : Ord (Nat × Rat) := lexOrd
abbrev Key := List (Nat × Rat) × Rat
instance : Ord Key := lexOrd
example : Std.TransCmp (compare : Key → Key → Ordering) := inferInstance
example : Std.LawfulEqCmp (compare : Key → Key → Ordering) := inferInstance
set_option pp.explicit false in
#synth Std.LawfulOrderOrd Rat
#synth Std.IsLinearOrder Rat
-- a TreeMap lemma that needs TransCmp, instantiated at the key type, with no extra hypotheses
example (m : TreeMap Key Nat) (k : Key) (v : Nat) : (m.insert k v)[k]? = some v := by simp
-- the pair order for the ratio test
instance : Ord (Rat × Nat) := lexOrd
#eval compare ((1:Rat)/2, 3) ((1:Rat)/2, 2)
#eval ([((3:Rat)/2, 5), (1, 7), (1, 4), (2, 1)] : List (Rat × Nat)).min?   -- no Min instance on pairs
