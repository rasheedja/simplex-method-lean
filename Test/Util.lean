import Test.Support

/-!
# Tests for `Linear.Simplex.Util`

Every expected value is the output of the Haskell library. The scripts and
their raw output are in `docs/process/port-algorithm/haskell-expected/`
(`step0.ghci`/`step0.out` for the `step0-*` labels, `util.ghci`/`util.out` for
the `util-*` labels); the label above each `#guard` names its block there.

Haskell `x % y` is written `x / y`, `fromList` on a map is `varLitMap`, `dict`
or `tableau`, and `fromList` on a set is `varSet`.
-/

namespace Linear.Simplex.Test

/-- `{1: 1}`, the left-hand side most `simplifySystem` cases share. -/
private def a : VarLitMapSum := varLitMap [(1, 1)]

/-- The map the stand-in tests share. -/
private def m : VarLitMap := varLitMap [(1, 10), (3, 30), (5, 50)]

/-- The order `ratioTest` gives `minimumBy`: lexicographic on `(ratio, var)`. -/
private def ratioLt (x y : SimplexNum × Var) : Bool := x.1 < y.1 || (x.1 == y.1 && x.2 < y.2)

/-! ## `isMax` -/

-- util-isMax-1
#guard isMax (.max (varLitMap [(1, 1)])) == true
-- util-isMax-2
#guard isMax (.min (varLitMap [(1, 1)])) == false
-- util-isMax-3
#guard isMax (.max ∅) == true
-- util-isMax-4
#guard isMax (.min ∅) == false

/-! ## `simplifySystem` -/

-- step0-1: the corner that is not fully reduced
#guard
  let l := varLitMap [(1, 1), (2, 3)]
  simplifySystem [.leq l 5, .geq l 5, .leq l 5] == [.eq l 5, .leq l 5]

-- util-simplify-01
#guard simplifySystem [] == []
-- util-simplify-02
#guard simplifySystem [.leq (varLitMap [(1, 2)]) 10] == [.leq (varLitMap [(1, 2)]) 10]
-- util-simplify-03
#guard simplifySystem [.geq (varLitMap [(1, 1)]) 5] == [.geq (varLitMap [(1, 1)]) 5]
-- util-simplify-04
#guard simplifySystem [.eq (varLitMap [(1, 3)]) 15] == [.eq (varLitMap [(1, 3)]) 15]
-- util-simplify-05
#guard simplifySystem [.leq a 5, .geq a 5] == [.eq a 5]
-- util-simplify-06
#guard simplifySystem [.geq a 5, .leq a 5] == [.eq a 5]
-- util-simplify-07
#guard simplifySystem [.leq a 10, .geq a 5] == [.leq a 10, .geq a 5]
-- util-simplify-08
#guard
  simplifySystem [.leq (varLitMap [(1, 2)]) 10, .leq (varLitMap [(1, 2)]) 10]
    == [.leq (varLitMap [(1, 2)]) 10]
-- util-simplify-09
#guard simplifySystem [.leq a 5, .eq a 5] == [.eq a 5]
-- util-simplify-10
#guard simplifySystem [.geq a 5, .eq a 5] == [.eq a 5]
-- util-simplify-11
#guard simplifySystem [.eq a 5, .leq a 5] == [.eq a 5]
-- util-simplify-12
#guard
  simplifySystem [.leq a 5, .geq a 5, .geq (varLitMap [(2, 3)]) 7]
    == [.eq a 5, .geq (varLitMap [(2, 3)]) 7]
-- util-simplify-13
#guard simplifySystem [.geq a 5, .leq a 5, .geq a 5] == [.eq a 5, .geq a 5]
-- util-simplify-14
#guard simplifySystem [.leq a 5, .geq a 5, .leq a 5, .leq a 5] == [.eq a 5, .leq a 5]
-- util-simplify-15
#guard simplifySystem [.eq a 5, .leq a 5, .eq a 5, .geq a 5, .eq a 5] == [.eq a 5]
-- util-simplify-16
#guard
  simplifySystem
      [ .geq a 5, .leq a 5, .geq a 5, .geq a 5, .leq a 6, .leq a 6, .eq a 7, .leq a 7, .eq a 7
      , .geq (varLitMap [(2, 0)]) 1 ]
    == [.eq a 5, .geq a 5, .leq a 6, .eq a 7, .geq (varLitMap [(2, 0)]) 1]
-- util-simplify-17
#guard
  simplifySystem [.leq (varLitMap [(1, 1), (2, 3)]) 5, .geq (varLitMap [(2, 3), (1, 1)]) 5]
    == [.eq (varLitMap [(1, 1), (2, 3)]) 5]
-- util-simplify-18
#guard
  simplifySystem [.leq (varLitMap [(1, 1)]) 5, .geq (varLitMap [(1, 1), (2, 0)]) 5]
    == [.leq (varLitMap [(1, 1)]) 5, .geq (varLitMap [(1, 1), (2, 0)]) 5]
-- util-simplify-19
#guard
  simplifySystem
      [ .leq ∅ 0, .geq ∅ 0
      , .leq (varLitMap [(1, -1 / 2)]) (3 / 4), .leq (varLitMap [(1, -1 / 2)]) (3 / 4)
      , .geq (varLitMap [(1, -1 / 2)]) (-3 / 4) ]
    == [ .eq (varLitMap []) 0
       , .leq (varLitMap [(1, -1 / 2)]) (3 / 4)
       , .geq (varLitMap [(1, -1 / 2)]) (-3 / 4) ]
-- util-simplify-20
#guard
  let b := varLitMap [(2, 1)]
  let c := varLitMap [(3, 1)]
  simplifySystem [.geq b 1, .leq a 1, .leq b 1, .eq c 0, .geq a 2, .geq b 1, .geq a 1]
    == [.eq b 1, .eq a 1, .eq c 0, .geq a 2, .geq b 1]

/-! ## The helpers of `simplifySystem` -/

-- util-summary-1
#guard
  [PolyConstraint.leq (varLitMap [(3, -1), (1, 2)]) 5, .geq ∅ (1 / 2), .eq (varLitMap [(2, 0)]) (-4)].map
      constraintKey
    == ([([(1, 2), (3, -1)], 5), ([], 1 / 2), ([(2, 0)], -4)] : List ConstraintKey)
-- util-summary-2
#guard
  [PolyConstraint.leq a 5, .geq a 5, .eq a 5].map constraintKind
    == [.relationLeq, .relationGeq, .relationEq]
-- util-summary-3
#guard
  [RelationKind.relationLeq, .relationGeq, .relationEq].map singleRelationSummary
    == [⟨.relationLeq, false, 1⟩, ⟨.relationGeq, false, 1⟩, ⟨.relationEq, false, 1⟩]
-- util-summary-4
#guard
  mergeRelationSummary (singleRelationSummary .relationLeq) (singleRelationSummary .relationGeq)
    == ⟨.relationGeq, true, 1⟩
-- util-summary-5
#guard
  mergeRelationSummary (singleRelationSummary .relationGeq) (singleRelationSummary .relationLeq)
    == ⟨.relationLeq, true, 1⟩
-- util-summary-6
#guard
  mergeRelationSummary (singleRelationSummary .relationLeq) (singleRelationSummary .relationLeq)
    == ⟨.relationLeq, false, 2⟩
-- util-summary-7
#guard
  mergeRelationSummary (singleRelationSummary .relationLeq) ⟨.relationLeq, false, 2⟩
    == ⟨.relationLeq, false, 2⟩
-- util-summary-8
#guard
  mergeRelationSummary (singleRelationSummary .relationEq) ⟨.relationGeq, true, 2⟩
    == ⟨.relationGeq, true, 2⟩

/-! ## `tableauInDictionaryForm` -/

-- step0-2: a basic coefficient of 2, and a row that does not hold its basic
-- variable
#guard
  tableauInDictionaryForm
      (tableau
        [ (1, ⟨varLitMap [(1, 2), (2, -4), (3, 1)], 6⟩)
        , (4, ⟨varLitMap [(2, 3), (5, 1 / 2)], 7⟩) ])
    == dict
        [ (1, ⟨varLitMap [(2, 2), (3, -1 / 2)], 3⟩)
        , (4, ⟨varLitMap [(2, -3), (5, -1 / 2)], 7⟩) ]

-- util-tableau-1
#guard
  tableauInDictionaryForm (tableau [(1, ⟨varLitMap [(1, 1), (2, -2)], 3⟩)])
    == dict [(1, ⟨varLitMap [(2, 2)], 3⟩)]
-- util-tableau-2
#guard tableauInDictionaryForm (tableau []) == dict []
-- util-tableau-3
#guard
  tableauInDictionaryForm
      (tableau
        [ (2, ⟨varLitMap [(1, 0), (2, -1 / 3), (3, 5)], -2⟩)
        , (7, ⟨varLitMap [(7, 4)], 0⟩) ])
    == dict
        [ (2, ⟨varLitMap [(1, 0), (3, 15)], 6⟩)
        , (7, ⟨varLitMap [], 0⟩) ]

/-! ## `combineVarLitMapSums` -/

-- util-combine-1
#guard combineVarLitMapSums (varLitMap [(1, 3)]) (varLitMap [(2, 5)]) == varLitMap [(1, 3), (2, 5)]
-- util-combine-2
#guard
  combineVarLitMapSums (varLitMap [(1, 3), (2, 4)]) (varLitMap [(1, 7), (3, 1)])
    == varLitMap [(1, 10), (2, 4), (3, 1)]
-- util-combine-3
#guard combineVarLitMapSums ∅ (varLitMap [(1, 5)]) == varLitMap [(1, 5)]
-- util-combine-4
#guard combineVarLitMapSums (varLitMap [(1, 5)]) ∅ == varLitMap [(1, 5)]
-- util-combine-5
#guard combineVarLitMapSums ∅ ∅ == varLitMap []
-- util-combine-6
#guard
  combineVarLitMapSums (varLitMap [(1, 3), (2, 4)]) (varLitMap [(1, 7), (3, 1), (2, -4)])
    == varLitMap [(1, 10), (2, 0), (3, 1)]

/-! ## `foldVarLitMap` -/

-- util-fold-1
#guard foldVarLitMap [varLitMap [(1, 5), (2, 3)]] == varLitMap [(1, 5), (2, 3)]
-- util-fold-2
#guard foldVarLitMap [varLitMap [(1, 3)], varLitMap [(1, 7), (2, 4)]] == varLitMap [(1, 10), (2, 4)]
-- util-fold-3
#guard
  foldVarLitMap [varLitMap [(1, 1)], varLitMap [(1, 2), (2, 3)], varLitMap [(2, 7), (3, 5)]]
    == varLitMap [(1, 3), (2, 10), (3, 5)]
-- util-fold-4
#guard foldVarLitMap [] == varLitMap []
-- util-fold-5
#guard
  foldVarLitMap [varLitMap [(4, 1 / 2), (2, 1)], varLitMap [(2, -1), (4, 1 / 3)], varLitMap [(1, 0)]]
    == varLitMap [(1, 0), (2, 0), (4, 5 / 6)]

/-! ## `insertWith` (`M.insertWith`, and `M.fromListWith` as a fold of it) -/

-- util-insertWith-1
#guard insertWith (· - ·) 3 1 m == varLitMap [(1, 10), (3, -29), (5, 50)]
-- util-insertWith-2
#guard insertWith (· - ·) 4 1 m == varLitMap [(1, 10), (3, 30), (4, 1), (5, 50)]
-- util-insertWith-3
#guard
  ([(1, 10), (2, 5), (1, 3), (1, 1)] : List (Var × SimplexNum)).foldl
      (fun acc entry => insertWith (· - ·) entry.1 entry.2 acc) ∅
    == varLitMap [(1, 8), (2, 5)]
-- util-insertWith-4
#guard
  insertWith (· ++ ·) "b" "new" (Std.TreeMap.ofList [("a", "x"), ("b", "old")] : Std.TreeMap String String)
    == Std.TreeMap.ofList [("a", "x"), ("b", "newold")]

/-! ## `withoutKeys`, `restrictKeys` -/

-- util-withoutKeys-1
#guard withoutKeys m (varSet [3, 4]) == varLitMap [(1, 10), (5, 50)]
-- util-withoutKeys-2
#guard withoutKeys m (varSet []) == varLitMap [(1, 10), (3, 30), (5, 50)]
-- util-withoutKeys-3
#guard withoutKeys m (varSet [5, 3, 1]) == varLitMap []
-- util-restrictKeys-1
#guard restrictKeys m (varSet [3, 4, 5]) == varLitMap [(3, 30), (5, 50)]
-- util-restrictKeys-2
#guard restrictKeys m (varSet []) == varLitMap []

/-! ## `keysSet`, `unions` -/

-- util-keysSet-1
#guard keysSet m == varSet [1, 3, 5]
-- util-keysSet-2
#guard keysSet (varLitMap []) == varSet []
-- util-keysSet-3
#guard keysSet (mapOf [(7, "b"), (2, "a")]) == varSet [2, 7]
-- util-unions-1
#guard unions [varSet [3, 1], varSet [2, 3], varSet [], varSet [9]] == varSet [1, 2, 3, 9]
-- util-unions-2
#guard unions [] == varSet []
-- util-unions-3
#guard unions [varSet [4, 2]] == varSet [2, 4]

/-! ## `signum` -/

-- util-signum-1
#guard signum (-7 / 2) == -1
-- util-signum-2
#guard signum 0 == 0
-- util-signum-3
#guard signum (5 / 3) == 1

/-! ## `minimumBy` -/

-- util-minimumBy-1
#guard minimumBy ratioLt [(3 / 2, 5), (1, 7), (1, 4), (2, 1), (1, 4)] == some (1, 4)
-- util-minimumBy-2: a tie on the compared component; the first minimum wins
#guard
  minimumBy (fun (x y : Nat × String) => x.1 < y.1) [(2, "a"), (1, "b"), (1, "c"), (3, "d")]
    == some (1, "b")
-- util-minimumBy-3
#guard minimumBy ratioLt [] == none
-- util-minimumBy-4
#guard minimumBy ratioLt [(3, 1), (2, 2), (1 / 2, 9)] == some (1 / 2, 9)
-- util-minimumBy-5
#guard minimumBy ratioLt [(7, 3)] == some (7, 3)

/-! ## `mapAccumL`, `mapAccumLM` -/

-- util-mapAccumL-1
#guard mapAccumL (fun (s x : Int) => (s * 2 + x, s - x)) 1 [5, 7, 11] == (53, [-4, 0, 10])
-- util-mapAccumL-2
#guard mapAccumL (fun (s x : Int) => (s * 2 + x, s - x)) 1 [] == (1, [])
-- util-mapAccumL-3
#guard
  mapAccumL (fun (s : List Nat) (x : Nat) => (x :: s, s.sum)) [] [1, 2, 3] == ([3, 2, 1], [0, 1, 3])
-- util-mapAccumLM-1 (Haskell `Either String` is `Except String`)
#guard
  mapAccumLM (fun (s x : Int) => (pure (s * 2 + x, s - x) : Except String (Int × Int))) 1 [5, 7, 11]
    == .ok (53, [-4, 0, 10])
-- util-mapAccumLM-2: the first failing step is the one reported
#guard
  mapAccumLM
      (fun (s x : Int) =>
        if x ≥ 7 then (throw s!"bad {x}" : Except String (Int × Int)) else pure (s * 2 + x, s - x))
      1 [5, 7, 11]
    == .error "bad 7"
-- util-mapAccumLM-3
#guard
  mapAccumLM (fun (s x : Int) => (pure (s * 2 + x, s - x) : Except String (Int × Int))) 1 []
    == .ok (1, [])

end Linear.Simplex.Test
