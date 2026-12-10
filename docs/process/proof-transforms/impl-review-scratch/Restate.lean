import Linear

/-!
# Implementation review: the agreed statements, closed with the library

Run from the worktree root:

    nix develop -c lake env lean docs/process/proof-transforms/impl-review-scratch/Restate.lean

Every statement below is typed from `plan.md` or `plan-review-round1.md`, with
every binder written out as it is there (no `variable` line), and closed with
a **term** that names the library theorem and says where each argument goes.
No tactic, no `assumption`: if the library theorem had another hypothesis, a
weaker conclusion or another argument order, the term would not typecheck.

Part 1: the definitions on the trusted reading path, as equations by `rfl`.
Part 2: the main theorems the brief names.
Part 3: the 14 theorems whose binders differ from the written statement.
Part 4: the theorems whose implicit binders moved into a `variable` line.
Part 5: the hypothesis `h` of the main theorems can be met by `rfl`.
Part 6: `#print axioms` of a sample.
-/

set_option autoImplicit false

open Std

namespace Linear.Simplex.ImplReview

open Linear.Simplex

/-! ## Part 1: the definitions -/

example (objs : List ObjectiveFunction) (constraints : List PolyConstraint) (y : Assignment) :
    FeasibleNonneg objs constraints y
      = ((∀ c ∈ constraints, c.Holds y) ∧ ∀ var, Mentions objs constraints var → 0 ≤ y var) := rfl

example (objs : List ObjectiveFunction) (constraints : List PolyConstraint)
    (obj : ObjectiveFunction) (y : Assignment) :
    IsOptimalNonneg objs constraints obj y
      = (FeasibleNonneg objs constraints y ∧
          ∀ y', FeasibleNonneg objs constraints y' → obj.NoWorse y y') := rfl

example (objs : List ObjectiveFunction) (constraints : List PolyConstraint)
    (obj : ObjectiveFunction) :
    IsUnboundedNonneg objs constraints obj
      = (∀ bound, ∃ y, FeasibleNonneg objs constraints y ∧ obj.Beats y bound) := rfl

example (v : Var) (u : SimplexNum) (y : Assignment) :
    (VarTransform.addUpperBound v u).decode y = y := rfl
example (v f : Var) (s : SimplexNum) (y : Assignment) :
    (VarTransform.shift v f s).decode y = fun var => if var = v then y f + s else y var := rfl
example (v p n : Var) (y : Assignment) :
    (VarTransform.split v p n).decode y = fun var => if var = v then y p - y n else y var := rfl
example (v : Var) (a : SimplexNum) (y : Assignment) :
    (VarTransform.fix v a).decode y = fun var => if var = v then a else y var := rfl
example (ts : List VarTransform) (y : Assignment) :
    decode ts y = ts.foldl (fun acc t => t.decode acc) y := rfl

/-- `decode` and the solver's `unapplyTransformsToVarMap` fold in the same
direction, one transform at a time. -/
example (ts : List VarTransform) (m : VarLitMap) :
    unapplyTransformsToVarMap ts m
      = ts.foldl (fun acc t => unapplyTransformToVarMap t acc) m := rfl

example (ts : List VarTransform) (objs : List ObjectiveFunction) :
    transformObjectives ts objs = objs.map (fun obj => ts.foldr applyTransformToObjective obj) := rfl
example (ts : List VarTransform) (cs : List PolyConstraint) :
    transformConstraints ts cs = ts.foldr applyTransformToConstraints cs := rfl

example (objs : List ObjectiveFunction) (cs : List PolyConstraint) :
    FreshFor objs cs [] = True := rfl
example (objs : List ObjectiveFunction) (cs : List PolyConstraint) (t : VarTransform)
    (ts : List VarTransform) :
    FreshFor objs cs (t :: ts)
      = (FreshFor objs cs ts ∧
          t.Fresh (transformObjectives ts objs) (transformConstraints ts cs)) := rfl
example (objs : List ObjectiveFunction) (cs : List PolyConstraint) (v f : Var) (s : SimplexNum) :
    (VarTransform.shift v f s).Fresh objs cs = ¬ Mentions objs cs f := rfl
example (objs : List ObjectiveFunction) (cs : List PolyConstraint) (v p n : Var) :
    (VarTransform.split v p n).Fresh objs cs
      = (p ≠ n ∧ ¬ Mentions objs cs p ∧ ¬ Mentions objs cs n) := rfl
example (objs : List ObjectiveFunction) (cs : List PolyConstraint) (v : Var) (u : SimplexNum) :
    (VarTransform.addUpperBound v u).Fresh objs cs = True := rfl
example (objs : List ObjectiveFunction) (cs : List PolyConstraint) (v : Var) (a : SimplexNum) :
    (VarTransform.fix v a).Fresh objs cs = True := rfl

example (v f : Var) (s : SimplexNum) (x : Assignment) :
    (VarTransform.shift v f s).encode x = fun var => if var = f then x v - s else x var := rfl
example (v p n : Var) (x : Assignment) :
    (VarTransform.split v p n).encode x
      = fun var =>
          if var = p then (if 0 ≤ x v then x v else 0)
          else if var = n then (if 0 ≤ x v then 0 else -(x v))
          else x var := rfl
example (v : Var) (u : SimplexNum) (x : Assignment) :
    (VarTransform.addUpperBound v u).encode x = x := rfl
example (v : Var) (a : SimplexNum) (x : Assignment) : (VarTransform.fix v a).encode x = x := rfl
example (ts : List VarTransform) (x : Assignment) :
    encode ts x = ts.foldl (fun acc t => t.encode acc) x := rfl

/-! ## Part 2: the main theorems -/

-- plan.md, item 8
theorem not_feasible_of_preprocess' {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint}
    {ts : List VarTransform}
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    (hno : ∀ y, ¬ FeasibleNonneg tObjs tCs y) (x : Assignment) : ¬ Feasible dm objs cs x :=
  not_feasible_of_preprocess h hno x

-- plan.md, item 7
theorem feasible_decode' {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint}
    {ts : List VarTransform}
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {y : Assignment} (hy : FeasibleNonneg tObjs tCs y) : Feasible dm objs cs (decode ts y) :=
  feasible_decode h hy

-- plan.md, item 7
theorem value_decode_preprocess' {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint}
    {ts : List VarTransform}
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj : ObjectiveFunction} (hobj : obj ∈ objs) (y : Assignment) :
    obj.value (decode ts y)
      = (ts.foldr applyTransformToObjective obj).value y + obj.value (decode ts (fun _ => 0)) :=
  value_decode_preprocess h hobj y

-- plan.md, item 7
theorem exists_feasibleNonneg_decode_eq' {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint}
    {ts : List VarTransform}
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {x : Assignment} (hx : Feasible dm objs cs x) :
    ∃ y, FeasibleNonneg tObjs tCs y ∧ ∀ var, Mentions objs cs var → decode ts y var = x var :=
  exists_feasibleNonneg_decode_eq h hx

-- plan.md, item 7
theorem assignmentOf_unapplyTransformsToVarMap' {dm : VarDomainMap}
    {objs : List ObjectiveFunction} {cs : List PolyConstraint} {tObjs : List ObjectiveFunction}
    {tCs : List PolyConstraint} {ts : List VarTransform}
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    (m : VarLitMap) {var : Var} (hvar : Mentions objs cs var) :
    assignmentOf (unapplyTransformsToVarMap ts m) var = decode ts (assignmentOf m) var :=
  assignmentOf_unapplyTransformsToVarMap h m hvar

-- plan.md, item 7
theorem mentions_of_mentions_preprocess' {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint}
    {ts : List VarTransform}
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {w : Var} (hw : Mentions tObjs tCs w) :
    Mentions objs cs w ∨ (collectAllVars objs cs).max?.getD 0 < w :=
  mentions_of_mentions_preprocess h hw

-- plan.md, item 7
theorem lowerBound_of_mentions_preprocess' {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint}
    {ts : List VarTransform}
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {w : Var} (hw : Mentions tObjs tCs w) (hw' : Mentions objs cs w) :
    (dm.domainOf w).lowerBound = some 0 :=
  lowerBound_of_mentions_preprocess h hw hw'

-- plan.md, item 8
theorem of_mem_zip_preprocess' {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint}
    {ts : List VarTransform}
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj tObj : ObjectiveFunction} (hpair : (obj, tObj) ∈ objs.zip tObjs) :
    obj ∈ objs ∧ tObj = ts.foldr applyTransformToObjective obj :=
  of_mem_zip_preprocess h hpair

-- plan.md, item 8
theorem isOptimal_decode' {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint}
    {ts : List VarTransform}
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj tObj : ObjectiveFunction} (hpair : (obj, tObj) ∈ objs.zip tObjs) {y : Assignment}
    (hy : IsOptimalNonneg tObjs tCs tObj y) : IsOptimal dm objs cs obj (decode ts y) :=
  isOptimal_decode h hpair hy

-- plan.md, item 8
theorem isUnbounded_of_preprocess' {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint}
    {ts : List VarTransform}
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj tObj : ObjectiveFunction} (hpair : (obj, tObj) ∈ objs.zip tObjs)
    (hu : IsUnboundedNonneg tObjs tCs tObj) : IsUnbounded dm objs cs obj :=
  isUnbounded_of_preprocess h hpair hu

-- plan.md, item 8
theorem postprocess_optimal' {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint}
    {ts : List VarTransform}
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj tObj : ObjectiveFunction} (hpair : (obj, tObj) ∈ objs.zip tObjs) {m : VarLitMap}
    (hm : IsOptimalNonneg tObjs tCs tObj (assignmentOf m)) :
    ∃ m', postprocess (collectAllVars objs cs) ts (.optimal m) = .optimal m' ∧
      IsOptimal dm objs cs obj (assignmentOf m') ∧ ∀ var ∈ m', Mentions objs cs var :=
  postprocess_optimal h hpair hm

-- plan-review-round1.md, point 3
theorem postprocess_eq_optimal' {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint}
    {ts : List VarTransform}
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj tObj : ObjectiveFunction} (hpair : (obj, tObj) ∈ objs.zip tObjs) {m m' : VarLitMap}
    (hm : IsOptimalNonneg tObjs tCs tObj (assignmentOf m))
    (hpost : postprocess (collectAllVars objs cs) ts (.optimal m) = .optimal m') :
    IsOptimal dm objs cs obj (assignmentOf m') ∧ ∀ var ∈ m', Mentions objs cs var :=
  postprocess_eq_optimal h hpair hm hpost

-- plan.md, item 8
theorem postprocess_unbounded' (vars : TreeSet Var) (ts : List VarTransform) :
    postprocess vars ts .unbounded = .unbounded :=
  postprocess_unbounded vars ts

-- plan-review-round1.md, point 3
theorem length_of_preprocess' {allVars : TreeSet Var} {objs : List ObjectiveFunction}
    {dm : VarDomainMap} {cs : List PolyConstraint} {tObjs : List ObjectiveFunction}
    {tCs : List PolyConstraint} {ts : List VarTransform}
    (h : preprocess allVars objs dm cs = (tObjs, tCs, ts)) : tObjs.length = objs.length :=
  length_of_preprocess h

-- plan-review-round1.md, point 1: the four bridge lemmas
theorem FeasibleNonneg.exists_nonneg' {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {y : Assignment} (h : FeasibleNonneg objs cs y) :
    ∃ y', (∀ var, 0 ≤ y' var) ∧ (∀ c ∈ cs, c.Holds y') ∧
      ∀ var, Mentions objs cs var → y' var = y var :=
  FeasibleNonneg.exists_nonneg h

theorem feasibleNonneg_of_nonneg_of_ne' {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {y : Assignment} {z : Var} (hz : ¬ Mentions objs cs z)
    (hcs : ∀ c ∈ cs, c.Holds y) (h0 : ∀ var, var ≠ z → 0 ≤ y var) : FeasibleNonneg objs cs y :=
  feasibleNonneg_of_nonneg_of_ne hz hcs h0

theorem isOptimalNonneg_of_forall_nonneg' {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {y : Assignment} {obj : ObjectiveFunction} (hobj : obj ∈ objs)
    (hy : FeasibleNonneg objs cs y)
    (hbest : ∀ y' : Assignment, (∀ var, 0 ≤ y' var) → (∀ c ∈ cs, c.Holds y') → obj.NoWorse y y') :
    IsOptimalNonneg objs cs obj y :=
  isOptimalNonneg_of_forall_nonneg hobj hy hbest

theorem isUnboundedNonneg_of_forall_exists_nonneg' {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {obj : ObjectiveFunction}
    (h : ∀ bound, ∃ y : Assignment, (∀ var, 0 ≤ y var) ∧ (∀ c ∈ cs, c.Holds y) ∧ obj.Beats y bound) :
    IsUnboundedNonneg objs cs obj :=
  isUnboundedNonneg_of_forall_exists_nonneg h

-- plan.md, item 3 (moved to `Nonneg.lean` by Revision 2, 4a)
theorem mem_collectAllVars' (objs : List ObjectiveFunction) (cs : List PolyConstraint) (v : Var) :
    v ∈ collectAllVars objs cs ↔ Mentions objs cs v :=
  mem_collectAllVars objs cs v

/-! ## Part 3: the 14 theorems with different binders

Each is the written statement, closed by the library theorem with the
arguments in the library's order. -/

-- plan-review-round1.md, point 5b
example (s : TreeSet Var) {w : Var} (hw : w ∈ s) : w ≤ s.max?.getD 0 :=
  le_max?_getD hw

example (c c' : PolyConstraint) (x y : Assignment)
    (hkind : constraintKind c' = constraintKind c)
    (h : evalLinear c'.lhs y - c'.rhs = evalLinear c.lhs x - c.rhs) : c'.Holds y ↔ c.Holds x :=
  holds_iff_of_sub_eq hkind h

example (t : VarTransform) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (y : Assignment) (hfresh : t.Fresh objs cs) :
    (∀ c ∈ applyTransformToConstraints t cs, c.Holds y)
      ↔ t.BoundHolds y ∧ ∀ c ∈ cs, c.Holds (t.decode y) :=
  holds_applyTransformToConstraints hfresh y

example (t : VarTransform) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (obj : ObjectiveFunction) (hobj : obj ∈ objs)
    (hfresh : t.Fresh objs cs) (y : Assignment) :
    obj.value (t.decode y)
      = (applyTransformToObjective t obj).value y + obj.value (t.decode (fun _ => 0)) :=
  value_decode_one hobj hfresh y

example (objs : List ObjectiveFunction) (cs : List PolyConstraint)
    (ts : List VarTransform) (hfresh : FreshFor objs cs ts) (y : Assignment) :
    (∀ c ∈ transformConstraints ts cs, c.Holds y)
      ↔ BoundsHold ts y ∧ ∀ c ∈ cs, c.Holds (decode ts y) :=
  holds_transformConstraints hfresh y

example (objs : List ObjectiveFunction) (cs : List PolyConstraint)
    (ts : List VarTransform) (hfresh : FreshFor objs cs ts) (obj : ObjectiveFunction)
    (hobj : obj ∈ objs) (y : Assignment) :
    obj.value (decode ts y)
      = (ts.foldr applyTransformToObjective obj).value y + obj.value (decode ts (fun _ => 0)) :=
  value_decode hfresh hobj y

example {nf v : Var} {d : VarDomain} {T : List VarTransform} {off : Nat}
    (h : Block nf v d T off) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (hlt : ∀ w, Mentions objs cs w → w < nf) (hv : v < nf) {w : Var}
    (hw : Mentions (transformObjectives T objs) (transformConstraints T cs) w) : w < nf + off :=
  h.mentions_lt hlt hv hw

example {nf v : Var} {d : VarDomain} {T : List VarTransform} {off : Nat}
    (h : Block nf v d T off) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (hv : v < nf)
    (hm : Mentions (transformObjectives T objs) (transformConstraints T cs) v) :
    d.lowerBound = some 0 :=
  h.lowerBound_of_mentions hv hm

example {nf v : Var} {d : VarDomain} {T : List VarTransform} {off : Nat}
    (h : Block nf v d T off) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (hlt : ∀ w, Mentions objs cs w → w < nf) (hv : v < nf) :
    FreshFor objs cs T :=
  h.freshFor hlt hv

example {nf v : Var} {d : VarDomain} {T : List VarTransform} {off : Nat}
    (h : Block nf v d T off) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (hv : Mentions objs cs v) (y : Assignment)
    (hb : BoundsHold T y)
    (hnn : ∀ w, Mentions (transformObjectives T objs) (transformConstraints T cs) w →
      (w = v ∨ nf ≤ w) → 0 ≤ y w) :
    d.Contains (decode T y v) :=
  h.contains_decode hv hb hnn

example (dm : TreeMap Var VarDomain) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (b0 : Var) (hb0 : ∀ w, Mentions objs cs w → w < b0) :
    GenInv dm objs cs b0 [] [] b0 :=
  genInv_nil dm hb0

example (dm : TreeMap Var VarDomain) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (b0 : Var) (hb0 : ∀ w, Mentions objs cs w → w < b0)
    (vs : List Var) (hnodup : vs.Nodup) (hvs : ∀ u ∈ vs, Mentions objs cs u) :
    GenInv dm objs cs b0 vs (vs.foldr (generateTransform dm) ([], b0)).1
      (vs.foldr (generateTransform dm) ([], b0)).2 :=
  genInv_foldr dm hb0 hnodup hvs

example (dm : VarDomainMap) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint}
    {ts : List VarTransform}
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts)) :
    tObjs = transformObjectives ts objs ∧ tCs = transformConstraints ts cs ∧
      ∃ nf, GenInv dm.unVarDomainMap objs cs ((collectAllVars objs cs).max?.getD 0 + 1)
        (collectAllVars objs cs).toList ts nf :=
  genInv_preprocess h

example {α β : Type} (f : α → β) (l : List α) {a : α} {b : β}
    (h : (a, b) ∈ l.zip (l.map f)) : a ∈ l ∧ b = f a :=
  mem_zip_map h

/-! ## Part 4: implicit binders that moved into a `variable` line

The written statement has the binders `{dm} {objs} {cs}` (or a subset) on the
theorem; the library has them on a `variable` line. `@name` with no argument
checks that the library's binders are the written ones, in the written order,
and that no unused `variable` was picked up. -/

example : ∀ {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {x x' : Assignment} (_hagree : ∀ var, Mentions objs cs var → x var = x' var)
    {obj : ObjectiveFunction} (_hobj : obj ∈ objs), obj.value x = obj.value x' :=
  @value_congr_of_mentions

example : ∀ {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {x x' : Assignment}
    (_hagree : ∀ var, Mentions objs cs var → x var = x' var) (_hx : Feasible dm objs cs x),
    Feasible dm objs cs x' :=
  @feasible_congr

example : ∀ {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {x x' : Assignment}
    (_hagree : ∀ var, Mentions objs cs var → x var = x' var) {obj : ObjectiveFunction}
    (_hobj : obj ∈ objs) (_hx : IsOptimal dm objs cs obj x), IsOptimal dm objs cs obj x' :=
  @isOptimal_congr

example : ∀ {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {y y' : Assignment} (_hagree : ∀ var, Mentions objs cs var → y var = y' var)
    (_hy : FeasibleNonneg objs cs y), FeasibleNonneg objs cs y' :=
  @FeasibleNonneg.congr

example : ∀ {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint}
    (_h : ∀ var, Mentions objs cs var → dm.domainOf var = nonNegative) (y : Assignment),
    Feasible dm objs cs y ↔ FeasibleNonneg objs cs y :=
  @feasible_iff_feasibleNonneg

example : ∀ {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint}
    (_h : ∀ var, Mentions objs cs var → dm.domainOf var = nonNegative) (obj : ObjectiveFunction)
    (y : Assignment), IsOptimal dm objs cs obj y ↔ IsOptimalNonneg objs cs obj y :=
  @isOptimal_iff_isOptimalNonneg

example : ∀ {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint}
    (_h : ∀ var, Mentions objs cs var → dm.domainOf var = nonNegative) (obj : ObjectiveFunction),
    IsUnbounded dm objs cs obj ↔ IsUnboundedNonneg objs cs obj :=
  @isUnbounded_iff_isUnboundedNonneg

example : ∀ {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {y : Assignment} (_hcs : ∀ c ∈ cs, c.Holds y) (_h0 : ∀ var, 0 ≤ y var),
    FeasibleNonneg objs cs y :=
  @feasibleNonneg_of_nonneg

example : ∀ {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {y : Assignment} (_h : FeasibleNonneg objs cs y), FeasibleNonneg [] cs y :=
  @FeasibleNonneg.of_objs

example : ∀ {objs : List ObjectiveFunction} {cs : List PolyConstraint} {y : Assignment}
    (_h : FeasibleNonneg objs cs y),
    ∃ y', (∀ var, 0 ≤ y' var) ∧ (∀ c ∈ cs, c.Holds y') ∧
      ∀ var, Mentions objs cs var → y' var = y var :=
  @FeasibleNonneg.exists_nonneg

example : ∀ {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {y : Assignment} {z : Var} (_hz : ¬ Mentions objs cs z)
    (_hcs : ∀ c ∈ cs, c.Holds y) (_h0 : ∀ var, var ≠ z → 0 ≤ y var), FeasibleNonneg objs cs y :=
  @feasibleNonneg_of_nonneg_of_ne

example : ∀ {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {y : Assignment} {obj : ObjectiveFunction} (_hobj : obj ∈ objs)
    (_hy : FeasibleNonneg objs cs y)
    (_hbest : ∀ y' : Assignment, (∀ var, 0 ≤ y' var) → (∀ c ∈ cs, c.Holds y') →
      obj.NoWorse y y'),
    IsOptimalNonneg objs cs obj y :=
  @isOptimalNonneg_of_forall_nonneg

example : ∀ {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {obj : ObjectiveFunction}
    (_h : ∀ bound, ∃ y : Assignment,
      (∀ var, 0 ≤ y var) ∧ (∀ c ∈ cs, c.Holds y) ∧ obj.Beats y bound),
    IsUnboundedNonneg objs cs obj :=
  @isUnboundedNonneg_of_forall_exists_nonneg

example : ∀ {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {f : Var} (_h : ¬ Mentions objs cs f) {obj : ObjectiveFunction}
    (_hobj : obj ∈ objs), coeff obj.objective f = 0 :=
  @coeff_objective_of_not_mentions

example : ∀ {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {f : Var} (_h : ¬ Mentions objs cs f) {c : PolyConstraint}
    (_hc : c ∈ cs), coeff c.lhs f = 0 :=
  @coeff_lhs_of_not_mentions

-- The main theorems: the library's binders are the plan's `variable` line, in order.
example : ∀ {dm : VarDomainMap} {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint} {ts : List VarTransform}
    (_h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {y : Assignment} (_hy : FeasibleNonneg tObjs tCs y), Feasible dm objs cs (decode ts y) :=
  @feasible_decode

example : ∀ {dm : VarDomainMap} {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint} {ts : List VarTransform}
    (_h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj tObj : ObjectiveFunction} (_hpair : (obj, tObj) ∈ objs.zip tObjs) {m m' : VarLitMap}
    (_hm : IsOptimalNonneg tObjs tCs tObj (assignmentOf m))
    (_hpost : postprocess (collectAllVars objs cs) ts (.optimal m) = .optimal m'),
    IsOptimal dm objs cs obj (assignmentOf m') ∧ ∀ var ∈ m', Mentions objs cs var :=
  @postprocess_eq_optimal

/-! ## Part 5: the hypothesis `h` is met by `rfl`

So the main theorems are not vacuous, and a consumer that does not name the
three results can still apply them. -/

example (dm : VarDomainMap) (objs : List ObjectiveFunction) (cs : List PolyConstraint)
    (y : Assignment)
    (hy : FeasibleNonneg (preprocess (collectAllVars objs cs) objs dm cs).1
      (preprocess (collectAllVars objs cs) objs dm cs).2.1 y) :
    Feasible dm objs cs (decode (preprocess (collectAllVars objs cs) objs dm cs).2.2 y) :=
  feasible_decode rfl hy

example (dm : VarDomainMap) (objs : List ObjectiveFunction) (cs : List PolyConstraint)
    (hno : ∀ y, ¬ FeasibleNonneg (preprocess (collectAllVars objs cs) objs dm cs).1
      (preprocess (collectAllVars objs cs) objs dm cs).2.1 y) (x : Assignment) :
    ¬ Feasible dm objs cs x :=
  not_feasible_of_preprocess rfl hno x

/-! ## Part 6: axioms of a sample -/

#print axioms feasible_decode
#print axioms exists_feasibleNonneg_decode_eq
#print axioms not_feasible_of_preprocess
#print axioms isOptimal_decode
#print axioms isUnbounded_of_preprocess
#print axioms postprocess_optimal
#print axioms postprocess_eq_optimal
#print axioms postprocess_unbounded
#print axioms length_of_preprocess
#print axioms assignmentOf_unapplyTransformsToVarMap
#print axioms value_decode_preprocess
#print axioms mentions_of_mentions_preprocess
#print axioms lowerBound_of_mentions_preprocess
#print axioms genInv_preprocess
#print axioms GenInv.step
#print axioms block_getTransform
#print axioms Block.contains_decode
#print axioms Block.decode_of_encode
#print axioms holds_transformConstraints
#print axioms value_decode
#print axioms mentions_applyTransform
#print axioms evalLinear_splitVarInMap
#print axioms mem_collectAllVars
#print axioms feasible_iff_feasibleNonneg
#print axioms isOptimal_iff_isOptimalNonneg
#print axioms isUnbounded_iff_isUnboundedNonneg
#print axioms FeasibleNonneg.exists_nonneg
#print axioms feasibleNonneg_of_nonneg_of_ne
#print axioms isOptimalNonneg_of_forall_nonneg
#print axioms isUnboundedNonneg_of_forall_exists_nonneg
#print axioms holds_iff_of_sub_eq
#print axioms holds_congr
#print axioms noWorse_iff
#print axioms beats_iff
#print axioms le_max?_getD
#print axioms nodup_toList_treeSet

end Linear.Simplex.ImplReview
