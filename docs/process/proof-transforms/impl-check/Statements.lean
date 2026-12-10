import Linear

/-!
Every theorem statement of `plan.md` and of `plan-review-round1.md`, restated
here with the binders written there and closed with the library theorem of the
same name. The library differs from those texts in which arguments are
implicit; this file checks that each written statement still follows in one
step (`apply` the library theorem, the hypotheses by `assumption`).

The statements are generated from the planner's and the reviewer's proof
files, which hold the plan's statements word for word:
`scratch/Transforms.lean` Parts 0 to 5 and `review-scratch/TransformsPlus.lean`
Part 7, each cut at its `:=`. Left out: `lt_max?_getD_succ`, which Revision 2
replaces by `le_max?_getD` (restated at the end as the review writes it), and
`PhaseShape`, `phaseSpec_of_phaseShape`, `sound_of_phaseShape`, which belong to
the assembly branch. 101 statements.

    nix develop -c lake env lean docs/process/proof-transforms/impl-check/Statements.lean

The expected result is exit 0 and no output.
-/

set_option autoImplicit false

open Linear.Simplex Std

namespace TransformsStatements

/-! ## The plan: `scratch/Transforms.lean`, Parts 0 to 5 -/

-- `feasible_iff_feasibleNonneg`
example {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint}
    (h : ∀ var, Mentions objs cs var → dm.domainOf var = nonNegative) (y : Assignment) :
    Feasible dm objs cs y ↔ FeasibleNonneg objs cs y := by
  apply feasible_iff_feasibleNonneg <;> assumption

-- `isOptimal_iff_isOptimalNonneg`
example {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint}
    (h : ∀ var, Mentions objs cs var → dm.domainOf var = nonNegative) (obj : ObjectiveFunction)
    (y : Assignment) : IsOptimal dm objs cs obj y ↔ IsOptimalNonneg objs cs obj y := by
  apply isOptimal_iff_isOptimalNonneg <;> assumption

-- `isUnbounded_iff_isUnboundedNonneg`
example {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint}
    (h : ∀ var, Mentions objs cs var → dm.domainOf var = nonNegative) (obj : ObjectiveFunction) :
    IsUnbounded dm objs cs obj ↔ IsUnboundedNonneg objs cs obj := by
  apply isUnbounded_iff_isUnboundedNonneg <;> assumption

-- `feasibleNonneg_of_nonneg`
example {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {y : Assignment} (hcs : ∀ c ∈ cs, c.Holds y) (h0 : ∀ var, 0 ≤ y var) :
    FeasibleNonneg objs cs y := by
  apply feasibleNonneg_of_nonneg <;> assumption

-- `FeasibleNonneg.of_objs`
example {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {y : Assignment} (h : FeasibleNonneg objs cs y) : FeasibleNonneg [] cs y := by
  apply FeasibleNonneg.of_objs <;> assumption

-- `lhs_withLhs`
example (l : VarLitMapSum) (c : PolyConstraint) : (withLhs l c).lhs = l := by
  apply lhs_withLhs <;> assumption

-- `rhs_withLhs`
example (l : VarLitMapSum) (c : PolyConstraint) : (withLhs l c).rhs = c.rhs := by
  apply rhs_withLhs <;> assumption

-- `lhs_withRhs`
example (r : SimplexNum) (c : PolyConstraint) : (withRhs r c).lhs = c.lhs := by
  apply lhs_withRhs <;> assumption

-- `rhs_withRhs`
example (r : SimplexNum) (c : PolyConstraint) : (withRhs r c).rhs = r := by
  apply rhs_withRhs <;> assumption

-- `constraintKind_withLhs`
example (l : VarLitMapSum) (c : PolyConstraint) :
    constraintKind (withLhs l c) = constraintKind c := by
  apply constraintKind_withLhs <;> assumption

-- `constraintKind_withRhs`
example (r : SimplexNum) (c : PolyConstraint) :
    constraintKind (withRhs r c) = constraintKind c := by
  apply constraintKind_withRhs <;> assumption

-- `objective_withObjective`
example (o : VarLitMapSum) (obj : ObjectiveFunction) :
    (withObjective o obj).objective = o := by
  apply objective_withObjective <;> assumption

-- `isMax_withObjective`
example (o : VarLitMapSum) (obj : ObjectiveFunction) :
    isMax (withObjective o obj) = isMax obj := by
  apply isMax_withObjective <;> assumption

-- `holds_iff_of_sub_eq`
example (c c' : PolyConstraint) (x y : Assignment)
    (hkind : constraintKind c' = constraintKind c)
    (h : evalLinear c'.lhs y - c'.rhs = evalLinear c.lhs x - c.rhs) : c'.Holds y ↔ c.Holds x := by
  apply holds_iff_of_sub_eq <;> assumption

-- `holds_congr`
example (c : PolyConstraint) (x y : Assignment)
    (h : ∀ var, var ∈ c.lhs → x var = y var) : c.Holds x ↔ c.Holds y := by
  apply holds_congr <;> assumption

-- `noWorse_iff`
example (obj : ObjectiveFunction) (x y : Assignment) :
    obj.NoWorse x y ↔ if isMax obj then obj.value y ≤ obj.value x else obj.value x ≤ obj.value y := by
  apply noWorse_iff <;> assumption

-- `beats_iff`
example (obj : ObjectiveFunction) (y : Assignment) (bound : SimplexNum) :
    obj.Beats y bound ↔ if isMax obj then bound < obj.value y else obj.value y < bound := by
  apply beats_iff <;> assumption

-- `shiftVarInMap_snd`
example (v f : Var) (s : SimplexNum) (e : VarLitMapSum) :
    (shiftVarInMap v f s e).2 = coeff e v * s := by
  apply shiftVarInMap_snd <;> assumption

-- `mem_shiftVarInMap`
example (v f : Var) (s : SimplexNum) (e : VarLitMapSum) (w : Var) :
    w ∈ (shiftVarInMap v f s e).1 ↔ (w ∈ e ∧ w ≠ v) ∨ (w = f ∧ v ∈ e) := by
  apply mem_shiftVarInMap <;> assumption

-- `evalLinear_shiftVarInMap`
example (v f : Var) (s : SimplexNum) (e : VarLitMapSum) (y : Assignment)
    (hf : coeff e f = 0) :
    evalLinear (shiftVarInMap v f s e).1 y = evalLinear e y + coeff e v * (y f - y v) := by
  apply evalLinear_shiftVarInMap <;> assumption

-- `mem_splitVarInMap`
example (v p n : Var) (e : VarLitMapSum) (w : Var) :
    w ∈ splitVarInMap v p n e ↔ (w ∈ e ∧ w ≠ v) ∨ ((w = p ∨ w = n) ∧ v ∈ e) := by
  apply mem_splitVarInMap <;> assumption

-- `evalLinear_splitVarInMap`
example (v p n : Var) (e : VarLitMapSum) (y : Assignment)
    (hpn : p ≠ n) (hp : coeff e p = 0) (hn : coeff e n = 0) :
    evalLinear (splitVarInMap v p n e) y = evalLinear e y + coeff e v * (y p - y n - y v) := by
  apply evalLinear_splitVarInMap <;> assumption

-- `lhs_applyShiftToConstraint`
example (v f : Var) (s : SimplexNum) (c : PolyConstraint) :
    (applyShiftToConstraint v f s c).lhs = (shiftVarInMap v f s c.lhs).1 := by
  apply lhs_applyShiftToConstraint <;> assumption

-- `lhs_applySplitToConstraint`
example (v p n : Var) (c : PolyConstraint) :
    (applySplitToConstraint v p n c).lhs = splitVarInMap v p n c.lhs := by
  apply lhs_applySplitToConstraint <;> assumption

-- `mem_lhs_applyFixToConstraint`
example (v : Var) (a : SimplexNum) (c : PolyConstraint) (w : Var) :
    w ∈ (applyFixToConstraint v a c).lhs ↔ w ∈ c.lhs ∧ w ≠ v := by
  apply mem_lhs_applyFixToConstraint <;> assumption

-- `holds_applyShiftToConstraint`
example (v f : Var) (s : SimplexNum) (c : PolyConstraint)
    (y : Assignment) (hf : coeff c.lhs f = 0) :
    (applyShiftToConstraint v f s c).Holds y ↔ c.Holds ((VarTransform.shift v f s).decode y) := by
  apply holds_applyShiftToConstraint <;> assumption

-- `holds_applySplitToConstraint`
example (v p n : Var) (c : PolyConstraint) (y : Assignment)
    (hpn : p ≠ n) (hp : coeff c.lhs p = 0) (hn : coeff c.lhs n = 0) :
    (applySplitToConstraint v p n c).Holds y ↔ c.Holds ((VarTransform.split v p n).decode y) := by
  apply holds_applySplitToConstraint <;> assumption

-- `holds_applyFixToConstraint`
example (v : Var) (a : SimplexNum) (c : PolyConstraint)
    (y : Assignment) :
    (applyFixToConstraint v a c).Holds y ↔ c.Holds ((VarTransform.fix v a).decode y) := by
  apply holds_applyFixToConstraint <;> assumption

-- `coeff_objective_of_not_mentions`
example {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {f : Var} (h : ¬ Mentions objs cs f) {obj : ObjectiveFunction}
    (hobj : obj ∈ objs) : coeff obj.objective f = 0 := by
  apply coeff_objective_of_not_mentions <;> assumption

-- `coeff_lhs_of_not_mentions`
example {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {f : Var} (h : ¬ Mentions objs cs f) {c : PolyConstraint}
    (hc : c ∈ cs) : coeff c.lhs f = 0 := by
  apply coeff_lhs_of_not_mentions <;> assumption

-- `holds_applyTransformToConstraints`
example (t : VarTransform) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (y : Assignment) (hfresh : t.Fresh objs cs) :
    (∀ c ∈ applyTransformToConstraints t cs, c.Holds y)
      ↔ t.BoundHolds y ∧ ∀ c ∈ cs, c.Holds (t.decode y) := by
  apply holds_applyTransformToConstraints <;> assumption

-- `isMax_applyTransformToObjective`
example (t : VarTransform) (obj : ObjectiveFunction) :
    isMax (applyTransformToObjective t obj) = isMax obj := by
  apply isMax_applyTransformToObjective <;> assumption

-- `value_decode_one`
example (t : VarTransform) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (obj : ObjectiveFunction) (hobj : obj ∈ objs)
    (hfresh : t.Fresh objs cs) (y : Assignment) :
    obj.value (t.decode y)
      = (applyTransformToObjective t obj).value y + obj.value (t.decode (fun _ => 0)) := by
  apply value_decode_one <;> assumption

-- `value_decode_one_origin`
example (t : VarTransform) (obj : ObjectiveFunction) :
    obj.value (t.decode (fun _ => 0))
      = match t with
        | .shift v _ s => coeff obj.objective v * s
        | .fix v a => coeff obj.objective v * a
        | _ => 0 := by
  apply value_decode_one_origin <;> assumption

-- `mentions_map_subst`
example (objs : List ObjectiveFunction) (cs : List PolyConstraint)
    (g₁ : ObjectiveFunction → ObjectiveFunction) (g₂ : PolyConstraint → PolyConstraint)
    (v : Var) (F : Var → Prop)
    (h₁ : ∀ obj w, w ∈ (g₁ obj).objective ↔ (w ∈ obj.objective ∧ w ≠ v) ∨ (F w ∧ v ∈ obj.objective))
    (h₂ : ∀ c w, w ∈ (g₂ c).lhs ↔ (w ∈ c.lhs ∧ w ≠ v) ∨ (F w ∧ v ∈ c.lhs)) (w : Var) :
    Mentions (objs.map g₁) (cs.map g₂) w
      ↔ (Mentions objs cs w ∧ w ≠ v) ∨ (F w ∧ Mentions objs cs v) := by
  apply mentions_map_subst <;> assumption

-- `applyTransformToObjective_addUpperBound`
example (v : Var) (u : SimplexNum) :
    applyTransformToObjective (.addUpperBound v u) = id := by
  apply applyTransformToObjective_addUpperBound <;> assumption

-- `applyTransformToObjective_shift`
example (v f : Var) (s : SimplexNum) :
    applyTransformToObjective (.shift v f s) = applyShiftToObjective v f s := by
  apply applyTransformToObjective_shift <;> assumption

-- `applyTransformToObjective_split`
example (v p n : Var) :
    applyTransformToObjective (.split v p n) = applySplitToObjective v p n := by
  apply applyTransformToObjective_split <;> assumption

-- `applyTransformToObjective_fix`
example (v : Var) (a : SimplexNum) :
    applyTransformToObjective (.fix v a)
      = fun obj => withObjective (obj.objective.erase v) obj := by
  apply applyTransformToObjective_fix <;> assumption

-- `mentions_applyTransform`
example (t : VarTransform) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (w : Var) :
    Mentions (objs.map (applyTransformToObjective t)) (applyTransformToConstraints t cs) w
      ↔ match t with
        | .addUpperBound v _ => Mentions objs cs w ∨ w = v
        | .shift v f _ => (Mentions objs cs w ∧ w ≠ v) ∨ (w = f ∧ Mentions objs cs v)
        | .split v p n => (Mentions objs cs w ∧ w ≠ v) ∨ ((w = p ∨ w = n) ∧ Mentions objs cs v)
        | .fix v _ => Mentions objs cs w ∧ w ≠ v := by
  apply mentions_applyTransform <;> assumption

-- `decode_nil`
example (y : Assignment) : decode [] y = y := by
  apply decode_nil <;> assumption

-- `decode_cons`
example (t : VarTransform) (ts : List VarTransform) (y : Assignment) :
    decode (t :: ts) y = decode ts (t.decode y) := by
  apply decode_cons <;> assumption

-- `decode_append`
example (ts ts' : List VarTransform) (y : Assignment) :
    decode (ts ++ ts') y = decode ts' (decode ts y) := by
  apply decode_append <;> assumption

-- `transformConstraints_nil`
example (cs : List PolyConstraint) :
    transformConstraints [] cs = cs := by
  apply transformConstraints_nil <;> assumption

-- `transformConstraints_cons`
example (t : VarTransform) (ts : List VarTransform)
    (cs : List PolyConstraint) :
    transformConstraints (t :: ts) cs = applyTransformToConstraints t (transformConstraints ts cs) := by
  apply transformConstraints_cons <;> assumption

-- `transformConstraints_append`
example (ts ts' : List VarTransform) (cs : List PolyConstraint) :
    transformConstraints (ts ++ ts') cs = transformConstraints ts (transformConstraints ts' cs) := by
  apply transformConstraints_append <;> assumption

-- `transformObjectives_nil`
example (objs : List ObjectiveFunction) :
    transformObjectives [] objs = objs := by
  apply transformObjectives_nil <;> assumption

-- `transformObjectives_cons`
example (t : VarTransform) (ts : List VarTransform)
    (objs : List ObjectiveFunction) :
    transformObjectives (t :: ts) objs
      = (transformObjectives ts objs).map (applyTransformToObjective t) := by
  apply transformObjectives_cons <;> assumption

-- `transformObjectives_append`
example (ts ts' : List VarTransform) (objs : List ObjectiveFunction) :
    transformObjectives (ts ++ ts') objs = transformObjectives ts (transformObjectives ts' objs) := by
  apply transformObjectives_append <;> assumption

-- `mentions_cons`
example (t : VarTransform) (ts : List VarTransform) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (w : Var) :
    Mentions (transformObjectives (t :: ts) objs) (transformConstraints (t :: ts) cs) w
      ↔ match t with
        | .addUpperBound v _ =>
          Mentions (transformObjectives ts objs) (transformConstraints ts cs) w ∨ w = v
        | .shift v f _ =>
          (Mentions (transformObjectives ts objs) (transformConstraints ts cs) w ∧ w ≠ v) ∨
            (w = f ∧ Mentions (transformObjectives ts objs) (transformConstraints ts cs) v)
        | .split v p n =>
          (Mentions (transformObjectives ts objs) (transformConstraints ts cs) w ∧ w ≠ v) ∨
            ((w = p ∨ w = n) ∧
              Mentions (transformObjectives ts objs) (transformConstraints ts cs) v)
        | .fix v _ =>
          Mentions (transformObjectives ts objs) (transformConstraints ts cs) w ∧ w ≠ v := by
  apply mentions_cons <;> assumption

-- `freshFor_append`
example (objs : List ObjectiveFunction) (cs : List PolyConstraint)
    (ts ts' : List VarTransform) :
    FreshFor objs cs (ts ++ ts')
      ↔ FreshFor objs cs ts' ∧
        FreshFor (transformObjectives ts' objs) (transformConstraints ts' cs) ts := by
  apply freshFor_append <;> assumption

-- `boundsHold_append`
example (ts ts' : List VarTransform) (y : Assignment) :
    BoundsHold (ts ++ ts') y ↔ BoundsHold ts y ∧ BoundsHold ts' (decode ts y) := by
  apply boundsHold_append <;> assumption

-- `isMax_foldr_applyTransformToObjective`
example (ts : List VarTransform)
    (obj : ObjectiveFunction) : isMax (ts.foldr applyTransformToObjective obj) = isMax obj := by
  apply isMax_foldr_applyTransformToObjective <;> assumption

-- `holds_transformConstraints`
example (objs : List ObjectiveFunction) (cs : List PolyConstraint)
    (ts : List VarTransform) (hfresh : FreshFor objs cs ts) (y : Assignment) :
    (∀ c ∈ transformConstraints ts cs, c.Holds y)
      ↔ BoundsHold ts y ∧ ∀ c ∈ cs, c.Holds (decode ts y) := by
  apply holds_transformConstraints <;> assumption

-- `value_decode`
example (objs : List ObjectiveFunction) (cs : List PolyConstraint)
    (ts : List VarTransform) (hfresh : FreshFor objs cs ts) (obj : ObjectiveFunction)
    (hobj : obj ∈ objs) (y : Assignment) :
    obj.value (decode ts y)
      = (ts.foldr applyTransformToObjective obj).value y + obj.value (decode ts (fun _ => 0)) := by
  apply value_decode <;> assumption

-- `encode_nil`
example (x : Assignment) : encode [] x = x := by
  apply encode_nil <;> assumption

-- `encode_cons`
example (t : VarTransform) (ts : List VarTransform) (x : Assignment) :
    encode (t :: ts) x = encode ts (t.encode x) := by
  apply encode_cons <;> assumption

-- `block_getTransform`
example (nf v : Var) (d : VarDomain) :
    Block nf v d (getTransform nf v d).1 (getTransform nf v d).2 := by
  apply block_getTransform <;> assumption

section Block

variable {nf v : Var} {d : VarDomain} {T : List VarTransform} {off : Nat}

-- `Block.decode_of_ne`
example (h : Block nf v d T off) (y : Assignment) {w : Var} (hw : w ≠ v) :
    decode T y w = y w := by
  apply Block.decode_of_ne <;> assumption

-- `Block.mentions_iff`
example (h : Block nf v d T off) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) {w : Var} (hw : w ≠ v) (hlt : w < nf) :
    Mentions (transformObjectives T objs) (transformConstraints T cs) w ↔ Mentions objs cs w := by
  apply Block.mentions_iff <;> assumption

-- `Block.mentions_lt`
example (h : Block nf v d T off) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (hlt : ∀ w, Mentions objs cs w → w < nf) (hv : v < nf) {w : Var}
    (hw : Mentions (transformObjectives T objs) (transformConstraints T cs) w) : w < nf + off := by
  apply Block.mentions_lt <;> assumption

-- `Block.lowerBound_of_mentions`
example (h : Block nf v d T off) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (hv : v < nf)
    (hm : Mentions (transformObjectives T objs) (transformConstraints T cs) v) :
    d.lowerBound = some 0 := by
  apply Block.lowerBound_of_mentions <;> assumption

-- `Block.freshFor`
example (h : Block nf v d T off) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (hlt : ∀ w, Mentions objs cs w → w < nf) (hv : v < nf) :
    FreshFor objs cs T := by
  apply Block.freshFor <;> assumption

-- `Block.contains_decode`
example (h : Block nf v d T off) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (hv : Mentions objs cs v) (y : Assignment)
    (hb : BoundsHold T y)
    (hnn : ∀ w, Mentions (transformObjectives T objs) (transformConstraints T cs) w →
      (w = v ∨ nf ≤ w) → 0 ≤ y w) :
    d.Contains (decode T y v) := by
  apply Block.contains_decode <;> assumption

-- `Block.encode_of_not_fresh`
example (h : Block nf v d T off) (x : Assignment) {w : Var}
    (hw : w < nf ∨ nf + off ≤ w) : encode T x w = x w := by
  apply Block.encode_of_not_fresh <;> assumption

-- `Block.encode_nonneg`
example (h : Block nf v d T off) (x : Assignment) (hx : d.Contains (x v))
    {w : Var} (h1 : nf ≤ w) (h2 : w < nf + off) : 0 ≤ encode T x w := by
  apply Block.encode_nonneg <;> assumption

-- `Block.decode_of_encode`
example (h : Block nf v d T off) (x : Assignment) (hx : d.Contains (x v))
    (hv : v < nf) (y : Assignment) (hyv : y v = x v)
    (hy : ∀ w, nf ≤ w → w < nf + off → y w = encode T x w) :
    decode T y = y ∧ BoundsHold T y := by
  apply Block.decode_of_encode <;> assumption

-- `Block.assignmentOf_unapply`
example (h : Block nf v d T off) (m : VarLitMap)
    (a : Assignment) (hma : ∀ u, u < nf + off → assignmentOf m u = a u) {u : Var} (hu : u < nf) :
    assignmentOf (unapplyTransformsToVarMap T m) u = decode T a u := by
  apply Block.assignmentOf_unapply <;> assumption

end Block

-- `unapplyTransformsToVarMap_append`
example (ts ts' : List VarTransform) (m : VarLitMap) :
    unapplyTransformsToVarMap (ts ++ ts') m
      = unapplyTransformsToVarMap ts' (unapplyTransformsToVarMap ts m) := by
  apply unapplyTransformsToVarMap_append <;> assumption

-- `genInv_nil`
example (dm : TreeMap Var VarDomain) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (b0 : Var) (hb0 : ∀ w, Mentions objs cs w → w < b0) :
    GenInv dm objs cs b0 [] [] b0 := by
  apply genInv_nil <;> assumption

-- `GenInv.step`
example {dm : TreeMap Var VarDomain} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {b0 : Var} {vs : List Var} {ts : List VarTransform} {nf : Var}
    (inv : GenInv dm objs cs b0 vs ts nf) (hb0 : ∀ w, Mentions objs cs w → w < b0)
    (hvs : ∀ u ∈ vs, Mentions objs cs u) {v : Var} (hv : Mentions objs cs v) (hnot : v ∉ vs)
    {T : List VarTransform} {off : Nat} (hT : Block nf v (dm.getD v unbounded) T off) :
    GenInv dm objs cs b0 (v :: vs) (T ++ ts) (nf + off) := by
  apply GenInv.step <;> assumption

-- `foldr_generateTransform_cons`
example (dm : TreeMap Var VarDomain) (b0 v : Var) (vs : List Var) :
    (v :: vs).foldr (generateTransform dm) ([], b0)
      = ((getTransform (vs.foldr (generateTransform dm) ([], b0)).2 v (dm.getD v unbounded)).1
            ++ (vs.foldr (generateTransform dm) ([], b0)).1,
          (vs.foldr (generateTransform dm) ([], b0)).2
            + (getTransform (vs.foldr (generateTransform dm) ([], b0)).2 v
                (dm.getD v unbounded)).2) := by
  apply foldr_generateTransform_cons <;> assumption

-- `genInv_foldr`
example (dm : TreeMap Var VarDomain) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (b0 : Var) (hb0 : ∀ w, Mentions objs cs w → w < b0)
    (vs : List Var) (hnodup : vs.Nodup) (hvs : ∀ u ∈ vs, Mentions objs cs u) :
    GenInv dm objs cs b0 vs (vs.foldr (generateTransform dm) ([], b0)).1
      (vs.foldr (generateTransform dm) ([], b0)).2 := by
  apply genInv_foldr <;> assumption

-- `mem_collectAllVars`
example (objs : List ObjectiveFunction) (cs : List PolyConstraint) (v : Var) :
    v ∈ collectAllVars objs cs ↔ Mentions objs cs v := by
  apply mem_collectAllVars <;> assumption

-- `nodup_toList_treeSet`
example (s : TreeSet Var) : s.toList.Nodup := by
  apply nodup_toList_treeSet <;> assumption

-- `preprocess_eq`
example {allVars : TreeSet Var} {objs : List ObjectiveFunction} {dm : VarDomainMap}
    {cs : List PolyConstraint} {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint}
    {ts : List VarTransform} (h : preprocess allVars objs dm cs = (tObjs, tCs, ts)) :
    tObjs = transformObjectives ts objs ∧ tCs = transformConstraints ts cs ∧
      ts = (allVars.toList.foldr (generateTransform dm.unVarDomainMap)
        ([], allVars.max?.getD 0 + 1)).1 := by
  apply preprocess_eq <;> assumption

-- `genInv_preprocess`
example (dm : VarDomainMap) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint}
    {ts : List VarTransform}
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts)) :
    tObjs = transformObjectives ts objs ∧ tCs = transformConstraints ts cs ∧
      ∃ nf, GenInv dm.unVarDomainMap objs cs ((collectAllVars objs cs).max?.getD 0 + 1)
        (collectAllVars objs cs).toList ts nf := by
  apply genInv_preprocess <;> assumption

section Main

variable {dm : VarDomainMap} {objs : List ObjectiveFunction} {cs : List PolyConstraint}
  {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint} {ts : List VarTransform}

-- `feasible_decode`
example (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {y : Assignment} (hy : FeasibleNonneg tObjs tCs y) : Feasible dm objs cs (decode ts y) := by
  apply feasible_decode <;> assumption

-- `value_decode_preprocess`
example
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj : ObjectiveFunction} (hobj : obj ∈ objs) (y : Assignment) :
    obj.value (decode ts y)
      = (ts.foldr applyTransformToObjective obj).value y + obj.value (decode ts (fun _ => 0)) := by
  apply value_decode_preprocess <;> assumption

-- `exists_feasibleNonneg_decode_eq`
example
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {x : Assignment} (hx : Feasible dm objs cs x) :
    ∃ y, FeasibleNonneg tObjs tCs y ∧ ∀ var, Mentions objs cs var → decode ts y var = x var := by
  apply exists_feasibleNonneg_decode_eq <;> assumption

-- `assignmentOf_unapplyTransformsToVarMap`
example
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    (m : VarLitMap) {var : Var} (hvar : Mentions objs cs var) :
    assignmentOf (unapplyTransformsToVarMap ts m) var = decode ts (assignmentOf m) var := by
  apply assignmentOf_unapplyTransformsToVarMap <;> assumption

-- `mentions_of_mentions_preprocess`
example
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {w : Var} (hw : Mentions tObjs tCs w) :
    Mentions objs cs w ∨ (collectAllVars objs cs).max?.getD 0 < w := by
  apply mentions_of_mentions_preprocess <;> assumption

-- `lowerBound_of_mentions_preprocess`
example
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {w : Var} (hw : Mentions tObjs tCs w) (hw' : Mentions objs cs w) :
    (dm.domainOf w).lowerBound = some 0 := by
  apply lowerBound_of_mentions_preprocess <;> assumption

end Main

-- `feasible_congr`
example {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {x x' : Assignment}
    (hagree : ∀ var, Mentions objs cs var → x var = x' var) (hx : Feasible dm objs cs x) :
    Feasible dm objs cs x' := by
  apply feasible_congr <;> assumption

-- `FeasibleNonneg.congr`
example {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {y y' : Assignment} (hagree : ∀ var, Mentions objs cs var → y var = y' var)
    (hy : FeasibleNonneg objs cs y) : FeasibleNonneg objs cs y' := by
  apply FeasibleNonneg.congr <;> assumption

-- `value_congr_of_mentions`
example {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {x x' : Assignment} (hagree : ∀ var, Mentions objs cs var → x var = x' var)
    {obj : ObjectiveFunction} (hobj : obj ∈ objs) : obj.value x = obj.value x' := by
  apply value_congr_of_mentions <;> assumption

-- `isOptimal_congr`
example {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {x x' : Assignment}
    (hagree : ∀ var, Mentions objs cs var → x var = x' var) {obj : ObjectiveFunction}
    (hobj : obj ∈ objs) (hx : IsOptimal dm objs cs obj x) : IsOptimal dm objs cs obj x' := by
  apply isOptimal_congr <;> assumption

-- `mem_zip_map`
example {α β : Type} (f : α → β) (l : List α) {a : α} {b : β}
    (h : (a, b) ∈ l.zip (l.map f)) : a ∈ l ∧ b = f a := by
  apply mem_zip_map <;> assumption

section Transport

variable {dm : VarDomainMap} {objs : List ObjectiveFunction} {cs : List PolyConstraint}
  {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint} {ts : List VarTransform}

-- `of_mem_zip_preprocess`
example
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj tObj : ObjectiveFunction} (hpair : (obj, tObj) ∈ objs.zip tObjs) :
    obj ∈ objs ∧ tObj = ts.foldr applyTransformToObjective obj := by
  apply of_mem_zip_preprocess <;> assumption

-- `not_feasible_of_preprocess`
example
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    (hno : ∀ y, ¬ FeasibleNonneg tObjs tCs y) (x : Assignment) : ¬ Feasible dm objs cs x := by
  apply not_feasible_of_preprocess <;> assumption

-- `isOptimal_decode`
example
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj tObj : ObjectiveFunction} (hpair : (obj, tObj) ∈ objs.zip tObjs) {y : Assignment}
    (hy : IsOptimalNonneg tObjs tCs tObj y) : IsOptimal dm objs cs obj (decode ts y) := by
  apply isOptimal_decode <;> assumption

-- `isUnbounded_of_preprocess`
example
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj tObj : ObjectiveFunction} (hpair : (obj, tObj) ∈ objs.zip tObjs)
    (hu : IsUnboundedNonneg tObjs tCs tObj) : IsUnbounded dm objs cs obj := by
  apply isUnbounded_of_preprocess <;> assumption

-- `postprocess_optimal`
example
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj tObj : ObjectiveFunction} (hpair : (obj, tObj) ∈ objs.zip tObjs) {m : VarLitMap}
    (hm : IsOptimalNonneg tObjs tCs tObj (assignmentOf m)) :
    ∃ m', postprocess (collectAllVars objs cs) ts (.optimal m) = .optimal m' ∧
      IsOptimal dm objs cs obj (assignmentOf m') ∧ ∀ var ∈ m', Mentions objs cs var := by
  apply postprocess_optimal <;> assumption

-- `postprocess_unbounded`
example (vars : TreeSet Var) (ts : List VarTransform) :
    postprocess vars ts .unbounded = .unbounded := by
  apply postprocess_unbounded <;> assumption

end Transport

/-! ## The review: `review-scratch/TransformsPlus.lean`, Part 7 -/

section Bridge

variable {objs : List ObjectiveFunction} {cs : List PolyConstraint} {y : Assignment}

-- `FeasibleNonneg.exists_nonneg`
example (h : FeasibleNonneg objs cs y) :
    ∃ y', (∀ var, 0 ≤ y' var) ∧ (∀ c ∈ cs, c.Holds y') ∧
      ∀ var, Mentions objs cs var → y' var = y var := by
  apply FeasibleNonneg.exists_nonneg <;> assumption

-- `feasibleNonneg_of_nonneg_of_ne`
example {z : Var} (hz : ¬ Mentions objs cs z)
    (hcs : ∀ c ∈ cs, c.Holds y) (h0 : ∀ var, var ≠ z → 0 ≤ y var) : FeasibleNonneg objs cs y := by
  apply feasibleNonneg_of_nonneg_of_ne <;> assumption

-- `isOptimalNonneg_of_forall_nonneg`
example {obj : ObjectiveFunction} (hobj : obj ∈ objs)
    (hy : FeasibleNonneg objs cs y)
    (hbest : ∀ y' : Assignment, (∀ var, 0 ≤ y' var) → (∀ c ∈ cs, c.Holds y') → obj.NoWorse y y') :
    IsOptimalNonneg objs cs obj y := by
  apply isOptimalNonneg_of_forall_nonneg <;> assumption

-- `isUnboundedNonneg_of_forall_exists_nonneg`
example {obj : ObjectiveFunction}
    (h : ∀ bound, ∃ y : Assignment, (∀ var, 0 ≤ y var) ∧ (∀ c ∈ cs, c.Holds y) ∧ obj.Beats y bound) :
    IsUnboundedNonneg objs cs obj := by
  apply isUnboundedNonneg_of_forall_exists_nonneg <;> assumption

end Bridge

section Post

variable {dm : VarDomainMap} {objs : List ObjectiveFunction} {cs : List PolyConstraint}
  {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint} {ts : List VarTransform}

-- `postprocess_eq_optimal`
example
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj tObj : ObjectiveFunction} (hpair : (obj, tObj) ∈ objs.zip tObjs) {m m' : VarLitMap}
    (hm : IsOptimalNonneg tObjs tCs tObj (assignmentOf m))
    (hpost : postprocess (collectAllVars objs cs) ts (.optimal m) = .optimal m') :
    IsOptimal dm objs cs obj (assignmentOf m') ∧ ∀ var ∈ m', Mentions objs cs var := by
  apply postprocess_eq_optimal <;> assumption

end Post

-- `length_of_preprocess`
example {allVars : TreeSet Var} {objs : List ObjectiveFunction}
    {dm : VarDomainMap} {cs : List PolyConstraint} {tObjs : List ObjectiveFunction}
    {tCs : List PolyConstraint} {ts : List VarTransform}
    (h : preprocess allVars objs dm cs = (tObjs, tCs, ts)) : tObjs.length = objs.length := by
  apply length_of_preprocess <;> assumption

-- `le_max?_getD`, as the review states it (point 5b).
example (s : TreeSet Var) {w : Var} (hw : w ∈ s) : w ≤ s.max?.getD 0 := by
  apply le_max?_getD <;> assumption

end TransformsStatements
