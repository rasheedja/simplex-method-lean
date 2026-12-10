# Plan: the variable transforms are faithful

Branch `proof/transforms`, stacked on `proof/pivot`. Fourth proof branch.

## Intention

`twoPhaseSimplex` solves a rewritten problem: `preprocess` makes every variable
non-negative (`shift`, `split`, `fix`, `addUpperBound`), the phases solve that,
and `postprocess` maps an optimal value map back. This branch proves the
rewriting faithful:

- a feasible point of the transformed problem **decodes** to a feasible point of
  the caller's problem;
- every feasible point of the caller's problem is, on the mentioned variables,
  the decoding of one (**encode**);
- each objective differs from its transform by a constant;
- what `postprocess` computes on a value map is the decoding, on the mentioned
  variables, and its keys are mentioned variables;
- so "no feasible point", "optimal" and "unbounded" for the transformed problem
  give `Sound`'s `infeasible`, `feasible`, `optimal`, `keys` and `unbounded`
  for the caller's problem.

The phases are not looked at. What they must prove is stated here as three
definitions about a problem whose variables are all non-negative
(`FeasibleNonneg`, `IsOptimalNonneg`, `IsUnboundedNonneg`).

No algorithm changes: `Solver/TwoPhase.lean`, `Util.lean`, the spec files and
`Test/` are not edited.

## Status of the statements

**Every definition and theorem below is proved** in
`docs/process/proof-transforms/scratch/Transforms.lean` (Parts 0 to 5), against
the library at a8aea84, with no `sorry`; `#print axioms` of the main theorems
gives `propext`, `Classical.choice`, `Quot.sound` (`scratch/Transforms.out`).
The proofs are in scratch style: bare `simp` and `grind` are used freely. The
statements in this plan are copied from that file.

Part 6 of the same file is a consumer check and not a deliverable: from phase
theorems of an assumed shape (`PhaseSpec`) and the theorems of this plan it
derives `Sound (solve fuel)`.

Nothing in this plan is unproved. Not attempted: counterexample theorems for
dropping a hypothesis (see "Hypotheses"), and the optional item 9.

## Files

| File | Contents |
|---|---|
| `Linear/Simplex/Proofs/LinearExpr.lean` | new last section "Constraints, objectives and feasibility" (item 1) |
| `Linear/Simplex/Proofs/MapLemmas.lean` | three general lemmas (item 1) |
| `Linear/Simplex/Proofs/Nonneg.lean` (new) | the non-negative problem: three definitions and their checked facts (item 2). Imports `LinearExpr` only, so the phase branches can import it without the rest |
| `Linear/Simplex/Proofs/Transforms.lean` (new) | `decode`; one transform; a list of transforms (items 3, 4) |
| `Linear/Simplex/Proofs/Preprocess.lean` (new) | the transforms of one variable; the fold of `preprocess`; the main theorems; `postprocess`; transport (items 5 to 8) |
| `Linear.lean` | three import lines |

## Definitions

### On the reading path of later theorems: fixed by this plan

`Proofs/Nonneg.lean`:

```lean
/-- `y` is a feasible point of a problem in which every variable is
non-negative: every constraint holds and every mentioned variable is `≥ 0`. -/
def FeasibleNonneg (objs : List ObjectiveFunction) (constraints : List PolyConstraint)
    (y : Assignment) : Prop :=
  (∀ c ∈ constraints, c.Holds y) ∧ ∀ var, Mentions objs constraints var → 0 ≤ y var

/-- `IsOptimal` for a problem in which every variable is non-negative. -/
def IsOptimalNonneg (objs : List ObjectiveFunction) (constraints : List PolyConstraint)
    (obj : ObjectiveFunction) (y : Assignment) : Prop :=
  FeasibleNonneg objs constraints y ∧
    ∀ y', FeasibleNonneg objs constraints y' → obj.NoWorse y y'

/-- `IsUnbounded` for a problem in which every variable is non-negative. -/
def IsUnboundedNonneg (objs : List ObjectiveFunction) (constraints : List PolyConstraint)
    (obj : ObjectiveFunction) : Prop :=
  ∀ bound, ∃ y, FeasibleNonneg objs constraints y ∧ obj.Beats y bound
```

`Proofs/Transforms.lean`:

```lean
/-- One transform undone on an assignment of the transformed problem. -/
def VarTransform.decode : VarTransform → Assignment → Assignment
  | .addUpperBound _ _, y => y
  | .shift origVar shiftedVar shiftBy, y =>
    fun var => if var = origVar then y shiftedVar + shiftBy else y var
  | .split origVar posVar negVar, y =>
    fun var => if var = origVar then y posVar - y negVar else y var
  | .fix fixedVar value, y => fun var => if var = fixedVar then value else y var

/-- All transforms undone, in the order `unapplyTransformsToVarMap` uses. -/
def decode (transforms : List VarTransform) (y : Assignment) : Assignment :=
  transforms.foldl (fun acc transform => transform.decode acc) y
```

Use exactly these five, or stop and report why not.

### Auxiliary: appear only in statements of this branch

They may be adjusted in form; every adjustment is listed in the report.

`Proofs/Transforms.lean`:

```lean
/-- The objectives after the transforms, as `preprocess` computes them. -/
def transformObjectives (transforms : List VarTransform) (objs : List ObjectiveFunction) :
    List ObjectiveFunction :=
  objs.map (fun obj => transforms.foldr applyTransformToObjective obj)

/-- The constraints after the transforms, as `preprocess` computes them. -/
def transformConstraints (transforms : List VarTransform) (constraints : List PolyConstraint) :
    List PolyConstraint :=
  transforms.foldr applyTransformToConstraints constraints

/-- The variables a transform introduces are distinct and the problem does not
mention them. -/
def VarTransform.Fresh (objs : List ObjectiveFunction) (constraints : List PolyConstraint) :
    VarTransform → Prop
  | .shift _ shiftedVar _ => ¬ Mentions objs constraints shiftedVar
  | .split _ posVar negVar =>
    posVar ≠ negVar ∧ ¬ Mentions objs constraints posVar ∧ ¬ Mentions objs constraints negVar
  | _ => True

/-- Every transform of the list is `Fresh` for the problem it is applied to:
the problem after the transforms behind it in the list. -/
def FreshFor (objs : List ObjectiveFunction) (constraints : List PolyConstraint) :
    List VarTransform → Prop
  | [] => True
  | t :: ts =>
    FreshFor objs constraints ts ∧
      t.Fresh (transformObjectives ts objs) (transformConstraints ts constraints)

/-- The condition a transform's own new constraint puts on an assignment of the
transformed problem. -/
def VarTransform.BoundHolds : VarTransform → Assignment → Prop
  | .addUpperBound var bound, y => y var ≤ bound
  | _, _ => True

/-- The upper-bound rows of all transforms, each read at the stage of decoding
where its variable has not been substituted yet. -/
def BoundsHold : List VarTransform → Assignment → Prop
  | [], _ => True
  | t :: ts, y => t.BoundHolds y ∧ BoundsHold ts (t.decode y)
```

`Proofs/Preprocess.lean`:

```lean
/-- One transform done on an assignment of the original problem: the new
variables get the values that decode to the old one. Only the existence proof
(`GenInv.exists_decode_eq`) uses it. -/
def VarTransform.encode : VarTransform → Assignment → Assignment
  | .addUpperBound _ _, x => x
  | .shift origVar shiftedVar shiftBy, x =>
    fun var => if var = shiftedVar then x origVar - shiftBy else x var
  | .split origVar posVar negVar, x =>
    fun var =>
      if var = posVar then (if 0 ≤ x origVar then x origVar else 0)
      else if var = negVar then (if 0 ≤ x origVar then 0 else -(x origVar))
      else x var
  | .fix _ _, x => x

/-- All transforms done on an assignment. The order does not matter for the
lists `preprocess` builds; this one makes the induction go through. -/
def encode (transforms : List VarTransform) (x : Assignment) : Assignment :=
  transforms.foldl (fun acc transform => transform.encode acc) x

/-- The shapes of `getTransform nf v d`: the transforms of the variable `v`
with domain `d`, and the number of fresh variables they use, starting at `nf`.
The side conditions `l ≠ u`, `l ≠ 0` of the code are not recorded: no proof
needs them. -/
inductive Block (nf v : Var) (d : VarDomain) : List VarTransform → Nat → Prop
  | fix (l : SimplexNum) : d.lowerBound = some l → d.upperBound = some l →
      Block nf v d [.fix v l] 0
  | upper (u : SimplexNum) : d.lowerBound = some 0 → d.upperBound = some u →
      Block nf v d [.addUpperBound v u] 0
  | shiftUpper (l u : SimplexNum) : d.lowerBound = some l → d.upperBound = some u →
      Block nf v d [.shift v nf l, .addUpperBound v u] 1
  | none : d.lowerBound = some 0 → d.upperBound = none → Block nf v d [] 0
  | shift (l : SimplexNum) : d.lowerBound = some l → d.upperBound = none →
      Block nf v d [.shift v nf l] 1
  | splitUpper (u : SimplexNum) : d.lowerBound = none → d.upperBound = some u →
      Block nf v d [.split v nf (nf + 1), .addUpperBound v u] 2
  | split : d.lowerBound = none → d.upperBound = none →
      Block nf v d [.split v nf (nf + 1)] 2
```

`GenInv`, the invariant of `preprocess`'s fold, is item 6.

### Design decisions, all deliberate

- **Non-negative on the mentioned variables, not everywhere.**
  `FeasibleNonneg objs constraints y` asks `0 ≤ y var` only where
  `Mentions objs constraints var`, as `Feasible` asks for the domain only
  there. This is the form the phases can prove for the map they return: the
  phase-two result map also holds the objective variable, whose value is the
  objective value and may be negative, so `assignmentOf m` is not non-negative
  everywhere. It is non-negative on every variable the transformed objectives
  and constraints mention (checked on 30000 random problems,
  `scratch/Fuzz.lean`, check `interface`). `feasibleNonneg_of_nonneg` covers a
  phase theorem that gives non-negativity everywhere, and
  `FeasibleNonneg.of_objs` one that knows no objectives.
- **`FeasibleNonneg` is `Feasible` with every domain `nonNegative`**
  (`feasible_iff_feasibleNonneg`, and the same for the other two). So the three
  definitions add nothing to what a reader of `Spec.lean` has to trust.
- **The objective list is a parameter.** `Mentions` depends on all objectives
  of the call, so the non-negative problem is `(tObjs, tCs)` with all
  transformed objectives, for every objective that is optimised.
- **`decode` is a `foldl`.** `transformConstraints (t :: ts) cs` is `t` applied
  to `transformConstraints ts cs`: the head of the list is applied last. It is
  therefore undone first, which is what `foldl` does, and it is the order of
  `unapplyTransformsToVarMap`.
- **The objective constant has no definition of its own.** It is the original
  objective at the decoded origin, `obj.value (decode ts (fun _ => 0))`.
  `value_decode_one_origin` spells out what one transform contributes
  (`coeff * shiftBy` for a `shift`, `coeff * value` for a `fix`, 0 otherwise).
- **Keys for freshness, coefficients for values.** `Fresh` says the new
  variable is not *mentioned* (not a key), because that is what the fold's
  bound gives and what `Mentions` is about. The value lemmas underneath
  (`evalLinear_shiftVarInMap`, `evalLinear_splitVarInMap`) ask only for
  coefficient 0. A key with coefficient 0 needs no special case anywhere.
- **Two layers of composition.** Per-transform lemmas are composed along a list
  under `FreshFor` (item 4): constraints and objectives. Per-variable blocks
  are composed along `preprocess`'s `foldr` under `GenInv` (items 5, 6):
  domains, encode, the map level. The domain of a variable is a fact about
  its whole block (`[shift, addUpperBound]` gives both bounds), so the second
  induction is over variables, not transforms.
- **Ids are compared with a bound.** Freshness and distinctness of the new ids
  are never stated as such: the invariant says every mentioned id is below the
  next fresh id `nf`, and a block uses the ids `nf, …, nf + off - 1`.

## Theorems

All in `namespace Linear.Simplex`. Throughout items 7 and 8:

```lean
variable {dm : VarDomainMap} {objs : List ObjectiveFunction} {cs : List PolyConstraint}
  {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint} {ts : List VarTransform}
```

and `h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts)` is
the form `twoPhaseSimplex` binds the three results in.

### 1. Library additions

`Proofs/LinearExpr.lean`, new last section. The phase branches need these too.

```lean
/-- Two constraints with the same relation, read at two assignments: if
`lhs - rhs` has the same value, one holds exactly when the other does. -/
theorem holds_iff_of_sub_eq (c c' : PolyConstraint) (x y : Assignment)
    (hkind : constraintKind c' = constraintKind c)
    (h : evalLinear c'.lhs y - c'.rhs = evalLinear c.lhs x - c.rhs) : c'.Holds y ↔ c.Holds x

/-- A constraint holds at two assignments that agree on its keys. -/
theorem holds_congr (c : PolyConstraint) (x y : Assignment)
    (h : ∀ var, var ∈ c.lhs → x var = y var) : c.Holds x ↔ c.Holds y

theorem noWorse_iff (obj : ObjectiveFunction) (x y : Assignment) :
    obj.NoWorse x y ↔ if isMax obj then obj.value y ≤ obj.value x else obj.value x ≤ obj.value y

theorem beats_iff (obj : ObjectiveFunction) (y : Assignment) (bound : SimplexNum) :
    obj.Beats y bound ↔ if isMax obj then bound < obj.value y else obj.value y < bound

theorem value_congr_of_mentions {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {x x' : Assignment} (hagree : ∀ var, Mentions objs cs var → x var = x' var)
    {obj : ObjectiveFunction} (hobj : obj ∈ objs) : obj.value x = obj.value x'

theorem feasible_congr {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {x x' : Assignment}
    (hagree : ∀ var, Mentions objs cs var → x var = x' var) (hx : Feasible dm objs cs x) :
    Feasible dm objs cs x'

theorem isOptimal_congr {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {x x' : Assignment}
    (hagree : ∀ var, Mentions objs cs var → x var = x' var) {obj : ObjectiveFunction}
    (hobj : obj ∈ objs) (hx : IsOptimal dm objs cs obj x) : IsOptimal dm objs cs obj x'
```

`holds_congr` shares its name with `SpecSanity.holds_congr` (one direction);
as with `evalLinear_congr`, the plain name means the lemma of the library.

`Proofs/MapLemmas.lean`:

```lean
/-- Every element of a set of variables is below `max? + 1`, the first fresh id
of `preprocess`. -/
theorem lt_max?_getD_succ (s : TreeSet Var) {w : Var} (hw : w ∈ s) : w < s.max?.getD 0 + 1

theorem nodup_toList_treeSet (s : TreeSet Var) : s.toList.Nodup

theorem mem_zip_map {α β : Type} (f : α → β) (l : List α) {a : α} {b : β}
    (h : (a, b) ∈ l.zip (l.map f)) : a ∈ l ∧ b = f a
```

### 2. The non-negative problem (`Proofs/Nonneg.lean`)

```lean
theorem feasible_iff_feasibleNonneg {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint}
    (h : ∀ var, Mentions objs cs var → dm.domainOf var = nonNegative) (y : Assignment) :
    Feasible dm objs cs y ↔ FeasibleNonneg objs cs y

theorem isOptimal_iff_isOptimalNonneg {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint}
    (h : ∀ var, Mentions objs cs var → dm.domainOf var = nonNegative) (obj : ObjectiveFunction)
    (y : Assignment) : IsOptimal dm objs cs obj y ↔ IsOptimalNonneg objs cs obj y

theorem isUnbounded_iff_isUnboundedNonneg {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint}
    (h : ∀ var, Mentions objs cs var → dm.domainOf var = nonNegative) (obj : ObjectiveFunction) :
    IsUnbounded dm objs cs obj ↔ IsUnboundedNonneg objs cs obj

theorem feasibleNonneg_of_nonneg {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {y : Assignment} (hcs : ∀ c ∈ cs, c.Holds y) (h0 : ∀ var, 0 ≤ y var) :
    FeasibleNonneg objs cs y

theorem FeasibleNonneg.of_objs {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {y : Assignment} (h : FeasibleNonneg objs cs y) : FeasibleNonneg [] cs y

theorem FeasibleNonneg.congr {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {y y' : Assignment} (hagree : ∀ var, Mentions objs cs var → y var = y' var)
    (hy : FeasibleNonneg objs cs y) : FeasibleNonneg objs cs y'
```

### 3. One transform (`Proofs/Transforms.lean`)

`collectAllVars` and `Mentions` (the phases use it for `collectAllVars []` as
well):

```lean
theorem mem_collectAllVars (objs : List ObjectiveFunction) (cs : List PolyConstraint) (v : Var) :
    v ∈ collectAllVars objs cs ↔ Mentions objs cs v
```

The record-update stand-ins, all `@[simp]`: `lhs_withLhs`, `rhs_withLhs`,
`lhs_withRhs`, `rhs_withRhs`, `constraintKind_withLhs`,
`constraintKind_withRhs`, `objective_withObjective`, `isMax_withObjective`,
each the obvious equation (`(withLhs l c).lhs = l`, …,
`isMax (withObjective o obj) = isMax obj`).

`applyTransformToObjective` at each constructor, as an equation between
functions (`simp` cannot unfold the `match` under `List.map`):
`applyTransformToObjective_addUpperBound` (`= id`), `_shift`
(`= applyShiftToObjective v f s`), `_split` (`= applySplitToObjective v p n`),
`_fix` (`= fun obj => withObjective (obj.objective.erase v) obj`), all `rfl`.

The maps. No hypothesis on the membership lemmas; the value lemmas ask for
coefficient 0 at the new variables:

```lean
theorem shiftVarInMap_snd (v f : Var) (s : SimplexNum) (e : VarLitMapSum) :
    (shiftVarInMap v f s e).2 = coeff e v * s

theorem mem_shiftVarInMap (v f : Var) (s : SimplexNum) (e : VarLitMapSum) (w : Var) :
    w ∈ (shiftVarInMap v f s e).1 ↔ (w ∈ e ∧ w ≠ v) ∨ (w = f ∧ v ∈ e)

theorem evalLinear_shiftVarInMap (v f : Var) (s : SimplexNum) (e : VarLitMapSum) (y : Assignment)
    (hf : coeff e f = 0) :
    evalLinear (shiftVarInMap v f s e).1 y = evalLinear e y + coeff e v * (y f - y v)

theorem mem_splitVarInMap (v p n : Var) (e : VarLitMapSum) (w : Var) :
    w ∈ splitVarInMap v p n e ↔ (w ∈ e ∧ w ≠ v) ∨ ((w = p ∨ w = n) ∧ v ∈ e)

theorem evalLinear_splitVarInMap (v p n : Var) (e : VarLitMapSum) (y : Assignment)
    (hpn : p ≠ n) (hp : coeff e p = 0) (hn : coeff e n = 0) :
    evalLinear (splitVarInMap v p n e) y = evalLinear e y + coeff e v * (y p - y n - y v)
```

One constraint:

```lean
theorem lhs_applyShiftToConstraint (v f : Var) (s : SimplexNum) (c : PolyConstraint) :
    (applyShiftToConstraint v f s c).lhs = (shiftVarInMap v f s c.lhs).1

theorem lhs_applySplitToConstraint (v p n : Var) (c : PolyConstraint) :
    (applySplitToConstraint v p n c).lhs = splitVarInMap v p n c.lhs

theorem mem_lhs_applyFixToConstraint (v : Var) (a : SimplexNum) (c : PolyConstraint) (w : Var) :
    w ∈ (applyFixToConstraint v a c).lhs ↔ w ∈ c.lhs ∧ w ≠ v

theorem holds_applyShiftToConstraint (v f : Var) (s : SimplexNum) (c : PolyConstraint)
    (y : Assignment) (hf : coeff c.lhs f = 0) :
    (applyShiftToConstraint v f s c).Holds y ↔ c.Holds ((VarTransform.shift v f s).decode y)

theorem holds_applySplitToConstraint (v p n : Var) (c : PolyConstraint) (y : Assignment)
    (hpn : p ≠ n) (hp : coeff c.lhs p = 0) (hn : coeff c.lhs n = 0) :
    (applySplitToConstraint v p n c).Holds y ↔ c.Holds ((VarTransform.split v p n).decode y)

theorem holds_applyFixToConstraint (v : Var) (a : SimplexNum) (c : PolyConstraint)
    (y : Assignment) :
    (applyFixToConstraint v a c).Holds y ↔ c.Holds ((VarTransform.fix v a).decode y)
```

(The `lhs` of `applyFixToConstraint` is stated by membership only: in the
`none` branch the constraint is returned as it is, and `m.erase k = m` for an
absent key is not a fact about `TreeMap` one can use.)

Freshness, read as coefficients:

```lean
theorem coeff_objective_of_not_mentions {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {f : Var} (h : ¬ Mentions objs cs f) {obj : ObjectiveFunction}
    (hobj : obj ∈ objs) : coeff obj.objective f = 0

theorem coeff_lhs_of_not_mentions {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {f : Var} (h : ¬ Mentions objs cs f) {c : PolyConstraint}
    (hc : c ∈ cs) : coeff c.lhs f = 0
```

**The three facts about one transform**: constraints, objective, mentioned
variables.

```lean
theorem holds_applyTransformToConstraints (t : VarTransform) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (y : Assignment) (hfresh : t.Fresh objs cs) :
    (∀ c ∈ applyTransformToConstraints t cs, c.Holds y)
      ↔ t.BoundHolds y ∧ ∀ c ∈ cs, c.Holds (t.decode y)

@[simp] theorem isMax_applyTransformToObjective (t : VarTransform) (obj : ObjectiveFunction) :
    isMax (applyTransformToObjective t obj) = isMax obj

theorem value_decode_one (t : VarTransform) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (obj : ObjectiveFunction) (hobj : obj ∈ objs)
    (hfresh : t.Fresh objs cs) (y : Assignment) :
    obj.value (t.decode y)
      = (applyTransformToObjective t obj).value y + obj.value (t.decode (fun _ => 0))

theorem value_decode_one_origin (t : VarTransform) (obj : ObjectiveFunction) :
    obj.value (t.decode (fun _ => 0))
      = match t with
        | .shift v _ s => coeff obj.objective v * s
        | .fix v a => coeff obj.objective v * a
        | _ => 0

theorem mentions_map_subst (objs : List ObjectiveFunction) (cs : List PolyConstraint)
    (g₁ : ObjectiveFunction → ObjectiveFunction) (g₂ : PolyConstraint → PolyConstraint)
    (v : Var) (F : Var → Prop)
    (h₁ : ∀ obj w, w ∈ (g₁ obj).objective ↔ (w ∈ obj.objective ∧ w ≠ v) ∨ (F w ∧ v ∈ obj.objective))
    (h₂ : ∀ c w, w ∈ (g₂ c).lhs ↔ (w ∈ c.lhs ∧ w ≠ v) ∨ (F w ∧ v ∈ c.lhs)) (w : Var) :
    Mentions (objs.map g₁) (cs.map g₂) w
      ↔ (Mentions objs cs w ∧ w ≠ v) ∨ (F w ∧ Mentions objs cs v)

theorem mentions_applyTransform (t : VarTransform) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (w : Var) :
    Mentions (objs.map (applyTransformToObjective t)) (applyTransformToConstraints t cs) w
      ↔ match t with
        | .addUpperBound v _ => Mentions objs cs w ∨ w = v
        | .shift v f _ => (Mentions objs cs w ∧ w ≠ v) ∨ (w = f ∧ Mentions objs cs v)
        | .split v p n => (Mentions objs cs w ∧ w ≠ v) ∨ ((w = p ∨ w = n) ∧ Mentions objs cs v)
        | .fix v _ => Mentions objs cs w ∧ w ≠ v
```

`mentions_applyTransform` has no hypothesis: it is exact for any transform on
any problem.

### 4. A list of transforms (`Proofs/Transforms.lean`)

The equations: `decode_nil`, `decode_cons` (both `@[simp]`, `rfl`),
`transformConstraints_nil`, `transformObjectives_nil` (`@[simp]`), and

```lean
theorem decode_append (ts ts' : List VarTransform) (y : Assignment) :
    decode (ts ++ ts') y = decode ts' (decode ts y)

theorem transformConstraints_cons (t : VarTransform) (ts : List VarTransform)
    (cs : List PolyConstraint) :
    transformConstraints (t :: ts) cs = applyTransformToConstraints t (transformConstraints ts cs)

theorem transformConstraints_append (ts ts' : List VarTransform) (cs : List PolyConstraint) :
    transformConstraints (ts ++ ts') cs = transformConstraints ts (transformConstraints ts' cs)

theorem transformObjectives_cons (t : VarTransform) (ts : List VarTransform)
    (objs : List ObjectiveFunction) :
    transformObjectives (t :: ts) objs
      = (transformObjectives ts objs).map (applyTransformToObjective t)

theorem transformObjectives_append (ts ts' : List VarTransform) (objs : List ObjectiveFunction) :
    transformObjectives (ts ++ ts') objs = transformObjectives ts (transformObjectives ts' objs)

theorem mentions_cons (t : VarTransform) (ts : List VarTransform) (objs : List ObjectiveFunction)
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
          Mentions (transformObjectives ts objs) (transformConstraints ts cs) w ∧ w ≠ v

theorem freshFor_append (objs : List ObjectiveFunction) (cs : List PolyConstraint)
    (ts ts' : List VarTransform) :
    FreshFor objs cs (ts ++ ts')
      ↔ FreshFor objs cs ts' ∧
        FreshFor (transformObjectives ts' objs) (transformConstraints ts' cs) ts

theorem boundsHold_append (ts ts' : List VarTransform) (y : Assignment) :
    BoundsHold (ts ++ ts') y ↔ BoundsHold ts y ∧ BoundsHold ts' (decode ts y)

@[simp] theorem isMax_foldr_applyTransformToObjective (ts : List VarTransform)
    (obj : ObjectiveFunction) : isMax (ts.foldr applyTransformToObjective obj) = isMax obj
```

`transformObjectives_cons` and `transformConstraints_cons` are **not** `simp`:
`simp` would fuse the two maps (`List.map_map`) before `mentions_cons` can
match.

**The two list theorems.**

```lean
theorem holds_transformConstraints (objs : List ObjectiveFunction) (cs : List PolyConstraint)
    (ts : List VarTransform) (hfresh : FreshFor objs cs ts) (y : Assignment) :
    (∀ c ∈ transformConstraints ts cs, c.Holds y)
      ↔ BoundsHold ts y ∧ ∀ c ∈ cs, c.Holds (decode ts y)

theorem value_decode (objs : List ObjectiveFunction) (cs : List PolyConstraint)
    (ts : List VarTransform) (hfresh : FreshFor objs cs ts) (obj : ObjectiveFunction)
    (hobj : obj ∈ objs) (y : Assignment) :
    obj.value (decode ts y)
      = (ts.foldr applyTransformToObjective obj).value y + obj.value (decode ts (fun _ => 0))
```

### 5. The transforms of one variable (`Proofs/Preprocess.lean`)

```lean
theorem block_getTransform (nf v : Var) (d : VarDomain) :
    Block nf v d (getTransform nf v d).1 (getTransform nf v d).2
```

Then, with
`variable {nf v : Var} {d : VarDomain} {T : List VarTransform} {off : Nat}`,
ten facts about a block, each by `cases h` (seven shapes):

```lean
theorem Block.decode_of_ne (h : Block nf v d T off) (y : Assignment) {w : Var} (hw : w ≠ v) :
    decode T y w = y w

theorem Block.mentions_iff (h : Block nf v d T off) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) {w : Var} (hw : w ≠ v) (hlt : w < nf) :
    Mentions (transformObjectives T objs) (transformConstraints T cs) w ↔ Mentions objs cs w

theorem Block.mentions_lt (h : Block nf v d T off) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (hlt : ∀ w, Mentions objs cs w → w < nf) (hv : v < nf) {w : Var}
    (hw : Mentions (transformObjectives T objs) (transformConstraints T cs) w) : w < nf + off

theorem Block.lowerBound_of_mentions (h : Block nf v d T off) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (hv : v < nf)
    (hm : Mentions (transformObjectives T objs) (transformConstraints T cs) v) :
    d.lowerBound = some 0

theorem Block.freshFor (h : Block nf v d T off) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (hlt : ∀ w, Mentions objs cs w → w < nf) (hv : v < nf) :
    FreshFor objs cs T

theorem Block.contains_decode (h : Block nf v d T off) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (hv : Mentions objs cs v) (y : Assignment)
    (hb : BoundsHold T y)
    (hnn : ∀ w, Mentions (transformObjectives T objs) (transformConstraints T cs) w →
      (w = v ∨ nf ≤ w) → 0 ≤ y w) :
    d.Contains (decode T y v)

theorem Block.encode_of_not_fresh (h : Block nf v d T off) (x : Assignment) {w : Var}
    (hw : w < nf ∨ nf + off ≤ w) : encode T x w = x w

theorem Block.encode_nonneg (h : Block nf v d T off) (x : Assignment) (hx : d.Contains (x v))
    {w : Var} (h1 : nf ≤ w) (h2 : w < nf + off) : 0 ≤ encode T x w

theorem Block.decode_of_encode (h : Block nf v d T off) (x : Assignment) (hx : d.Contains (x v))
    (hv : v < nf) (y : Assignment) (hyv : y v = x v)
    (hy : ∀ w, nf ≤ w → w < nf + off → y w = encode T x w) :
    decode T y = y ∧ BoundsHold T y

theorem Block.assignmentOf_unapply (h : Block nf v d T off) (m : VarLitMap)
    (a : Assignment) (hma : ∀ u, u < nf + off → assignmentOf m u = a u) {u : Var} (hu : u < nf) :
    assignmentOf (unapplyTransformsToVarMap T m) u = decode T a u
```

`Block.contains_decode` is where the domain is won: the lower bound from
`0 ≤ y` at the variable that carries the value (`v` itself, or the fresh
variable of a `shift`), the upper bound from `BoundsHold`. Also `encode_nil`,
`encode_cons` (`@[simp]`, `rfl`).

### 6. The fold of `preprocess` (`Proofs/Preprocess.lean`)

The composition invariant. `vs` are the variables handled so far, `ts` their
transforms, `nf` the next fresh id, `b0` the first one.

```lean
structure GenInv (dm : TreeMap Var VarDomain) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (b0 : Var) (vs : List Var) (ts : List VarTransform) (nf : Var) :
    Prop where
  /-- Fresh ids only go up. -/
  le : b0 ≤ nf
  /-- Every variable of the transformed problem is below the next fresh id. -/
  mentions_lt : ∀ w, Mentions (transformObjectives ts objs) (transformConstraints ts cs) w → w < nf
  /-- A variable that has not been handled yet is mentioned as before. -/
  mentions_iff : ∀ w, w ∉ vs → w < b0 →
    (Mentions (transformObjectives ts objs) (transformConstraints ts cs) w ↔ Mentions objs cs w)
  /-- A handled variable that is still mentioned was not substituted: its lower
  bound is 0. -/
  lowerBound_of_mentions : ∀ v ∈ vs,
    Mentions (transformObjectives ts objs) (transformConstraints ts cs) v →
    (dm.getD v unbounded).lowerBound = some 0
  /-- Each transform's new variables are new to the problem it is applied to. -/
  fresh : FreshFor objs cs ts
  /-- Decoding changes the handled variables only. -/
  decode_of_not_mem : ∀ (y : Assignment) (w : Var), w ∉ vs → decode ts y w = y w
  /-- Decoding lands in the domain of every handled variable. -/
  contains : ∀ y : Assignment, BoundsHold ts y →
    (∀ w, Mentions (transformObjectives ts objs) (transformConstraints ts cs) w →
      (w ∈ vs ∨ b0 ≤ w) → 0 ≤ y w) →
    ∀ v ∈ vs, (dm.getD v unbounded).Contains (decode ts y v)
  /-- Every assignment that respects the domains of the handled variables is
  the decoding of a suitable assignment of the transformed problem. -/
  exists_decode_eq : ∀ x : Assignment, (∀ v ∈ vs, (dm.getD v unbounded).Contains (x v)) →
    ∃ y : Assignment, BoundsHold ts y ∧
      (∀ w, Mentions (transformObjectives ts objs) (transformConstraints ts cs) w →
        (w ∈ vs ∨ b0 ≤ w) → 0 ≤ y w) ∧
      (∀ w, w < b0 → decode ts y w = x w) ∧
      (∀ w, w < b0 ∨ nf ≤ w → y w = x w)
  /-- On the original ids, unapplying the transforms to a result map is decoding. -/
  unapply : ∀ (m : VarLitMap) (a : Assignment), (∀ u, u < nf → assignmentOf m u = a u) →
    ∀ w, w < b0 → assignmentOf (unapplyTransformsToVarMap ts m) w = decode ts a w
```

The non-negativity hypothesis of `contains` and `exists_decode_eq` is
restricted to `w ∈ vs ∨ b0 ≤ w` on purpose: an original variable that has not
been handled yet is still free in the intermediate problem and may be negative.
For the whole list the restriction is no restriction.

```lean
theorem unapplyTransformsToVarMap_append (ts ts' : List VarTransform) (m : VarLitMap) :
    unapplyTransformsToVarMap (ts ++ ts') m
      = unapplyTransformsToVarMap ts' (unapplyTransformsToVarMap ts m)

theorem genInv_nil (dm : TreeMap Var VarDomain) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (b0 : Var) (hb0 : ∀ w, Mentions objs cs w → w < b0) :
    GenInv dm objs cs b0 [] [] b0

theorem GenInv.step {dm : TreeMap Var VarDomain} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {b0 : Var} {vs : List Var} {ts : List VarTransform} {nf : Var}
    (inv : GenInv dm objs cs b0 vs ts nf) (hb0 : ∀ w, Mentions objs cs w → w < b0)
    (hvs : ∀ u ∈ vs, Mentions objs cs u) {v : Var} (hv : Mentions objs cs v) (hnot : v ∉ vs)
    {T : List VarTransform} {off : Nat} (hT : Block nf v (dm.getD v unbounded) T off) :
    GenInv dm objs cs b0 (v :: vs) (T ++ ts) (nf + off)

theorem foldr_generateTransform_cons (dm : TreeMap Var VarDomain) (b0 v : Var) (vs : List Var) :
    (v :: vs).foldr (generateTransform dm) ([], b0)
      = ((getTransform (vs.foldr (generateTransform dm) ([], b0)).2 v (dm.getD v unbounded)).1
            ++ (vs.foldr (generateTransform dm) ([], b0)).1,
          (vs.foldr (generateTransform dm) ([], b0)).2
            + (getTransform (vs.foldr (generateTransform dm) ([], b0)).2 v
                (dm.getD v unbounded)).2)

theorem genInv_foldr (dm : TreeMap Var VarDomain) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (b0 : Var) (hb0 : ∀ w, Mentions objs cs w → w < b0)
    (vs : List Var) (hnodup : vs.Nodup) (hvs : ∀ u ∈ vs, Mentions objs cs u) :
    GenInv dm objs cs b0 vs (vs.foldr (generateTransform dm) ([], b0)).1
      (vs.foldr (generateTransform dm) ([], b0)).2

theorem preprocess_eq {allVars : TreeSet Var} {objs : List ObjectiveFunction} {dm : VarDomainMap}
    {cs : List PolyConstraint} {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint}
    {ts : List VarTransform} (h : preprocess allVars objs dm cs = (tObjs, tCs, ts)) :
    tObjs = transformObjectives ts objs ∧ tCs = transformConstraints ts cs ∧
      ts = (allVars.toList.foldr (generateTransform dm.unVarDomainMap)
        ([], allVars.max?.getD 0 + 1)).1

theorem genInv_preprocess (dm : VarDomainMap) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint}
    {ts : List VarTransform}
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts)) :
    tObjs = transformObjectives ts objs ∧ tCs = transformConstraints ts cs ∧
      ∃ nf, GenInv dm.unVarDomainMap objs cs ((collectAllVars objs cs).max?.getD 0 + 1)
        (collectAllVars objs cs).toList ts nf
```

### 7. The main theorems (`Proofs/Preprocess.lean`)

```lean
/-- **Decode.** A feasible point of the transformed problem decodes to a
feasible point of the caller's problem. -/
theorem feasible_decode (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {y : Assignment} (hy : FeasibleNonneg tObjs tCs y) : Feasible dm objs cs (decode ts y)

/-- **The objectives.** An original objective at the decoded point is the
transformed objective at the point, plus a constant: the original objective at
the decoded origin. -/
theorem value_decode_preprocess
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj : ObjectiveFunction} (hobj : obj ∈ objs) (y : Assignment) :
    obj.value (decode ts y)
      = (ts.foldr applyTransformToObjective obj).value y + obj.value (decode ts (fun _ => 0))

/-- **Encode.** Every feasible point of the caller's problem is, on the
mentioned variables, the decoding of a feasible point of the transformed
problem. -/
theorem exists_feasibleNonneg_decode_eq
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {x : Assignment} (hx : Feasible dm objs cs x) :
    ∃ y, FeasibleNonneg tObjs tCs y ∧ ∀ var, Mentions objs cs var → decode ts y var = x var

/-- **The map level.** On every mentioned variable, the map
`unapplyTransformsToVarMap` computes stands for the decoded assignment. -/
theorem assignmentOf_unapplyTransformsToVarMap
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    (m : VarLitMap) {var : Var} (hvar : Mentions objs cs var) :
    assignmentOf (unapplyTransformsToVarMap ts m) var = decode ts (assignmentOf m) var

/-- **Freshness.** A variable of the transformed problem is a variable of the
caller's problem or an id above all of them. -/
theorem mentions_of_mentions_preprocess
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {w : Var} (hw : Mentions tObjs tCs w) :
    Mentions objs cs w ∨ (collectAllVars objs cs).max?.getD 0 < w

/-- **Not replaced.** A variable of the caller's problem that the transformed
problem still mentions was not substituted: its lower bound is 0. -/
theorem lowerBound_of_mentions_preprocess
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {w : Var} (hw : Mentions tObjs tCs w) (hw' : Mentions objs cs w) :
    (dm.domainOf w).lowerBound = some 0
```

"Encode" gives the equality of objective values through
`value_congr_of_mentions` and `value_decode_preprocess`; it is not restated.

`assignmentOf_unapplyTransformsToVarMap` holds for **every** map `m`, including
one with junk keys (the objective variable). The assembly needs no separate
argument about those.

### 8. `postprocess` and the transport of the answers (`Proofs/Preprocess.lean`)

```lean
/-- The pairs `twoPhaseSimplex` optimises: an objective and its transform. -/
theorem of_mem_zip_preprocess
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj tObj : ObjectiveFunction} (hpair : (obj, tObj) ∈ objs.zip tObjs) :
    obj ∈ objs ∧ tObj = ts.foldr applyTransformToObjective obj

/-- **Infeasible.** -/
theorem not_feasible_of_preprocess
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    (hno : ∀ y, ¬ FeasibleNonneg tObjs tCs y) (x : Assignment) : ¬ Feasible dm objs cs x

/-- **Optimal.** -/
theorem isOptimal_decode
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj tObj : ObjectiveFunction} (hpair : (obj, tObj) ∈ objs.zip tObjs) {y : Assignment}
    (hy : IsOptimalNonneg tObjs tCs tObj y) : IsOptimal dm objs cs obj (decode ts y)

/-- **Unbounded.** -/
theorem isUnbounded_of_preprocess
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj tObj : ObjectiveFunction} (hpair : (obj, tObj) ∈ objs.zip tObjs)
    (hu : IsUnboundedNonneg tObjs tCs tObj) : IsUnbounded dm objs cs obj

/-- **`postprocess`, optimal.** What `twoPhaseSimplex` reports for an optimal
point of the transformed problem is optimal for the caller's problem, and its
keys are mentioned variables. -/
theorem postprocess_optimal
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj tObj : ObjectiveFunction} (hpair : (obj, tObj) ∈ objs.zip tObjs) {m : VarLitMap}
    (hm : IsOptimalNonneg tObjs tCs tObj (assignmentOf m)) :
    ∃ m', postprocess (collectAllVars objs cs) ts (.optimal m) = .optimal m' ∧
      IsOptimal dm objs cs obj (assignmentOf m') ∧ ∀ var ∈ m', Mentions objs cs var

/-- **`postprocess`, unbounded.** -/
theorem postprocess_unbounded (vars : TreeSet Var) (ts : List VarTransform) :
    postprocess vars ts .unbounded = .unbounded
```

`feasible_decode` is `Sound.feasible`; `not_feasible_of_preprocess` is
`Sound.infeasible`; `postprocess_optimal` is `Sound.optimal` and `Sound.keys`;
`isUnbounded_of_preprocess` is `Sound.unbounded`. Maximise and minimise are not
told apart here: the transforms keep the direction
(`isMax_foldr_applyTransformToObjective`), and the constant is the same on both
sides of a comparison.

### 9. Optional: the problem that needs no transform

Not proved in scratch; do it only if it is short. If
`∀ var, Mentions objs cs var → dm.domainOf var = nonNegative`, then
`preprocess (collectAllVars objs cs) objs dm cs = (objs, cs, [])`. With
`feasible_iff_feasibleNonneg` this says the non-negative problem is a fixed
point of the transforms. It needs `objs.map (fun obj => obj) = objs`, which
holds, and an induction showing the fold generates nothing. If the equation of
objective lists turns out not to be provable as `=`, state it for the
transforms only (`… .2.2 = []`) and say so.

## The route

1. **One transform.** Compute the value of the rewritten map
   (`evalLinear_shiftVarInMap`, `evalLinear_splitVarInMap`, the library's
   `evalLinear_erase`) and compare with `evalLinear_update` at the decoded
   assignment. `holds_iff_of_sub_eq` turns an equation between `lhs - rhs` into
   an equivalence of `Holds`, for all three relations at once.
2. **A list.** Induction on the list; `FreshFor` hands each step its `Fresh`.
   For the objective the induction hypothesis is used twice, at `t.decode y`
   and at `t.decode (fun _ => 0)`.
3. **A block.** `cases h` on the seven shapes, then `mentions_cons` and the
   definitions. A block has at most two transforms.
4. **The fold.** `GenInv.step` is one `refine` with nine fields. The
   interesting one is `exists_decode_eq`: encode the block into `x` *first*
   (`x' := encode T x` changes only the block's fresh ids), take the
   hypothesis's `y` for `x'`, and observe `decode T y = y`
   (`Block.decode_of_encode`). No congruence lemma for `decode` is needed.
   `unapply` is stated with an arbitrary assignment `a` that agrees with the
   map below `nf`, which is what lets the induction pass through a block.
5. **`preprocess`.** `preprocess_eq` is `rfl` plus `cases`; the list of
   variables is `(collectAllVars objs cs).toList`, without duplicates, and
   `b0` is `max? + 1`.
6. **Transport.** `isOptimal_decode`: decode the optimum, encode the competitor,
   compare through the constant. `postprocess_optimal`: `isOptimal_congr` along
   `assignmentOf_restrictKeys` and `assignmentOf_unapplyTransformsToVarMap`;
   the keys are immediate from `mem_restrictKeys`.

## How the edge cases behave

Evaluated in `scratch/EdgeCases.lean` (output in `EdgeCases.out`); each row
names the case of the proof that covers it.

| Case | What `preprocess` does | In the proof |
|---|---|---|
| No domain entry | `generateTransform` reads `getD var unbounded`, the same as `domainOf`; `split var nf (nf+1)` | `Block.split`; `Contains` is trivial; encode takes the positive and negative part |
| Key with coefficient 0 | it is a key, hence mentioned, hence in `collectAllVars`, hence transformed like any other; a `shift` leaves the fresh key with coefficient 0 and moves `0 * shiftBy` | no special case: mentions are by key, values by `coeff`. The domain is still enforced, by the bound row (coefficient 1) and `0 ≤ y` at the fresh key |
| Empty domain, mentioned variable | the usual transforms; the row becomes `fresh ≤ u - l < 0` (or `var ≤ u < 0` when `l = 0`) | no special case: the transformed problem has no `FeasibleNonneg` point, and `feasible_decode` would give a point in an empty domain |
| Empty domain, unmentioned variable | nothing: the fold runs over `collectAllVars` only | as in `Feasible`, which ignores it |
| Coincident bounds | `fix var l`, tested before `l = 0`; no fresh id; the variable is erased from objectives and constraints | `Block.fix`; decode sets `var := l`; for encode, `Contains` forces `x var = l` |
| Lower bound 0 | no substitution; with an upper bound, only the row | `Block.none`, `Block.upper`; `0 ≤ y var` because `var` is still mentioned |
| A domain entry on an id that becomes fresh | ignored | fresh ids are never looked up in the domain map |

**Can `Sound` fail because of the transforms?** No. Item 8 holds for every
input, and Part 6 of the scratch file derives `Sound (solve fuel)` from it and
from phase theorems of the shape `PhaseSpec`. What is left is the phases'.

## Hypotheses

- The theorems of items 7 and 8 are about
  `preprocess (collectAllVars objs cs) …`, the only call there is. For another
  set of variables they are false: with an extra, unmentioned variable whose
  domain is `[0, -1]` the transformed problem gets the row `x ≤ -1` and is
  infeasible while the caller's is not; with a mentioned variable missing, a
  fresh id can collide with it (`EdgeCases.lean`, last section).
- `Fresh` is needed by the value lemmas: a `shift` onto an existing key
  overwrites its coefficient, and a `split` with `posVar = negVar` keeps one
  term (same section). No counterexample *theorem* is asked for.
- `GenInv.step` needs `v ∉ vs` (each variable has one block) and that the
  handled variables are mentioned (otherwise the fresh variable of a `shift`
  is not mentioned, and nothing makes it non-negative).

Statements may be adjusted in form but not weakened; every adjustment is listed
in the report. If a statement is false as written, fix it and give the
counterexample.

## Rules

As on the other proof branches (`docs/process/proof-linear-expr/plan.md`,
"Rules" and Revision 2 items 5 and 6; `docs/process/proof-pivot/plan.md`):

- Lean 4.36.0, core and `Std` only; no Mathlib without the orchestrator's
  decision.
- No `sorry`, `axiom`, `native_decide`, `unsafe`, `partial`. `#print axioms` of
  every theorem shows at most `propext`, `Classical.choice`, `Quot.sound`.
- No warnings. `set_option autoImplicit false` in the three new files.
- A doc comment on every definition and theorem, saying what it is for; a
  module doc per file in the style of `Proofs/Dict.lean` (definitions, design
  decisions, contents, conventions).
- `simp only [...]` and named lemmas, no bare `simp`. `Rat` arithmetic by
  `grind` or a named `Rat.*` lemma.
- General lemmas go into the library files, in the matching section and style
  (item 1). A further missing lemma about `coeff`, `evalLinear`, a stand-in or
  a spec predicate is added there too and listed in the report.
- Proofs about expressions go through `Proofs/LinearExpr.lean` and
  `Proofs/MapLemmas.lean`: no unfolding of `evalLinear`.

Three things the scratch work ran into:

- **`omega` and `Var`.** `omega` does not see through `Var := Nat`: a goal such
  as `w ≠ nf + 1` with `w nf : Var` gives "No usable constraints found". Use
  `grind`, or `unfold Var at *` first (`scratch/Probe.lean`).
- **Names.** Inside `namespace GenInv` (a theorem named `GenInv.step`) a field
  called `encode` would shadow the function `encode`; hence
  `exists_decode_eq`.
- **`VarTransform.decode` and `evalLinear_update`.** After
  `simp only [VarTransform.decode]` the decoded assignment is literally
  `fun var => if var = v then a else y var`, the shape `evalLinear_update`
  takes.

## Out of scope

The phases: `findFeasibleSolutionReserving`, `optimizeFeasibleSystem`, slack
and artificial ids, the reserved set. The final assembly into `Sound`
(`twoPhaseSimplex_eq_ok`, `optimizeOne_eq_ok` and `sound_of_phaseSpec` of the
scratch file belong there). `applyTransforms` and `applyTransform`, which are
kept for tests. Termination.

## Verification

`nix develop -c lake build` and `nix develop -c lake build Test` from a clean
build directory, no errors or warnings; whole-word grep for the banned words in
`Linear/`; `#print axioms` for every new theorem kept in
`docs/process/proof-transforms/axioms.out`.

## Report

`docs/process/proof-transforms/report.md`: every definition and theorem with
its final statement; deviations from this plan and why; lemmas added to the
library beyond item 1; whether item 9 was done; what was hard; build results.
No git writes.

## Evidence

All in `docs/process/proof-transforms/scratch/`; run from the worktree root
with `nix develop -c lake env lean <file>`.

| File | Contents | Result |
|---|---|---|
| `Transforms.lean` | Parts 0 to 5: every definition and theorem of this plan. Part 6: the consumer check | no errors, no warnings; `Transforms.out` has 12 `#print axioms` lines, all standard |
| `EdgeCases.lean` | 26 problems through `twoPhaseSimplex`, with the transforms, the transformed problem, the answer and a feasibility check of each reported point; four calls that show why the hypotheses are there | `EdgeCases.out`; every answer is right |
| `Fuzz.lean` | 30000 random small problems with domains: reported points feasible; the interface assumed of the phases; agreement with a hand encoding that uses no transform. Three controls | `Fuzz.out`: no failure; the controls fail 829, 517 and 407 times in 3000 |
| `Probe.lean` | `omega` and `Var`; `preprocess` unfolds by `rfl` | no output |

---

# Revision 2: changes agreed in plan review round 1

Every point of `plan-review-round1.md` is accepted as proposed; its exact
statements are deliverables. **Where this section and the text above differ,
this section wins.** The branch now sits on `proof/simplify-system` (which
contains `proof/simplex-pivot`).

1. **Interface (review point 1).** `FeasibleNonneg`, `IsOptimalNonneg`,
   `IsUnboundedNonneg` are kept as defined. `Proofs/Nonneg.lean` gains the four
   bridge lemmas: `FeasibleNonneg.exists_nonneg`,
   `feasibleNonneg_of_nonneg_of_ne`, `isOptimalNonneg_of_forall_nonneg`,
   `isUnboundedNonneg_of_forall_exists_nonneg`.
2. **What the phases prove (point 2).** The phases state their results with
   "non-negative at every variable"; the assembly reaches the three interface
   definitions with the lemmas of item 1. Correct the "Intention" and the
   first design decision accordingly (the implementor writes this into the
   module docs; the plan text above is superseded). `PhaseSpec`, `PhaseShape`
   and Part 6 are **not** part of this branch: they go to the assembly branch.
3. **Against `Sound` (point 3).** Add `length_of_preprocess` and
   `postprocess_eq_optimal` (equation as a hypothesis), next to
   `postprocess_optimal`.
4. **Shared files (point 5).**
   a. `mem_collectAllVars` moves to `Proofs/Nonneg.lean`, which imports
      `Solver/TwoPhase` and `LinearExpr`.
   b. `lt_max?_getD_succ` is replaced by `le_max?_getD`; call sites use
      `Nat.lt_succ_of_le`.
   c. `MapLemmas.lean`: `le_max?_getD` and `nodup_toList_treeSet` in one new
      section "Sets of variables: `max?` and `toList`" after "`keysSet` and
      `unions`", one bullet in "Contents". `mem_zip_map` stays in
      `Proofs/Preprocess.lean`.
   d. `LinearExpr.lean`: only `holds_iff_of_sub_eq`, `holds_congr`,
      `noWorse_iff`, `beats_iff`, in a new last section with one "Contents"
      bullet. `value_congr_of_mentions`, `feasible_congr`, `isOptimal_congr`
      go in `Proofs/Nonneg.lean`.
5. **`Block` (point 6).** Its doc comment says a domain can have more than one
   shape and `block_getTransform` gives the one the code picks.
6. **Open questions (point 8).** No exact "iff" for mentioned ids; no
   counterexample theorems; item 9 is skipped.

Sources for the implementor: `scratch/Transforms.lean` Parts 0 to 5 (the
planner's proofs) and `review-scratch/TransformsPlus.lean` Part 7 and
`review-scratch/Bridge.lean` (the reviewer's proofs of the additions).
