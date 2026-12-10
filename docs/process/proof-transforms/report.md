# Report: `proof/transforms` implementation

Everything in the plan (with Revision 2) and in `plan-review-round1.md` is
proved in the library. No statement was weakened and none was false as
written. The verification passes.

| | |
|---|---|
| New file | `Linear/Simplex/Proofs/Nonneg.lean`: 287 lines, 3 definitions, 14 theorems |
| New file | `Linear/Simplex/Proofs/Transforms.lean`: 746 lines, 8 definitions, 46 theorems |
| New file | `Linear/Simplex/Proofs/Preprocess.lean`: 942 lines, 4 definitions (`VarTransform.encode`, `encode`, `Block`, `GenInv`), 35 theorems |
| Edited | `Linear/Simplex/Proofs/MapLemmas.lean`: new section "Sets of variables: `max?` and `toList`" after "`keysSet` and `unions`" (2 theorems), one "Contents" bullet; 30 lines added |
| Edited | `Linear/Simplex/Proofs/LinearExpr.lean`: new last section "Constraints and objectives" (4 theorems), one "Contents" bullet; 48 lines added |
| Edited | `Linear.lean`: three import lines |
| Not edited | every other tracked file; `scratch/`, `review-scratch/`; no git writes |
| Base | `97e9b3a` |

Four things to know before reading on:

- **Binders differ from the written statements in 14 theorems** (13 of the
  plan, 1 of the review). The brief asks for implicit arguments where a
  hypothesis determines them. No hypothesis or conclusion changed. The list
  is under "Deviations", item 1.
  `impl-check/Statements.lean` restates all 101 theorem statements with the
  plan's and the review's binders and closes each with the library theorem.
- **I added two check files under `docs/process/proof-transforms/impl-check/`**
  (`Axioms.lean`, `Statements.lean`), as the earlier proof branches did. They
  are outside the files the brief names. Nothing in the build depends on
  them. `axioms.out` is the output of the first.
- **`plan-review-round2.md` appeared while I was working** (verdict: agree).
  Its one note, the argument order of `feasibleNonneg_of_nonneg_of_ne`, is
  met: the library has the review's order, `hz hcs h0`.
- **I did not rerun the planner's and reviewer's test files** (`EdgeCases`,
  `Fuzz`, `Fuzz2`, `Inputs`). They run the solver, which this branch does not
  change.

## Verification

Run from the worktree root, in this order, after the last edit to any file
under `Linear/`.

| Step | Result |
|---|---|
| `rm -rf .lake/build`, then `nix develop -c lake build` | exit 0, 42 jobs, no errors, no warnings |
| `nix develop -c lake build Test` | exit 0, 18 jobs, no errors, no warnings |
| whole-word grep for `sorry`, `axiom`, `native_decide`, `unsafe`, `partial` in `Linear/` and `Linear.lean` | no hits |
| bare `simp`, `simpa`, `decide`, `omega` in the three new files and the two new sections | none |
| `#print axioms`, `axioms.out` | 116 named declarations (15 definitions, 101 theorems): 112 `[propext, Classical.choice, Quot.sound]`, 2 `[propext, Quot.sound]` (`Block`, `block_getTransform`), 2 `[propext]` (`VarTransform.BoundHolds`, `mem_zip_map`) |
| completeness check at the end of `axioms.out` | every declaration Lean recorded for the five modules, auxiliary ones included: "Nonneg: checked 19 theorems and 6 other declarations", "Transforms: 114 and 26", "Preprocess: 106 and 23", "MapLemmas: 115 and 12", "LinearExpr: 157 and 3", "all depend on at most propext, Classical.choice, Quot.sound" |
| `impl-check/Statements.lean` | exit 0, no output |
| the 15 definitions against `scratch/Transforms.lean` | identical text, doc comments aside (script comparison) |

The only `warning` line in either build log is nix's "Git tree is dirty".

To rerun the two checks:

    nix develop -c lake env lean docs/process/proof-transforms/impl-check/Axioms.lean \
      > docs/process/proof-transforms/axioms.out 2>/dev/null
    nix develop -c lake env lean docs/process/proof-transforms/impl-check/Statements.lean

`Statements.lean` is generated from `scratch/Transforms.lean` Parts 0 to 5
and `review-scratch/TransformsPlus.lean` Part 7, each theorem cut at its
`:=`, so the restated statements are the planner's and the reviewer's own
text. Each is closed by `apply <library theorem> <;> assumption`. Left out:
`lt_max?_getD_succ` (replaced by `le_max?_getD`, restated as the review
writes it) and `PhaseShape`, `phaseSpec_of_phaseShape`, `sound_of_phaseShape`
(assembly branch).

## Where things are

Revision 2 item 4 is followed:

| Item | Place |
|---|---|
| `le_max?_getD`, `nodup_toList_treeSet` | `MapLemmas.lean`, the new section |
| `holds_iff_of_sub_eq`, `holds_congr`, `noWorse_iff`, `beats_iff` | `LinearExpr.lean`, the new last section |
| the three definitions, `mem_collectAllVars`, `value_congr_of_mentions`, `feasible_congr`, `isOptimal_congr`, `FeasibleNonneg.congr`, the three "iff" lemmas, the bridge | `Nonneg.lean`, which imports `Solver/TwoPhase` and `LinearExpr` |
| `decode` and the six auxiliary definitions, one transform, a list of transforms | `Transforms.lean`, which imports `Solver/TwoPhase` and `LinearExpr` (not `Nonneg`) |
| `encode`, `Block`, `GenInv`, the fold, the main theorems, `mem_zip_map`, the transport, `length_of_preprocess`, `postprocess_eq_optimal` | `Preprocess.lean`, which imports `Nonneg` and `Transforms` |

Not ported, as the brief says: Part 6, `PhaseSpec`, `PhaseShape`.

The plan's "Intention" and first design decision are corrected in the module
doc of `Nonneg.lean` (Revision 2 item 2): the phases state their results with
"non-negative at every variable", and the last section of that file carries
one form to the other. `Block`'s doc comment has the sentence of item 5.

## Deviations from the plan

No statement was weakened. Every difference is one of form.

**1. Implicit arguments.** The plan's text has these arguments explicit; in
the library the hypothesis named determines them, so they are implicit. Where
the order of the remaining arguments changed, it is shown.

| Theorem | Now implicit | Determined by | Explicit arguments |
|---|---|---|---|
| `le_max?_getD` | `s` | `hw` | `hw` |
| `holds_iff_of_sub_eq` | `c c' x y` | `h` | `hkind h` |
| `holds_applyTransformToConstraints` | `t objs cs` | `hfresh` | `hfresh y` (was `t objs cs y hfresh`) |
| `value_decode_one` | `t objs cs obj` | `hobj`, `hfresh` | `hobj hfresh y` |
| `holds_transformConstraints` | `objs cs ts` | `hfresh` | `hfresh y` |
| `value_decode` | `objs cs ts obj` | `hfresh`, `hobj` | `hfresh hobj y` |
| `Block.mentions_lt` | `objs cs` | `hlt` | `h hlt hv hw` |
| `Block.lowerBound_of_mentions` | `objs cs` | `hm` | `h hv hm` |
| `Block.freshFor` | `objs cs` | `hlt` | `h hlt hv` |
| `Block.contains_decode` | `objs cs y` | `hv`, `hb` | `h hv hb hnn` |
| `genInv_nil` | `objs cs b0` | `hb0` | `dm hb0` |
| `genInv_foldr` | `objs cs b0 vs` | `hb0`, `hnodup` | `dm hb0 hnodup hvs` |
| `genInv_preprocess` | `dm objs cs` | `h` | `h` |
| `mem_zip_map` | `f l` | `h` | `h` |

`le_max?_getD` is the review's statement; the other 13 are the plan's.

Kept explicit although a hypothesis mentions them, on purpose:

- the lemmas about a map or one constraint (`evalLinear_shiftVarInMap`,
  `evalLinear_splitVarInMap`, `holds_applyShiftToConstraint`,
  `holds_applySplitToConstraint`): they are rewritten with, like the edit
  lemmas of `LinearExpr.lean` (`evalLinear_insert_of_not_mem`), which take
  everything explicitly;
- `holds_congr` and `mentions_map_subst`: their hypotheses are functions that
  a caller writes after the arguments, as in `evalLinear_congr_of_mem`;
- `x` in `Block.encode_nonneg` and `Block.decode_of_encode`: it occurs in the
  hypothesis only applied (`x v`).

The three call sites of the old `lt_max?_getD_succ` read
`Nat.lt_succ_of_le (le_max?_getD h)`, as Revision 2 item 4b says.

**2. Proofs that are not the scratch proof with `simp only`.** Statements
unchanged.

- `of_mem_zip_preprocess` uses `preprocess_eq`, not `genInv_preprocess`: it
  needs only the shape of the objectives.
- `isUnbounded_of_preprocess` splits on the `if` of `beats_iff` once, where
  the scratch had two copies of the proof under `by_cases`.
- `Block.encode_nonneg` closes the three blocks without a fresh id by
  `absurd h2 (Nat.not_lt.mpr h1)` and no longer rewrites `at *`.
- `genInv_nil` gives its fields as terms.
- `Block.lowerBound_of_mentions` ends in `assumption` in all seven cases, with
  `v ≠ nf` and `v ≠ nf + 1` as `simp` arguments.
- `holds_iff_of_sub_eq` closes the six cases with different relations by
  `cases hkind`.
- facts about ids are by named `Nat.*` lemmas where the scratch used `grind`
  (`Nat.ne_of_lt`, `Nat.lt_succ_of_lt`, `Nat.lt_add_of_pos_right`, …).

**3. Attributes.** As the plan: the eight stand-in lemmas, `decode_nil`,
`decode_cons`, `transformConstraints_nil`, `transformObjectives_nil`,
`isMax_applyTransformToObjective`, `isMax_foldr_applyTransformToObjective`,
`encode_nil`, `encode_cons` are `@[simp]`; nothing else is.

## Automation used

- `simp only [...]` and `simpa only [...]` with an explicit list throughout.
  In the `Block` lemmas that go `cases h <;> simp only [...]`, the list is the
  union of what the seven cases need; the unused-argument linter accepts it
  because each entry is used in some case. The linter flagged three entries
  on the first compile (one in such a union, two elsewhere); they are
  removed.
- `dsimp only` with no list, 7 times in `Transforms.lean`: it reduces the
  `match` on `e[v]?` after `cases h : e[v]?`.
- `grind`, 15 times in `Transforms.lean` and 22 in `Preprocess.lean`, always
  as the last step after `simp only`, `rw` or `funext`. It closes `Rat`
  arithmetic (the value lemmas, `Block.contains_decode`, `isOptimal_decode`,
  `isUnbounded_of_preprocess`), a propositional goal
  about keys (`mem_shiftVarInMap`, `mem_splitVarInMap`,
  `mem_lhs_applyFixToConstraint`), and in the `Block` lemmas goals that mix
  an `if` on ids with ids compared through `<` (`Block.mentions_lt`,
  `Block.encode_of_not_fresh`, `Block.encode_nonneg`,
  `Block.decode_of_encode`, `Block.assignmentOf_unapply`). The plan allows
  `grind` for `Rat` and names it for `Var`. `Nonneg.lean` and the two library
  sections have one `grind`, in `holds_iff_of_sub_eq`.
- No `omega`, no `decide`.
- No proof unfolds `evalLinear`.

## Lemmas added to the library beyond item 1

None. The six library lemmas are item 1 as Revision 2 places them.

## Item 9

Not done: Revision 2 item 6 skips it.

## What was hard

Little. The scratch proofs carried over.

- The conversion from bare `simp` was mechanical: I ran the scratch file with
  every `simp` as `simp?` and took the lists from the output, one per case.
- `cases hkind` in `holds_iff_of_sub_eq` succeeds on the three cases with
  equal relations as well, leaving the goal. The proof uses
  `(cases hkind; done)` so that those fall through to the arithmetic.
- `transformObjectives [] objs` is `objs.map (fun obj => obj)`, not `objs` by
  `rfl`. So `genInv_nil` rewrites with `transformObjectives_nil` where it
  mentions the transformed problem.

## Not checked

- The planner's and reviewer's solver tests were not rerun (see the top).
- Nothing uses the new theorems yet. Whether the assembly applies them as
  easily as Part 6 did is checked only as far as `Statements.lean` goes: the
  plan's forms follow in one step.
- `holds_congr` is the name the phase-one scratch gives to
  `PolyConstraint.holds_congr` with implicit arguments. Here it is the plan's
  name with explicit `c x y`. Whichever branch lands second adapts.

## The definitions and theorems, with their final statements

All in `namespace Linear.Simplex`; `TreeMap`, `TreeSet` are `Std`'s. Doc
comments and proofs are left out; `variable` lines are shown where a section
has them. Generated from the source files.

### `Proofs/MapLemmas.lean`, section "Sets of variables: `max?` and `toList`"

```lean
theorem le_max?_getD {s : TreeSet Var} {w : Var} (hw : w ∈ s) : w ≤ s.max?.getD 0

theorem nodup_toList_treeSet (s : TreeSet Var) : s.toList.Nodup
```

### `Proofs/LinearExpr.lean`, section "Constraints and objectives"

```lean
theorem holds_iff_of_sub_eq {c c' : PolyConstraint} {x y : Assignment}
    (hkind : constraintKind c' = constraintKind c)
    (h : evalLinear c'.lhs y - c'.rhs = evalLinear c.lhs x - c.rhs) : c'.Holds y ↔ c.Holds x

theorem holds_congr (c : PolyConstraint) (x y : Assignment)
    (h : ∀ var, var ∈ c.lhs → x var = y var) : c.Holds x ↔ c.Holds y

theorem noWorse_iff (obj : ObjectiveFunction) (x y : Assignment) :
    obj.NoWorse x y
      ↔ if isMax obj then obj.value y ≤ obj.value x else obj.value x ≤ obj.value y

theorem beats_iff (obj : ObjectiveFunction) (y : Assignment) (bound : SimplexNum) :
    obj.Beats y bound ↔ if isMax obj then bound < obj.value y else obj.value y < bound
```

### `Proofs/Nonneg.lean`

**The definitions**

```lean
def FeasibleNonneg (objs : List ObjectiveFunction) (constraints : List PolyConstraint)
    (y : Assignment) : Prop :=
  (∀ c ∈ constraints, c.Holds y) ∧ ∀ var, Mentions objs constraints var → 0 ≤ y var

def IsOptimalNonneg (objs : List ObjectiveFunction) (constraints : List PolyConstraint)
    (obj : ObjectiveFunction) (y : Assignment) : Prop :=
  FeasibleNonneg objs constraints y ∧
    ∀ y', FeasibleNonneg objs constraints y' → obj.NoWorse y y'

def IsUnboundedNonneg (objs : List ObjectiveFunction) (constraints : List PolyConstraint)
    (obj : ObjectiveFunction) : Prop :=
  ∀ bound, ∃ y, FeasibleNonneg objs constraints y ∧ obj.Beats y bound
```

**`collectAllVars` and `Mentions`**

```lean
theorem mem_collectAllVars (objs : List ObjectiveFunction) (cs : List PolyConstraint) (v : Var) :
    v ∈ collectAllVars objs cs ↔ Mentions objs cs v
```

**A problem looks at an assignment on the mentioned variables only**

```lean
variable {dm : VarDomainMap} {objs : List ObjectiveFunction} {cs : List PolyConstraint}

theorem value_congr_of_mentions {x x' : Assignment}
    (hagree : ∀ var, Mentions objs cs var → x var = x' var) {obj : ObjectiveFunction}
    (hobj : obj ∈ objs) : obj.value x = obj.value x'

theorem feasible_congr {x x' : Assignment}
    (hagree : ∀ var, Mentions objs cs var → x var = x' var) (hx : Feasible dm objs cs x) :
    Feasible dm objs cs x'

theorem isOptimal_congr {x x' : Assignment}
    (hagree : ∀ var, Mentions objs cs var → x var = x' var) {obj : ObjectiveFunction}
    (hobj : obj ∈ objs) (hx : IsOptimal dm objs cs obj x) : IsOptimal dm objs cs obj x'

theorem FeasibleNonneg.congr {y y' : Assignment}
    (hagree : ∀ var, Mentions objs cs var → y var = y' var) (hy : FeasibleNonneg objs cs y) :
    FeasibleNonneg objs cs y'
```

**The three definitions against the specification**

```lean
variable {dm : VarDomainMap} {objs : List ObjectiveFunction} {cs : List PolyConstraint}

theorem feasible_iff_feasibleNonneg
    (h : ∀ var, Mentions objs cs var → dm.domainOf var = nonNegative) (y : Assignment) :
    Feasible dm objs cs y ↔ FeasibleNonneg objs cs y

theorem isOptimal_iff_isOptimalNonneg
    (h : ∀ var, Mentions objs cs var → dm.domainOf var = nonNegative) (obj : ObjectiveFunction)
    (y : Assignment) : IsOptimal dm objs cs obj y ↔ IsOptimalNonneg objs cs obj y

theorem isUnbounded_iff_isUnboundedNonneg
    (h : ∀ var, Mentions objs cs var → dm.domainOf var = nonNegative) (obj : ObjectiveFunction) :
    IsUnbounded dm objs cs obj ↔ IsUnboundedNonneg objs cs obj
```

**The bridge to "non-negative at every variable"**

```lean
variable {objs : List ObjectiveFunction} {cs : List PolyConstraint} {y : Assignment}

theorem feasibleNonneg_of_nonneg (hcs : ∀ c ∈ cs, c.Holds y) (h0 : ∀ var, 0 ≤ y var) :
    FeasibleNonneg objs cs y

theorem feasibleNonneg_of_nonneg_of_ne {z : Var} (hz : ¬ Mentions objs cs z)
    (hcs : ∀ c ∈ cs, c.Holds y) (h0 : ∀ var, var ≠ z → 0 ≤ y var) : FeasibleNonneg objs cs y

theorem FeasibleNonneg.of_objs (h : FeasibleNonneg objs cs y) : FeasibleNonneg [] cs y

theorem FeasibleNonneg.exists_nonneg (h : FeasibleNonneg objs cs y) :
    ∃ y', (∀ var, 0 ≤ y' var) ∧ (∀ c ∈ cs, c.Holds y') ∧
      ∀ var, Mentions objs cs var → y' var = y var

theorem isOptimalNonneg_of_forall_nonneg {obj : ObjectiveFunction} (hobj : obj ∈ objs)
    (hy : FeasibleNonneg objs cs y)
    (hbest : ∀ y' : Assignment, (∀ var, 0 ≤ y' var) → (∀ c ∈ cs, c.Holds y') → obj.NoWorse y y') :
    IsOptimalNonneg objs cs obj y

theorem isUnboundedNonneg_of_forall_exists_nonneg {obj : ObjectiveFunction}
    (h : ∀ bound, ∃ y : Assignment,
      (∀ var, 0 ≤ y var) ∧ (∀ c ∈ cs, c.Holds y) ∧ obj.Beats y bound) :
    IsUnboundedNonneg objs cs obj
```

### `Proofs/Transforms.lean`

**The definitions**

```lean
def VarTransform.decode : VarTransform → Assignment → Assignment
  | .addUpperBound _ _, y => y
  | .shift origVar shiftedVar shiftBy, y =>
    fun var => if var = origVar then y shiftedVar + shiftBy else y var
  | .split origVar posVar negVar, y =>
    fun var => if var = origVar then y posVar - y negVar else y var
  | .fix fixedVar value, y => fun var => if var = fixedVar then value else y var

def decode (transforms : List VarTransform) (y : Assignment) : Assignment :=
  transforms.foldl (fun acc transform => transform.decode acc) y

def transformObjectives (transforms : List VarTransform) (objs : List ObjectiveFunction) :
    List ObjectiveFunction :=
  objs.map (fun obj => transforms.foldr applyTransformToObjective obj)

def transformConstraints (transforms : List VarTransform) (constraints : List PolyConstraint) :
    List PolyConstraint :=
  transforms.foldr applyTransformToConstraints constraints

def VarTransform.Fresh (objs : List ObjectiveFunction) (constraints : List PolyConstraint) :
    VarTransform → Prop
  | .shift _ shiftedVar _ => ¬ Mentions objs constraints shiftedVar
  | .split _ posVar negVar =>
    posVar ≠ negVar ∧ ¬ Mentions objs constraints posVar ∧ ¬ Mentions objs constraints negVar
  | _ => True

def FreshFor (objs : List ObjectiveFunction) (constraints : List PolyConstraint) :
    List VarTransform → Prop
  | [] => True
  | t :: ts =>
    FreshFor objs constraints ts ∧
      t.Fresh (transformObjectives ts objs) (transformConstraints ts constraints)

def VarTransform.BoundHolds : VarTransform → Assignment → Prop
  | .addUpperBound var bound, y => y var ≤ bound
  | _, _ => True

def BoundsHold : List VarTransform → Assignment → Prop
  | [], _ => True
  | t :: ts, y => t.BoundHolds y ∧ BoundsHold ts (t.decode y)
```

**`withLhs`, `withRhs`, `withObjective`**

```lean
@[simp] theorem lhs_withLhs (l : VarLitMapSum) (c : PolyConstraint) : (withLhs l c).lhs = l

@[simp] theorem rhs_withLhs (l : VarLitMapSum) (c : PolyConstraint) :
    (withLhs l c).rhs = c.rhs

@[simp] theorem lhs_withRhs (r : SimplexNum) (c : PolyConstraint) : (withRhs r c).lhs = c.lhs

@[simp] theorem rhs_withRhs (r : SimplexNum) (c : PolyConstraint) : (withRhs r c).rhs = r

@[simp] theorem constraintKind_withLhs (l : VarLitMapSum) (c : PolyConstraint) :
    constraintKind (withLhs l c) = constraintKind c

@[simp] theorem constraintKind_withRhs (r : SimplexNum) (c : PolyConstraint) :
    constraintKind (withRhs r c) = constraintKind c

@[simp] theorem objective_withObjective (o : VarLitMapSum) (obj : ObjectiveFunction) :
    (withObjective o obj).objective = o

@[simp] theorem isMax_withObjective (o : VarLitMapSum) (obj : ObjectiveFunction) :
    isMax (withObjective o obj) = isMax obj
```

**`shiftVarInMap` and `splitVarInMap`**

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

**One constraint**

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

**Freshness, read as coefficients**

```lean
variable {objs : List ObjectiveFunction} {cs : List PolyConstraint} {f : Var}

theorem coeff_objective_of_not_mentions (h : ¬ Mentions objs cs f) {obj : ObjectiveFunction}
    (hobj : obj ∈ objs) : coeff obj.objective f = 0

theorem coeff_lhs_of_not_mentions (h : ¬ Mentions objs cs f) {c : PolyConstraint}
    (hc : c ∈ cs) : coeff c.lhs f = 0
```

**One transform**

```lean
theorem holds_applyTransformToConstraints {t : VarTransform} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} (hfresh : t.Fresh objs cs) (y : Assignment) :
    (∀ c ∈ applyTransformToConstraints t cs, c.Holds y)
      ↔ t.BoundHolds y ∧ ∀ c ∈ cs, c.Holds (t.decode y)

@[simp] theorem isMax_applyTransformToObjective (t : VarTransform) (obj : ObjectiveFunction) :
    isMax (applyTransformToObjective t obj) = isMax obj

theorem value_decode_one {t : VarTransform} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {obj : ObjectiveFunction} (hobj : obj ∈ objs)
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

theorem applyTransformToObjective_addUpperBound (v : Var) (u : SimplexNum) :
    applyTransformToObjective (.addUpperBound v u) = id

theorem applyTransformToObjective_shift (v f : Var) (s : SimplexNum) :
    applyTransformToObjective (.shift v f s) = applyShiftToObjective v f s

theorem applyTransformToObjective_split (v p n : Var) :
    applyTransformToObjective (.split v p n) = applySplitToObjective v p n

theorem applyTransformToObjective_fix (v : Var) (a : SimplexNum) :
    applyTransformToObjective (.fix v a)
      = fun obj => withObjective (obj.objective.erase v) obj

theorem mentions_applyTransform (t : VarTransform) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (w : Var) :
    Mentions (objs.map (applyTransformToObjective t)) (applyTransformToConstraints t cs) w
      ↔ match t with
        | .addUpperBound v _ => Mentions objs cs w ∨ w = v
        | .shift v f _ => (Mentions objs cs w ∧ w ≠ v) ∨ (w = f ∧ Mentions objs cs v)
        | .split v p n => (Mentions objs cs w ∧ w ≠ v) ∨ ((w = p ∨ w = n) ∧ Mentions objs cs v)
        | .fix v _ => Mentions objs cs w ∧ w ≠ v
```

**A list of transforms**

```lean
@[simp] theorem decode_nil (y : Assignment) : decode [] y = y

@[simp] theorem decode_cons (t : VarTransform) (ts : List VarTransform) (y : Assignment) :
    decode (t :: ts) y = decode ts (t.decode y)

theorem decode_append (ts ts' : List VarTransform) (y : Assignment) :
    decode (ts ++ ts') y = decode ts' (decode ts y)

@[simp] theorem transformConstraints_nil (cs : List PolyConstraint) :
    transformConstraints [] cs = cs

theorem transformConstraints_cons (t : VarTransform) (ts : List VarTransform)
    (cs : List PolyConstraint) :
    transformConstraints (t :: ts) cs
      = applyTransformToConstraints t (transformConstraints ts cs)

theorem transformConstraints_append (ts ts' : List VarTransform) (cs : List PolyConstraint) :
    transformConstraints (ts ++ ts') cs
      = transformConstraints ts (transformConstraints ts' cs)

@[simp] theorem transformObjectives_nil (objs : List ObjectiveFunction) :
    transformObjectives [] objs = objs

theorem transformObjectives_cons (t : VarTransform) (ts : List VarTransform)
    (objs : List ObjectiveFunction) :
    transformObjectives (t :: ts) objs
      = (transformObjectives ts objs).map (applyTransformToObjective t)

theorem transformObjectives_append (ts ts' : List VarTransform) (objs : List ObjectiveFunction) :
    transformObjectives (ts ++ ts') objs
      = transformObjectives ts (transformObjectives ts' objs)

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

theorem holds_transformConstraints {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {ts : List VarTransform} (hfresh : FreshFor objs cs ts) (y : Assignment) :
    (∀ c ∈ transformConstraints ts cs, c.Holds y)
      ↔ BoundsHold ts y ∧ ∀ c ∈ cs, c.Holds (decode ts y)

theorem value_decode {objs : List ObjectiveFunction} {cs : List PolyConstraint}
    {ts : List VarTransform} (hfresh : FreshFor objs cs ts) {obj : ObjectiveFunction}
    (hobj : obj ∈ objs) (y : Assignment) :
    obj.value (decode ts y)
      = (ts.foldr applyTransformToObjective obj).value y + obj.value (decode ts (fun _ => 0))
```

### `Proofs/Preprocess.lean`

**`encode`: from the caller's problem to the transformed one**

```lean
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

def encode (transforms : List VarTransform) (x : Assignment) : Assignment :=
  transforms.foldl (fun acc transform => transform.encode acc) x

@[simp] theorem encode_nil (x : Assignment) : encode [] x = x

@[simp] theorem encode_cons (t : VarTransform) (ts : List VarTransform) (x : Assignment) :
    encode (t :: ts) x = encode ts (t.encode x)
```

**The transforms of one variable**

```lean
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

theorem block_getTransform (nf v : Var) (d : VarDomain) :
    Block nf v d (getTransform nf v d).1 (getTransform nf v d).2

variable {nf v : Var} {d : VarDomain} {T : List VarTransform} {off : Nat}

theorem Block.decode_of_ne (h : Block nf v d T off) (y : Assignment) {w : Var} (hw : w ≠ v) :
    decode T y w = y w

theorem Block.mentions_iff (h : Block nf v d T off) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) {w : Var} (hw : w ≠ v) (hlt : w < nf) :
    Mentions (transformObjectives T objs) (transformConstraints T cs) w ↔ Mentions objs cs w

theorem Block.mentions_lt (h : Block nf v d T off) {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} (hlt : ∀ w, Mentions objs cs w → w < nf) (hv : v < nf) {w : Var}
    (hw : Mentions (transformObjectives T objs) (transformConstraints T cs) w) : w < nf + off

theorem Block.lowerBound_of_mentions (h : Block nf v d T off) {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} (hv : v < nf)
    (hm : Mentions (transformObjectives T objs) (transformConstraints T cs) v) :
    d.lowerBound = some 0

theorem Block.freshFor (h : Block nf v d T off) {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} (hlt : ∀ w, Mentions objs cs w → w < nf) (hv : v < nf) :
    FreshFor objs cs T

theorem Block.contains_decode (h : Block nf v d T off) {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} (hv : Mentions objs cs v) {y : Assignment}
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

**The fold of `preprocess` over the variables**

```lean
structure GenInv (dm : TreeMap Var VarDomain) (objs : List ObjectiveFunction)
    (cs : List PolyConstraint) (b0 : Var) (vs : List Var) (ts : List VarTransform) (nf : Var) :
    Prop where
  le : b0 ≤ nf
  mentions_lt : ∀ w, Mentions (transformObjectives ts objs) (transformConstraints ts cs) w → w < nf
  mentions_iff : ∀ w, w ∉ vs → w < b0 →
    (Mentions (transformObjectives ts objs) (transformConstraints ts cs) w ↔ Mentions objs cs w)
  lowerBound_of_mentions : ∀ v ∈ vs,
    Mentions (transformObjectives ts objs) (transformConstraints ts cs) v →
    (dm.getD v unbounded).lowerBound = some 0
  fresh : FreshFor objs cs ts
  decode_of_not_mem : ∀ (y : Assignment) (w : Var), w ∉ vs → decode ts y w = y w
  contains : ∀ y : Assignment, BoundsHold ts y →
    (∀ w, Mentions (transformObjectives ts objs) (transformConstraints ts cs) w →
      (w ∈ vs ∨ b0 ≤ w) → 0 ≤ y w) →
    ∀ v ∈ vs, (dm.getD v unbounded).Contains (decode ts y v)
  exists_decode_eq : ∀ x : Assignment, (∀ v ∈ vs, (dm.getD v unbounded).Contains (x v)) →
    ∃ y : Assignment, BoundsHold ts y ∧
      (∀ w, Mentions (transformObjectives ts objs) (transformConstraints ts cs) w →
        (w ∈ vs ∨ b0 ≤ w) → 0 ≤ y w) ∧
      (∀ w, w < b0 → decode ts y w = x w) ∧
      (∀ w, w < b0 ∨ nf ≤ w → y w = x w)
  unapply : ∀ (m : VarLitMap) (a : Assignment), (∀ u, u < nf → assignmentOf m u = a u) →
    ∀ w, w < b0 → assignmentOf (unapplyTransformsToVarMap ts m) w = decode ts a w

theorem unapplyTransformsToVarMap_append (ts ts' : List VarTransform) (m : VarLitMap) :
    unapplyTransformsToVarMap (ts ++ ts') m
      = unapplyTransformsToVarMap ts' (unapplyTransformsToVarMap ts m)

theorem genInv_nil (dm : TreeMap Var VarDomain) {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {b0 : Var} (hb0 : ∀ w, Mentions objs cs w → w < b0) :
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

theorem genInv_foldr (dm : TreeMap Var VarDomain) {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {b0 : Var} (hb0 : ∀ w, Mentions objs cs w → w < b0)
    {vs : List Var} (hnodup : vs.Nodup) (hvs : ∀ u ∈ vs, Mentions objs cs u) :
    GenInv dm objs cs b0 vs (vs.foldr (generateTransform dm) ([], b0)).1
      (vs.foldr (generateTransform dm) ([], b0)).2

theorem preprocess_eq {allVars : TreeSet Var} {objs : List ObjectiveFunction} {dm : VarDomainMap}
    {cs : List PolyConstraint} {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint}
    {ts : List VarTransform} (h : preprocess allVars objs dm cs = (tObjs, tCs, ts)) :
    tObjs = transformObjectives ts objs ∧ tCs = transformConstraints ts cs ∧
      ts = (allVars.toList.foldr (generateTransform dm.unVarDomainMap)
        ([], allVars.max?.getD 0 + 1)).1

theorem length_of_preprocess {allVars : TreeSet Var} {objs : List ObjectiveFunction}
    {dm : VarDomainMap} {cs : List PolyConstraint} {tObjs : List ObjectiveFunction}
    {tCs : List PolyConstraint} {ts : List VarTransform}
    (h : preprocess allVars objs dm cs = (tObjs, tCs, ts)) : tObjs.length = objs.length

theorem genInv_preprocess {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint}
    {ts : List VarTransform}
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts)) :
    tObjs = transformObjectives ts objs ∧ tCs = transformConstraints ts cs ∧
      ∃ nf, GenInv dm.unVarDomainMap objs cs ((collectAllVars objs cs).max?.getD 0 + 1)
        (collectAllVars objs cs).toList ts nf
```

**The main theorems**

```lean
variable {dm : VarDomainMap} {objs : List ObjectiveFunction} {cs : List PolyConstraint}
  {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint} {ts : List VarTransform}

theorem feasible_decode (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {y : Assignment} (hy : FeasibleNonneg tObjs tCs y) : Feasible dm objs cs (decode ts y)

theorem value_decode_preprocess
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj : ObjectiveFunction} (hobj : obj ∈ objs) (y : Assignment) :
    obj.value (decode ts y)
      = (ts.foldr applyTransformToObjective obj).value y + obj.value (decode ts (fun _ => 0))

theorem exists_feasibleNonneg_decode_eq
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {x : Assignment} (hx : Feasible dm objs cs x) :
    ∃ y, FeasibleNonneg tObjs tCs y ∧ ∀ var, Mentions objs cs var → decode ts y var = x var

theorem assignmentOf_unapplyTransformsToVarMap
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    (m : VarLitMap) {var : Var} (hvar : Mentions objs cs var) :
    assignmentOf (unapplyTransformsToVarMap ts m) var = decode ts (assignmentOf m) var

theorem mentions_of_mentions_preprocess
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {w : Var} (hw : Mentions tObjs tCs w) :
    Mentions objs cs w ∨ (collectAllVars objs cs).max?.getD 0 < w

theorem lowerBound_of_mentions_preprocess
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {w : Var} (hw : Mentions tObjs tCs w) (hw' : Mentions objs cs w) :
    (dm.domainOf w).lowerBound = some 0
```

**`postprocess` and the transport of the answers**

```lean
variable {dm : VarDomainMap} {objs : List ObjectiveFunction} {cs : List PolyConstraint}
  {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint} {ts : List VarTransform}

theorem mem_zip_map {α β : Type} {f : α → β} {l : List α} {a : α} {b : β}
    (h : (a, b) ∈ l.zip (l.map f)) : a ∈ l ∧ b = f a

theorem of_mem_zip_preprocess
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj tObj : ObjectiveFunction} (hpair : (obj, tObj) ∈ objs.zip tObjs) :
    obj ∈ objs ∧ tObj = ts.foldr applyTransformToObjective obj

theorem not_feasible_of_preprocess
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    (hno : ∀ y, ¬ FeasibleNonneg tObjs tCs y) (x : Assignment) : ¬ Feasible dm objs cs x

theorem isOptimal_decode
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj tObj : ObjectiveFunction} (hpair : (obj, tObj) ∈ objs.zip tObjs) {y : Assignment}
    (hy : IsOptimalNonneg tObjs tCs tObj y) : IsOptimal dm objs cs obj (decode ts y)

theorem isUnbounded_of_preprocess
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj tObj : ObjectiveFunction} (hpair : (obj, tObj) ∈ objs.zip tObjs)
    (hu : IsUnboundedNonneg tObjs tCs tObj) : IsUnbounded dm objs cs obj

theorem postprocess_optimal
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj tObj : ObjectiveFunction} (hpair : (obj, tObj) ∈ objs.zip tObjs) {m : VarLitMap}
    (hm : IsOptimalNonneg tObjs tCs tObj (assignmentOf m)) :
    ∃ m', postprocess (collectAllVars objs cs) ts (.optimal m) = .optimal m' ∧
      IsOptimal dm objs cs obj (assignmentOf m') ∧ ∀ var ∈ m', Mentions objs cs var

theorem postprocess_eq_optimal
    (h : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts))
    {obj tObj : ObjectiveFunction} (hpair : (obj, tObj) ∈ objs.zip tObjs) {m m' : VarLitMap}
    (hm : IsOptimalNonneg tObjs tCs tObj (assignmentOf m))
    (hpost : postprocess (collectAllVars objs cs) ts (.optimal m) = .optimal m') :
    IsOptimal dm objs cs obj (assignmentOf m') ∧ ∀ var ∈ m', Mentions objs cs var

theorem postprocess_unbounded (vars : TreeSet Var) (ts : List VarTransform) :
    postprocess vars ts .unbounded = .unbounded
```

