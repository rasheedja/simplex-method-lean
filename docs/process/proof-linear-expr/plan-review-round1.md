# Plan review, round 1

**Verdict: changes needed.**

The plan is sound and an implementor could carry it out. Every statement in it
is true as written, the `coeff` design is the right one, and core plus `Std` is
enough: I proved the master lemma and every `coeff`/`evalLinear` statement of
the plan in scratch files, with no `sorry` and no Mathlib.

The changes are to the deliverable list, not to the design:

- the master lemma on its own does not give the value-under-edit lemmas the
  way the plan says it does; three sibling lemmas have to be deliverables too
  (point 1);
- `TwoPhase.lean` uses several shapes the plan does not cover and that belong
  on this branch (point 4);
- three statements are left open and should be pinned (points 2 and 3);
- the planned names collide with `SpecSanity` (point 6).

Points 7 to 9 are small.

Evidence is in `docs/process/proof-linear-expr/scratch/` (called `scratch/`
below). Each file runs with `nix develop -c lake env lean <file>` from the
worktree root, in a little over a second:

| File | Lines | Contents | Output |
|---|---|---|---|
| `Master.lean` | 100 | the master lemma by the plan's suggested route | no errors or warnings |
| `Edits.lean` | 629 | every statement of plan items 1 to 5, the siblings of point 1, the missing shapes of point 4 | no errors or warnings |
| `Helpers.lean` | 252 | `minimumBy`, `signum`, `mapAccumLM`, arithmetic probes, the naming probe | three expected errors, all from the naming probe (point 6) |

Every `#print axioms` in them shows only `propext`, `Classical.choice`,
`Quot.sound`. Running them needed `nix develop -c lake build` first, which
created the git-ignored `.lake/`. Nothing tracked was edited and no git writes
were made.

---

## 1. Design: the master lemma is the right interface, but it is not enough to derive item 3

**Evidence.** `evalLinear_congr_coeff` only ever concludes
`evalLinear a x = evalLinear b x`. The plan says "each edit lemma is: compute
`coeff` of the edited map pointwise, then conclude by arithmetic"
(`plan.md:42-43`). That works for the two `withoutKeys` equalities with a
coefficient hypothesis. It does not work for `insert`, `erase`, `map`,
`combineVarLitMapSums`, `insertWith` or the `withoutKeys`/`restrictKeys` split,
whose right-hand sides are arithmetic on values, not `evalLinear` of a map
with the same coefficients. After computing `coeff (expr.insert v c)` there is
nothing to rewrite `evalLinear` with.

What does the work in my proofs is the plan's *intermediate* statement, in this
form (`scratch/Edits.lean:112`):

```lean
/-- A number above every key. -/
def bound (expr : VarLitMapSum) : Nat := expr.keys.foldl max 0 + 1

theorem evalLinear_eq_sum_range (expr : VarLitMapSum) (x : Assignment) (n : Nat)
    (hn : bound expr ≤ n) :
    evalLinear expr x = ((List.range n).map (fun v => coeff expr v * x v)).sum
```

`Var` is `Nat`, so `List.range n` is a duplicate-free list covering the keys of
any number of maps at once (`n := bound a + bound b + bound c`). That is
simpler than "the merged keys", which would need deduplication. The generic
duplicate-free-list form the plan describes is `scratch/Master.lean:54`; the
range form is a corollary of the same 20-line permutation argument
(`List.filter_append_perm`, `List.perm_ext_iff_of_nodup`, both in core).

From it, four coefficientwise lemmas of about ten lines each
(`scratch/Edits.lean:127-163`):

```lean
theorem evalLinear_congr_coeff (a b : VarLitMapSum) (x : Assignment)
    (h : ∀ var, coeff a var = coeff b var) : evalLinear a x = evalLinear b x

theorem evalLinear_add_of_coeff (a b c : VarLitMapSum) (x : Assignment)
    (h : ∀ var, coeff c var = coeff a var + coeff b var) :
    evalLinear c x = evalLinear a x + evalLinear b x

theorem evalLinear_mul_of_coeff (a b : VarLitMapSum) (k : SimplexNum) (x : Assignment)
    (h : ∀ var, coeff b var = k * coeff a var) : evalLinear b x = k * evalLinear a x

theorem evalLinear_single_of_coeff (a : VarLitMapSum) (w : Var) (c : SimplexNum) (x : Assignment)
    (h : ∀ var, coeff a var = if var = w then c else 0) : evalLinear a x = c * x w
```

With these four, every lemma of item 3 is three to eight lines and really is
"compute `coeff`, then arithmetic": `insert` is `expr` plus a singleton
(`Edits.lean:331`), `erase` is the same read backwards (`:341`), all `map`
forms are `evalLinear_mul_of_coeff` (`:354-382`), `combineVarLitMapSums`,
`insertWith` and the split are `evalLinear_add_of_coeff` (`:384`, `:400`,
`:413`). The assignment-side lemmas of item 4 (`evalLinear_update`, `:465`; the
`coeff ≠ 0` congruence, `:423`) use `evalLinear_eq_sum_range` directly.

My assessment, not checked in Lean: an implementor holding only the congruence
lemma would still get there, by proving `map` through `toList_map`, the split
through `toList_filter`, and `combineVarLitMapSums` by a fold induction. That
is the `toList` work the branch exists to do once.

I do not think a different spine is better. `coeff` as a function, with absent
and explicit zero identified, is exactly what the solver relies on.

**Change.** In "Design", replace the paragraph at `plan.md:42-45` with: the
spine is `evalLinear_eq_sum_range` (or the duplicate-free-list form), and the
four coefficientwise lemmas above follow from it; each edit lemma is then
`coeff` pointwise plus one of the four. In "Deliverables", item 2 becomes:
`bound`, `evalLinear_eq_sum_range`, the four lemmas above, `evalLinear ∅ x = 0`,
and `evalLinear expr x = 0` when `∀ v, coeff expr v = 0`.

## 2. Truth: every statement holds; two need their open choice pinned

None is false as written. I proved every statement below. The last row is the
exception: those were proved by the `Util` reviewer, and I only re-ran the two
files in this worktree (`Prove.lean`: no errors; `Probe.lean`: only its two
documented expected errors, lines 34 and 59). The lookup lemma for
`restrictKeys` is in neither file; it is the mirror image of `withoutKeys`.

| Plan statement | Result | `scratch/` |
|---|---|---|
| `evalLinear (expr.insert v c) x = evalLinear expr x + (c - coeff expr v) * x v` | true, no hypothesis | `Edits.lean:331` |
| `evalLinear (expr.erase v) x = evalLinear expr x - coeff expr v * x v` | true, no hypothesis | `Edits.lean:341` |
| `map` with `k * c`, `c * k`, `c / k`, `-c`, `(-c) / k` | true; **no `k ≠ 0` needed** (`c / 0 = 0` on both sides) | `Edits.lean:361-382` |
| `combineVarLitMapSums`, `foldVarLitMap`, `insertWith (· + ·)` | true. The solver's `fun new old => new + old` (`TwoPhase.lean:420`) is the same term as `(· + ·)` | `Edits.lean:384-411` |
| `withoutKeys`/`restrictKeys` split; `withoutKeys` when `x` is 0 on `ks`; when `coeff` is 0 on `ks` | true | `Edits.lean:413`, `:434`, `:447` |
| agreement where `coeff expr v ≠ 0` | true | `Edits.lean:423` |
| `evalLinear expr x' = evalLinear expr x + coeff expr w * (a - x w)` | true | `Edits.lean:465` |
| linearity in the assignment | true | `Edits.lean:457` |
| `assignmentOf m = coeff m` | true by `rfl` | `Edits.lean:485` |
| `coeff` of `∅`, `insert`, `erase`, `filter`, `alter`, `insertWith`, `withoutKeys`, `restrictKeys`, `combineVarLitMapSums`, `foldVarLitMap` | true, statements below | `Edits.lean:181-320` |
| membership for `combineVarLitMapSums`, `foldVarLitMap` | true | `Edits.lean:294`, `:299` |
| `minimumBy`: `none` iff empty; result is a member | true | `Helpers.lean:18`, `:31` |
| `signum q = 0 / 1 / -1` iffs | true | `Helpers.lean:112-119` |
| `mapAccumLM` in `Except`: length | true | `Helpers.lean:200` |
| `insertWith` lookup and membership; `withoutKeys` lookup and membership; `keysSet`; `unions`; `mapAccumL` equations, length, `++`; `combineVarLitMapSums` lookup | true (re-run, not re-proved) | `port-algorithm/review-scratch/Prove.lean`, `Probe.lean` |

The two open choices:

**(a) `coeff` of `map`** ("when `f 0 = 0` is needed or not (say which)",
`plan.md:77-78`). It is needed for the clean form. With `f c = c + 1` and
`expr = ∅` the left side is 0 and `f (coeff expr v)` is 1
(`Edits.lean:204`). Both forms are proved:

```lean
theorem coeff_map (expr : VarLitMapSum) (f : SimplexNum → SimplexNum) (hf : f 0 = 0) (v : Var) :
    coeff (expr.map (fun _ c => f c)) v = f (coeff expr v)
theorem coeff_map' (expr : VarLitMapSum) (f : SimplexNum → SimplexNum) (v : Var) :
    coeff (expr.map (fun _ c => f c)) v = if v ∈ expr then f (coeff expr v) else 0
```

`coeff_filter` needs no membership test, because both branches are 0 on an
absent key (`Edits.lean:209`):

```lean
theorem coeff_filter (expr : VarLitMapSum) (p : Var → SimplexNum → Bool) (v : Var) :
    coeff (expr.filter p) v = if p v (coeff expr v) then coeff expr v else 0
```

**(b) `minimumBy` minimality** ("strict total order ... state the hypotheses
needed precisely", `plan.md:66-68`). Irreflexive and transitive are needed;
total is not (`Helpers.lean:70`):

```lean
theorem minimumBy_not_lt {α} (lt : α → α → Bool) (hirr : ∀ a, lt a a = false)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (xs : List α) (m : α) (h : minimumBy lt xs = some m) : ∀ y ∈ xs, lt y m = false
```

Both hypotheses are necessary: a three-cycle refutes it without transitivity
(`Helpers.lean:82-84`), a constantly-true `lt` without irreflexivity (`:87`).
The solver's order (`TwoPhase.lean:118`) satisfies both, and the conclusion
gives what the pivot proof wants, `∀ y ∈ ratios, m.1 ≤ y.1`
(`ratioTest_minimal`, `Helpers.lean:102`).

**Change.** Put the three statements above into the plan in place of the two
open phrasings.

## 3. The `signum` bullet asks for a statement that is not written, and the hint in it is not needed

**Evidence.** `plan.md:70-71` asks for "`signum a ≠ signum b` unfolded into the
sign cases the phase-one proof needs (`r ≠ 0`, `c = 1 ∨ c = -1`)". No statement
is given. The one place it is used is `toTableauRow` (`TwoPhase.lean:262`),
where the `else` branch keeps the basic variable, and what the feasibility
proof needs there is that the dictionary constant `r / c`
(`Util.lean:198`) is non-negative. That holds for any `c`, including 0, with no
assumption that the slack coefficient is `±1` (`Helpers.lean:121-145`):

```lean
theorem signum_eq_signum_iff (a b : SimplexNum) :
    signum a = signum b ↔ (a < 0 ∧ b < 0) ∨ (a = 0 ∧ b = 0) ∨ (0 < a ∧ 0 < b)

theorem div_nonneg_of_signum_eq (c r : SimplexNum) (h : ¬(r ≠ 0 ∧ signum c ≠ signum r)) :
    0 ≤ r / c
```

**Change.** Replace the last clause of the `signum` bullet with these two
statements.

## 4. Coverage: shapes in `TwoPhase.lean` that the plan misses and that belong here

The function-by-function list is in the appendix. These are the gaps that are
about a coefficient map or a `Util` stand-in, with no dictionary or solver
state in the statement, so they belong on this branch. All are proved in
`scratch/Edits.lean` unless marked.

**(a) `coeff` from a lookup.** The solver never calls `getD` on an expression;
it matches on `expr[var]?` (`TwoPhase.lean:64`, `:91`, `:108`, `:257`, `:501`,
`:508`, `:567`). The plan has only `coeff expr var = 0` when `var ∉ expr`.
Add (`:167-178`):

```lean
theorem coeff_eq_getElem?_getD (expr : VarLitMapSum) (v : Var) : coeff expr v = expr[v]?.getD 0
theorem coeff_of_getElem?_eq_some : expr[v]? = some c → coeff expr v = c
theorem coeff_of_getElem?_eq_none : expr[v]? = none → coeff expr v = 0
```

**(b) `minKey?` of a filtered map.** Both selection steps are
`(m.filter p).minKey?` (`TwoPhase.lean:141` entering variable, `:190` pivot out
of an artificial row). The plan's "`filter` version of the last two if it falls
out" (`plan.md:97`) is not what they need: no call site evaluates a filtered
expression. They need (`:589`, `:600`):

```lean
theorem minKey?_filter_eq_some (expr : VarLitMapSum) (p : Var → SimplexNum → Bool) (k : Var)
    (h : (expr.filter p).minKey? = some k) : ∃ c, expr[k]? = some c ∧ p k c = true
theorem minKey?_filter_eq_none (expr : VarLitMapSum) (p : Var → SimplexNum → Bool)
    (h : (expr.filter p).minKey? = none) (k : Var) (c : SimplexNum) (hc : expr[k]? = some c) :
    p k c = false
```

The second gives the optimality condition directly: no entering variable means
`∀ v, coeff objectiveRow v ≤ 0` (`:611`). Soundness does not need that the key
is the least one. Replace `plan.md:97` with these two.

**(c) A fold over an expression.** `phase2ObjectiveRow` is
`signedObjective.foldr substitute { varMapSum := ∅, constant := 0 }`
(`TwoPhase.lean:431`). Its proof is about the entries of the objective, so the
plan's aim that no later proof touches `toList` (`plan.md:11-13`) fails there
unless this branch supplies (`:491`):

```lean
theorem foldr_eq_add_evalLinear {σ} (expr : VarLitMapSum) (step : Var → SimplexNum → σ → σ)
    (init : σ) (val : σ → SimplexNum) (g : Assignment)
    (hstep : ∀ v c acc, val (step v c acc) = val acc + c * g v) :
    val (expr.foldr step init) = val init + evalLinear expr g
```

With `val row := row.constant + evalLinear row.varMapSum x` and `g` the
contribution of each variable, this is the whole fold. Also keep
`evalLinear_eq_sum` (the `toList` form) as a stated part of the library rather
than an internal step: `computeObjective` (`TwoPhase.lean:453`) is literally
that sum (`computeObjective_eq`, `:501`; the solver does not call it, so that
lemma itself is optional).

**(d) All-zero expressions.** `isConstantConstraint` tests
`lhs.toList.all (fun entry => entry.2 == 0)` (`TwoPhase.lean:163`). Add
(`:506`, `:522`):

```lean
theorem toList_all_eq_zero_iff (expr : VarLitMapSum) :
    expr.toList.all (fun entry => entry.2 == 0) = true ↔ ∀ v, coeff expr v = 0
theorem evalLinear_eq_zero_of_coeff (expr : VarLitMapSum) (x : Assignment)
    (h : ∀ v, coeff expr v = 0) : evalLinear expr x = 0
```

**(e) Singleton.** `applyTransformToConstraints` builds
`(∅ : VarLitMapSum).insert v 1` (`TwoPhase.lean:588`). It follows from `insert`
and `∅`, but state it: `evalLinear ((∅ : VarLitMapSum).insert v c) x = c * x v`
(`:326`). The `insert` and `erase` proofs use it too.

**(f) Sums of rationals over a list.** Core has `List.sum_cons`,
`List.sum_append` and nothing else usable on `Rat`; there is no
`sum_map_add`. The spine needs these anyway (`:22-60`), and
`createArtificialObjectiveRow` (`TwoPhase.lean:285-295`) sums constants and
expressions over `(restrictKeys rows s).toList`, so the phase-one proof needs
them again. Make them named deliverables, in their own section, instead of
private helpers: `sum_map_add`, `sum_map_mul_left`, `sum_map_eq_zero`,
`sum_map_single` (one nonzero term on a duplicate-free list), and
`perm_sum_eq` (reused from `SpecSanity`).

**(g) `map` through a named function.** `pivotEnteringRow` maps with
`fun _ coeff => divideByNegatedEnteringVariableCoeff c coeff`
(`TwoPhase.lean:54`), not with a lambda that has `/` in it. The listed forms
apply after unfolding that definition (checked, `:578`), but the general lemma
is one line more and covers any future form (`:354`):

```lean
theorem evalLinear_map_of_linear (expr : VarLitMapSum) (f : SimplexNum → SimplexNum)
    (k : SimplexNum) (hf : ∀ c, f c = k * c) (x : Assignment) :
    evalLinear (expr.map (fun _ c => f c)) x = k * evalLinear expr x
```

**(h) `withoutKeys`/`restrictKeys` on a `Dict`.** `MapLemmas` must state lookup
and membership for these two generically in `α β cmp` (with `TransCmp` and
`LawfulEqCmp`, as `review-scratch/Prove.lean:42` does), not for `VarLitMap`:
they are applied to dictionaries at `TwoPhase.lean:288` and `:403`. One
sentence in the plan.

**(i) `mapAccumLM`: the inversion form.** "The two equations" for a `do` block
in `Except` are not what an induction uses. State the `cons` case as
(`Helpers.lean:169`):

```lean
theorem mapAccumLM_cons_eq_ok (f : σ → α → Except ε (σ × β)) (s s'' : σ) (x : α)
    (xs : List α) (ys : List β) :
    mapAccumLM f s (x :: xs) = .ok (s'', ys) ↔
      ∃ s' y ys', f s x = .ok (s', y) ∧ mapAccumLM f s' xs = .ok (s'', ys') ∧ ys = y :: ys'
```

The length lemma is four lines from it (`Helpers.lean:200`).

**Change.** Add (a) to (i) to the deliverables: (a) to (g) in `LinearExpr.lean`,
(h) and (i) in `MapLemmas.lean`. Soften `plan.md:11-13` to: later proofs do not
unfold `evalLinear` or a `Util` stand-in; a proof about a fold over an
expression uses `foldr_eq_add_evalLinear` or `evalLinear_eq_sum`.

## 5. Coverage that belongs in later branches

Checked so the next plans can rely on it; no change to this plan.

- **`shiftVarInMap`, `splitVarInMap`** (`TwoPhase.lean:499`, `:507`). They are
  solver functions, so out of scope here, and the lemmas of this branch
  compose into them without trouble: with fresh replacement variables,
  `evalLinear (shiftVarInMap old new s m).1 x = evalLinear m x + coeff m old * (x new - x old)`
  and
  `evalLinear (splitVarInMap old pos neg m) x = evalLinear m x + coeff m old * (x pos - x neg - x old)`,
  each a `simp only` with the `insert`/`erase`/`coeff` lemmas followed by
  `grind` (`Edits.lean:546`, `:561`). This is the check that the general
  `insert` formula (no "key is absent" hypothesis) is the right one to export.
- **Dictionary lookups** (`pivot.updatedRows`, `tableauInDictionaryForm`,
  `displayResults`, the `map` at `TwoPhase.lean:204` and `:337`): plain `Std`
  lemmas on `TreeMap Var DictValue` (`getElem?_insert`, `getElem?_erase`,
  `getElem?_map`, `getD_map`); `getElem?_tableauInDictionaryForm` is already in
  `review-scratch/Probe.lean:78`. `assignmentOf` of `dict.map f` is `getD_map`.
- **The ratio-test order** as an instance of `minimumBy_not_lt`:
  `Helpers.lean:92-107`, ready to lift into the pivot branch.
- **Fresh ids**: `s.max?.getD 0` on a `TreeSet` (`TwoPhase.lean:309`, `:642`)
  and `l.max?.getD d` on a list (`:312`, `:316`). `Std.TreeSet.le_max?_of_mem`
  and `List.le_max?_getD_of_mem` exist.
- **`Std.TreeMap.ofList`** (`TwoPhase.lean:279`): `getElem?_ofList_of_mem`
  needs distinct keys, which is a phase-one invariant.
- **`List.foldlM` and `List.mapM` in `Except`** (`TwoPhase.lean:201`, `:680`):
  `List.foldlM_cons`, `List.mapM_cons` are in core.
- **`simplifySystem`**: `mem_simplifySystem` and
  `evalLinear_eq_of_constraintKey_eq` exist in `review-scratch/`; the
  equivalence proof needs its own invariant over `mapAccumL`.
- **Sums of non-negative terms** (a zero phase-one objective forces each
  artificial to zero): not in core; small; phase-one branch.

## 6. The planned names collide with `SpecSanity`

**Evidence.** The plan asks for `Std`-style names such as `evalLinear_insert`
(`plan.md:112`) and for importing `SpecSanity` to reuse its lemmas
(`plan.md:38-40`). `SpecSanity` already declares `evalLinear_insert`
(`SpecSanity.lean:347`, with a `var ∉ expr` hypothesis), `evalLinear_empty`
(`:47`, with an `isEmpty` hypothesis) and `evalLinear_congr` (`:56`), each with
a different statement from the planned one. The new declarations are legal,
since the old ones live in `Linear.Simplex.SpecSanity`. Inside
`namespace Linear.Simplex` the plain name resolves to the new lemma even with
`open SpecSanity` (`Helpers.lean:229-237`). In a file that opens both
namespaces from outside, `rw [evalLinear_empty]` fails with "Ambiguous term"
(`Helpers.lean:246-252`; these are the file's three expected errors).

**Change.** Add to "Rules": the new lemmas take the plain names and sit in
`namespace Linear.Simplex`; files under `Proofs/` do not `open SpecSanity` and
refer to its lemmas qualified (`SpecSanity.evalLinear_eq_sum`,
`SpecSanity.perm_sum_eq`); the report lists the three name pairs so later
proof authors know which is which.

## 7. Rules: say which tactic closes `Rat` goals

**Evidence.** "Arithmetic goals over `Rat` go to `grind` or `omega`/`simp` as
appropriate" (`plan.md:130-131`) will cost the implementor a round of failures.
In core 4.36 `simp` has no ring lemmas for `Rat`, not even `c + 0 = c`;
`decide` cannot evaluate closed `Rat` arithmetic such as `0 ≠ 0 + 1`; `omega`
is for `Nat` and `Int`. `grind` proves ring and field identities
(inverses included) and linear-order goals over `Rat`
(`Helpers.lean:147-161`). Every arithmetic step in the three scratch files is
`grind`, a named `Rat.*` lemma, or `omega` on `Nat` bounds.

**Change.** Reword the rule: `Rat` identities and inequalities go to `grind`
(after `simp only` has exposed them) or to named `Rat.*` lemmas; `omega` is for
`Nat`; do not expect `simp` or `decide` to close `Rat` arithmetic.

## 8. Mathlib: not needed

Staying on core plus `Std` is realistic. The whole of items 1 to 5 plus the
additions of point 4 is about 600 lines of scratch, written in one sitting,
and nothing was awkward for lack of Mathlib beyond the five list-sum lemmas of
point 4(f). `Std` has every map fact used: `getD_insert`, `getD_erase`,
`getD_alter`, `getElem?_map`, `getElem?_filter'`, `mem_toList_iff_getElem?_eq_some`,
`map_fst_toList_eq_keys`, `nodup_keys`, `foldr_eq_foldr_toList`,
`minKey?_eq_some_iff_mem_and_forall`, `minKey?_eq_none_iff`. The one stand-in
with no `Std` support is the `foldl` of `alter` in `combineVarLitMapSums`, and
its 45-line lookup proof already exists (`review-scratch/Prove.lean:80-128`;
it compiles unchanged, `Edits.lean:240-287`). No change.

## 9. Small

- **`SpecTermination.lean` does not exist.** `plan.md:15` lists it among the
  files not to edit. The worktree has `Types`, `Spec`, `SpecSanity`, `Util`
  and `Solver/TwoPhase` only, and no branch has that file. Change: delete the
  name, or replace it with `SpecSanity.lean` if that is what was meant (the
  plan imports it and does not say whether it may be edited).
- **Scope.** Nothing needs cutting or splitting beyond the vague `filter` line
  replaced in point 4(b). `MapLemmas.lean` and `LinearExpr.lean` are
  independent except that `coeff_combineVarLitMapSums` uses the
  `combineVarLitMapSums` lookup lemma, so one implementor can do both in order.

---

## Appendix: `TwoPhase.lean`, function by function

"Plan" means the plan as written covers it. "Point n" refers to the points
above. "Later" means a dictionary or solver fact for a later branch; `Std` or
core has the lemma named in point 5.

| Function (`TwoPhase.lean` line) | Map operations a soundness proof needs | Covered by |
|---|---|---|
| `pivot.filterOutEnteringVarTerm` (39) | `erase` on an expression | plan |
| `pivot.pivotEnteringRow` (49) | `erase`, `insert l (-1)`, `map` with a named divide | plan; point 4(g) |
| `pivot.substitute` (62) | `row[e]?`; `map (subsCoeff * ·)`; `combineVarLitMapSums`; `erase` | plan; point 4(a) |
| `pivot.updatedRows` (75) | `erase`, `map`, `insert` on a `Dict` | later |
| `pivot` (87) | `dict[l]?`, `row[e]?` | point 4(a); later |
| `simplexPivot.ratioTest.ratios` (104) | `dict.toList.filterMap`; `row[e]?` | point 4(a); later |
| `simplexPivot.ratioTest` (116) | `minimumBy` with the lexicographic order | plan with point 2(b); instance later |
| `simplexPivot` (135) | `dict[obj]?`; `(row.filter (· > 0)).minKey?` | point 4(b) |
| `collectAllVars` (153) | `unions`, `keysSet`, `++` of set lists | plan (`TreeSet Var compare` note) |
| `isConstantConstraint` (163) | `lhs.toList.all (·.2 == 0)` | point 4(d) |
| `contradictingConstantConstraints` (174) | `simplifySystem`, list `filter` | later |
| `removeBasic` (181) | `dict[a]?`; `withoutKeys`; `(… .filter (· != 0)).minKey?`; `dict.erase` | plan; point 4(b); later |
| `removeArtificialBasics` (198) | `foldlM` in `Except`; `withoutKeys` inside a `Dict` map | plan (`withoutKeys` when `x` is 0 on `ks`); later |
| `withSlackVar` (209), `artificialRow` (238) | `insert` of a fresh key | plan |
| `systemInStandardForm` (229) | `mapAccumL`, `filterMap`, `reverse` | plan (`mapAccumL`); later |
| `toTableauRow` (251) | `v[basicVar]?`; `signum` | point 4(a); point 3 |
| `systemWithArtificialVars` (274) | `mapAccumLM` in `Except`; `TreeMap.ofList` | point 4(i); later |
| `createArtificialObjectiveRow` (285) | `restrictKeys` on a `Dict`; `toList`; `withoutKeys`; `map (-·)`; `foldVarLitMap`; list sums | plan; point 4(f), 4(h) |
| `runPhaseOne` (300) | `∪`, `max?.getD`, `TreeSet.ofList`, `Dict.insert`, `withoutKeys` inside a `Dict` map | plan; later |
| `tableauInDictionaryForm` (`Util.lean:194`) | `erase`, `map ((-c) / k)`, `rhs / k` | plan; lookup later |
| `displayResults` (399) | `withoutKeys` on a `Dict`; `Dict.map` to a value map | point 4(h); later |
| `signedObjective` (408) | `map (-·)` | plan |
| `phase2ObjectiveRow.substitute` (416) | `insertWith (+)`; `combineVarLitMapSums`; `map (· * coeff)` | plan |
| `phase2ObjectiveRow` (429) | `foldr` over the objective | point 4(c) |
| `optimizeFeasibleSystem` (437) | `Dict.insert` | later |
| `computeObjective` (453) | sum over `toList` | point 4(c), optional |
| `generateTransform` (490), `preprocess` (638) | `getD` on the domain map; `max?.getD`; `TreeSet.toList` | later |
| `shiftVarInMap` (499), `splitVarInMap` (507) | `[·]?`, `erase`, `insert` | plan plus point 4(a); composed lemma later (point 5) |
| `applyFixToConstraint` (565), `.fix` objective (582) | `lhs[v]?`, `erase` | plan; point 4(a) |
| `applyTransformToConstraints` (585) | `(∅).insert v 1` | point 4(e) |
| `unapplyTransformToVarMap` (611) | `getD _ 0`, `erase`, `insert` on a value map | plan item 5 |
| `postprocess` (654) | `restrictKeys` on a value map | plan item 5; membership for `Sound.keys` |
| `twoPhaseSimplex` (688) | `unions`, `keysSet`, `TreeSet.ofList`, `∪`, `zip`, `mapM` | plan; later |
