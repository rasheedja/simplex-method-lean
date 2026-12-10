Reviewed commit: a7cfde0

# Review, round 1: the linear-expression lemma library

**Verdict: approve.**

There is no must-fix finding. Every agreed statement is present at least as
strongly as agreed, nothing is cheated, and the four hard consumers go through
with the library alone. The report is accurate on everything I checked.

Six findings, all additive (new lemmas or attributes; no existing statement
changes):

| # | Severity | Finding |
|---|---|---|
| 1 | should-fix | The lookup `simp` lemmas lose to core's `getElem?_pos` once `simp` can prove the key present, and the goal is then stuck |
| 2 | should-fix | No sign lemma: the optimality condition of consumer (d) cannot be finished without opening the spine |
| 3 | nit | The `minKey?` lemmas need a case split on the lookup at every use; a `coeff` form removes it |
| 4 | nit | `simp` rewrites `c * 1`, `1 * c`, `0 * c`, `- -c` inside a `map` lambda before the `map` lemmas see it; the module doc says `simp` has no such lemmas |
| 5 | nit | The solver's `m.getD v 0` and `assignmentOf m v` have no lemma joining them |
| 6 | nit | The two files do not set `autoImplicit false` |

I recommend doing 1 and 2 on this branch: they are small, the proofs exist, and
the next branch meets both in its first theorems. Finding 2 was deferred by the
plan review (point 5, last bullet), so taking it now or carrying it to the next
plan is the orchestrator's call.

Evidence is in `docs/process/proof-linear-expr/review-scratch/` (called
`review-scratch/` below). Each file runs with
`nix develop -c lake env lean <file>` from the worktree root and gives no
errors and no warnings:

| File | Contents | Output |
|---|---|---|
| `Statements.lean` | every agreed statement, written as agreed and closed by the library lemma; the equivalences; my axiom sample | the `#print axioms` lines and a three-line summary |
| `Consumers.lean` | consumers (a) to (d) and seven smaller ones | none |
| `SimpSet.lean` | every `@[simp]` lemma given to bare `simp`; mixed goals; the negative results, recorded with `fail_if_success` | the list of 48 lemmas tested and the one not closed |
| `Proposals.lean` | every lemma proposed below, proved from the library, with the check that it removes the problem | none |
| `AutoImplicit_*.lean` | the two library files with `autoImplicit false` (finding 6) | none |

Nothing tracked was edited and no git writes were made. The builds wrote only
to the git-ignored `.lake/`.

---

## What was checked

### 1. Statements

`Statements.lean` has one `example` per deliverable of `plan.md` (with
Revision 2) and `plan-review-round1.md`, with the statement copied from those
documents and the proof `:= <library lemma> <args>`. A weaker library statement
or an extra hypothesis would not typecheck. All 95 examples typecheck (the count includes the
equivalences below). None is missing
and none is weakened.

The renames and "equivalent forms" of the report:

| Report item | Result |
|---|---|
| `bound` renamed `keyBound` | same definition (`rfl`); `evalLinear_eq_sum_range` is the agreed statement with the new name |
| `getElem?_insertWith_self` with `Option.elim` instead of `match` | the `match` form follows by `cases m[k]? <;> rfl` (`Statements.lean:32`) |
| `sum_map_single`, `sum_map_eq_of_nodup_of_subset` for any `α` | stronger; the `Var` statement is closed by direct application |
| `mapAccumL_cons` with projections | closes the statement written with the definition's `let` patterns, by direct application |
| `mapAccumLM_cons` as a nested `match` | equal to the `do` block of the definition (`Statements.lean:102`) |
| `evalLinear_eq_sum` by `export` | `Linear.Simplex.evalLinear_eq_sum` and the `SpecSanity` lemma are the same constant (`rfl` on the two names) |
| the three names shared with `SpecSanity` | each old lemma follows from the new library; `evalLinear_congr` has the weaker hypothesis, as agreed |
| the other renames | names only; the statements match `scratch/Edits.lean` and `Helpers.lean` line for line |

No hypothesis is vacuous or over-strong. Each lemma with a hypothesis was
instantiated in a consumer or in the implementor's `Usage.lean`, which I
re-ran (exit 0, no output).

### 2. No cheating

- Whole-word `grep` for `sorry`, `axiom`, `native_decide`, `unsafe`, `partial`,
  and also `admit`, `implemented_by`, `extern`, `opaque`, `csimp` in `Linear/`
  and `Linear.lean`: no hits.
- The two files contain no `set_option`, `attribute`, `instance`, `macro` or
  `local` line. The only non-theorem commands are `open Std` and the one
  `export`.
- `git diff port/two-phase...HEAD` touches no file among `Spec.lean`,
  `SpecSanity.lean`, `Types.lean`, `Solver/TwoPhase.lean`, `Test/`,
  `Test.lean`. `Util.lean` changes by the one agreed docstring sentence.
- `#print axioms` for 19 declarations of my choice (the spine, the deepest
  edit lemmas, the fold and `minKey?` lemmas, the `Util` stand-ins, the two
  definitions): at most `propext`, `Classical.choice`, `Quot.sound`.
- My own walk over all 238 constants of the two modules, auxiliary ones
  included: the same three axioms and no others; no `axiom` or `opaque`
  declaration in either module.
- `impl-check/Axioms.lean` re-run: output identical to `axioms.out`.
- `lake build` and `lake build Test`: both succeed, no warnings.

### 3. Usability

All in `Consumers.lean`. Solver definitions are unfolded; `evalLinear`,
`foldl`, `toList` and the `Util` stand-ins never are.

| Consumer | Result | Lines |
|---|---|---|
| (a) value of `pivot.pivotEnteringRow` in terms of the leaving row | bare `simp` with the three solver definitions; also `simp only`; also `evalLinear_map_of_linear` with the named divide left folded | `:24`, `:33`, `:42` |
| (a) the pivot row holds for `e` iff the leaving row held for `l` (given `c ≠ 0`, `l` not in its own row) | two rewrites, one `simp only`, `grind` | `:51` |
| (a) value of `pivot.substitute` in terms of the old row and the pivot row; substitution keeps a row true | `split`, `simp`, `grind` | `:62`, `:76` |
| (a) `substitute` applied to the real pivot row (a `map` of a `map`) | bare `simp` lands on the expected form; `Std` does not fuse the maps | `:83` |
| (b) `shiftVarInMap`, with no freshness hypothesis; its constant; the back-substitution form with a fresh variable | `split`, `simp`; then `evalLinear_update` | `:95`, `:111`, `:120` |
| (b) `splitVarInMap` with fresh variables | `split`, `simp`, `grind` | `:129` |
| (c) `phase2ObjectiveRow` has the value of the signed objective at every assignment satisfying the dictionary | `foldr_eq_add_evalLinear`, then two cases of two lines | `:152` |
| (d) no entering variable gives `coeff expr v ≤ 0`; a selected variable has `0 < coeff` | work, with a case split on the lookup (finding 3) | `:176`, `:187` |
| (d) the selection of `removeBasic` (`withoutKeys` under `filter`), both outcomes | work, same split | `:194`, `:204` |
| (d) optimality itself: `evalLinear expr y ≤ 0` for `y ≥ 0` | **needs a lemma the library lacks** (finding 2) | `:217-245` |
| `isConstantConstraint`, `toTableauRow`'s test, one row of `tableauInDictionaryForm`, a fresh slack variable, `applyFixToConstraint` | one or two lines each | `:250-285` |
| `unapplyTransformToVarMap` (`split` case) | `simp`, then `rfl` (finding 5) | `:273` |
| `createArtificialObjectiveRow` (list sums, `restrictKeys` on a `Dict`, `foldVarLitMap`) | 10 lines with `sum_map_add`, `evalLinear_foldVarLitMap`, `evalLinear_withoutKeys_of_assignment_eq_zero` and a three-line `sum_map_neg` | `Proposals.lean:211` |

The general `insert` and `erase` formulas (no "key is absent" hypothesis) are
what make (a) and (b) short. `coeff_of_getElem?_eq_some` is the lemma used
most; the lookup-first design fits how the solver is written.

One thing to know about (c): the measure passed to `foldr_eq_add_evalLinear`
needs its binder type written (`fun row : DictValue => …`). Without it the
lambda does not elaborate and `rw` reports a pattern full of metavariables.
With it, `rw` and `refine (…).trans ?_` both work. Not a finding.

### 4. The `simp` set

- Each of the 48 `@[simp]` lemmas, restated as a goal and given to bare `simp`
  with the full default set: 47 close. The exception is finding 1. No loop and
  no recursion-depth failure.
- The three `simp high` choices do what the report says
  (`SimpSet.lean:72-82`).
- Mixed goals (insert over erase over map, stand-ins inside stand-ins, a
  result map, `collectAllVars`' shape) reach one normal form, with `Rat`
  arithmetic and `if k = v` left for `grind` (`SimpSet.lean:53-70`, `:115`).
- The `signum` lemmas leave the test of `toTableauRow` usable
  (`SimpSet.lean:122`).
- Two gaps: findings 1 and 4.

### 5. Quality

- Organisation, names and doc comments are good. Every theorem has a doc
  comment that says what it is for. The module docs state the design, the
  `simp` rule and the name clashes.
- No bare `simp` in either file. `grind` appears 32 times, always on a `Rat`
  goal after `simp only` or `rw` has exposed it, or after `unfold signum`.
  That is what Revision 2 item 6 asks for.
- Build time: `MapLemmas.lean` 0.36 s, `LinearExpr.lean` 0.34 s, each run
  directly with `lake env lean`.
- Counts in the report are right: 39 and 73 theorems, 2 definitions, 21 and
  27 `simp` lemmas.

---

## Findings

### 1. should-fix: lookups get stuck under `simp` once the key is known to be present

**Location.** `MapLemmas.lean:53` (`getElem?_insertWith`), `:63`
(`getElem?_insertWith_self`), `:98` (`getElem?_withoutKeys`), `:112`
(`getElem?_restrictKeys`), together with the `@[simp]` membership lemmas at
`:73`, `:104`, `:118`.

**Evidence.** Core has `@[simp] getElem?_pos : dom c i → c[i]? = some c[i]`.
When `simp` can prove membership, it fires before the library's lookup lemma
and leaves the `m[k]` form, about which the library says nothing.

- `getElem?_insertWith_self` cannot prove its own statement with bare `simp`
  (`SimpSet.lean` report line; `SimpSet.lean:90`). `simp?` gives
  `simp only [mem_insertWith, compare_self, true_or, getElem?_pos, Option.some.injEq]`
  and stops at `(insertWith f k c m)[k] = m[k]?.elim c (f c)`.
  `simp [-getElem?_pos]` closes it.
- With `hd : k ∈ d` and `hk : k ∉ ks`, `simp [hk, hd]` on
  `(withoutKeys d ks)[k]? = d[k]?` stops at `(withoutKeys d ks)[k] = d[k]`
  (`SimpSet.lean:97`). The same for `restrictKeys` (`:102`).
- `Std`'s own lookups do not have the problem, because `getElem_erase` and its
  siblings exist (`SimpSet.lean:107`).
- It does not happen when the hypothesis is the lookup result
  (`d[k]? = some row`) instead of membership (`SimpSet.lean:110`).

The library's own `mem_*` lemmas are what let `simp` prove membership, so this
is inside the library's `simp` set. I expect it wherever a later proof holds
`k ∈ dict` while looking through `withoutKeys` (`displayResults`,
`removeArtificialBasics`) or looks up the key just inserted with `insertWith`
(`simplifySystem.summaries`). The workaround is `rw` or `simp only`.

**Change.** Add the `m[k]` companions to `MapLemmas.lean`, as `Std` does, all
`@[simp]` (proofs in `Proposals.lean:28-49`; with them the three goals above
close by `simp`, `:56-61`):

```lean
@[simp] theorem getElem_insertWith_self (f : β → β → β) (k : α) (new : β) (m : TreeMap α β cmp)
    (h : k ∈ insertWith f k new m) : (insertWith f k new m)[k] = m[k]?.elim new (f new)

@[simp] theorem getElem_withoutKeys (m : TreeMap α β cmp) (ks : TreeSet α cmp) (k : α)
    (h : k ∈ withoutKeys m ks) :
    (withoutKeys m ks)[k] = m[k]'((mem_withoutKeys m ks k).mp h).1

@[simp] theorem getElem_restrictKeys (m : TreeMap α β cmp) (ks : TreeSet α cmp) (k : α)
    (h : k ∈ restrictKeys m ks) :
    (restrictKeys m ks)[k] = m[k]'((mem_restrictKeys m ks k).mp h).1
```

A smaller alternative that also closes the three goals (`Proposals.lean:66-75`)
is `@[simp high]` on the four lookup lemmas. It keeps `simp` away from the
`m[k]` form but gives no lemma for a goal that already has it. I prefer the
companions.

### 2. should-fix: no lemma about the sign of a value

**Location.** `LinearExpr.lean`, sections "Sums of rationals over a list"
(`:65-147`) and "The value under a change of assignment" (`:572-649`).

**Evidence.** `minKey?_filter_eq_none` gives `∀ v, coeff objectiveRow v ≤ 0`.
The optimality proof then needs `evalLinear objectiveRow y ≤ 0` for every
`y ≥ 0`. Nothing in the library relates the sign of a value to the signs of
its terms. To finish (d) I had to prove a list-sum lemma by induction and
rewrite with the spine `evalLinear_eq_sum_range` (`Consumers.lean:220-245`).
The module doc allows using the spine directly, so this is not a breach of the
intention, but it is the one consumer of the brief that leaves the edit
lemmas.

The plan review listed "sums of non-negative terms" under later branches
(point 5), so the implementor did what was agreed. The statements involve only
`evalLinear`, `coeff` and list sums, which is this library's subject, and two
later branches need them (optimality in phase two; a zero phase-one objective
forcing every artificial variable to zero).

**Change.** Add, or record in the next plan as its first deliverable (proofs
in `Proposals.lean:80-121`; optimality end to end with them at `:163`):

```lean
theorem sum_map_nonneg (l : List α) (f : α → SimplexNum) (h : ∀ a ∈ l, 0 ≤ f a) :
    0 ≤ (l.map f).sum

theorem sum_map_eq_zero_iff_of_nonneg (l : List α) (f : α → SimplexNum)
    (h : ∀ a ∈ l, 0 ≤ f a) : (l.map f).sum = 0 ↔ ∀ a ∈ l, f a = 0

theorem evalLinear_nonneg (expr : VarLitMapSum) (x : Assignment)
    (h : ∀ v, 0 ≤ coeff expr v * x v) : 0 ≤ evalLinear expr x

theorem evalLinear_nonpos (expr : VarLitMapSum) (x : Assignment)
    (h : ∀ v, coeff expr v * x v ≤ 0) : evalLinear expr x ≤ 0
```

Optional, in the same section: `sum_map_neg`
(`(l.map (fun a => -f a)).sum = -(l.map f).sum`, `Proposals.lean:205`), which
`createArtificialObjectiveRow` needs and which is three lines from
`sum_map_mul_left`.

### 3. nit: the `minKey?` lemmas force a case split on the lookup at every use

**Location.** `LinearExpr.lean:747` (`minKey?_filter_eq_some`), `:766`
(`minKey?_filter_eq_none`).

**Evidence.** Both are stated on `expr[k]? = some c`, as agreed, and both
consumers want a fact about `coeff`. Each use repeats
`cases hc : expr[v]? with | none => … | some c => …` to cover a variable that
is not a key: 8 lines for `coeff expr v ≤ 0` (`Consumers.lean:176`, and the
same in the implementor's `Usage.lean`), 6 lines inside `removeBasic_none`
(`Consumers.lean:204`).

**Change.** Keep the two lemmas and add the `coeff` forms (proofs in
`Proposals.lean:127-143`):

```lean
theorem coeff_eq_zero_of_minKey?_filter_eq_none (expr : VarLitMapSum)
    (p : Var → SimplexNum → Bool) (h : (expr.filter p).minKey? = none) (v : Var)
    (hp : p v (coeff expr v) = true) : coeff expr v = 0

theorem minKey?_filter_eq_some_coeff (expr : VarLitMapSum) (p : Var → SimplexNum → Bool) (k : Var)
    (h : (expr.filter p).minKey? = some k) : k ∈ expr ∧ p k (coeff expr k) = true
```

With them the three consumers are two lines each (`Proposals.lean:146-161`).

### 4. nit: `simp` simplifies a `map` lambda before the `map` lemmas can match it

**Location.** `LinearExpr.lean:489-515` (the `evalLinear_map_*` lemmas) and the
module doc at `:57-58`.

**Evidence.** The doc says "`simp` and `decide` have no ring lemmas for `Rat`
in core". `simp` does prove `c * 1 = c`, `1 * c = c`, `c * 0 = 0`,
`0 * c = 0` and `- -c = c` (`SimpSet.lean:157-161`); it does not prove
`c + 0 = c`, `c - 0 = c` or `c - c = 0` (`:162-170`). `simp` works inside the
lambda first, so `expr.map (fun _ c => c * 1)` becomes
`expr.map (fun _ c => c)`, which no library lemma matches
(`SimpSet.lean:138`). The realistic case is a factor replaced by a hypothesis:
with `hk : k = 1`, `simp [hk]` on
`evalLinear (expr.map (fun _ c => k * c)) x = evalLinear expr x` is stuck
(`:146`); the same with `k = 0` (`:150`). I found no place where the solver
writes such a lambda literally. The workaround is to rewrite with the `map`
lemma first.

**Change.** Add two `@[simp]` lemmas after `evalLinear_map_neg_div` (proofs in
`Proposals.lean:174-181`; the stuck goals then close, `:185-190`):

```lean
@[simp] theorem evalLinear_map_id (expr : VarLitMapSum) (x : Assignment) :
    evalLinear (expr.map (fun _ c => c)) x = evalLinear expr x

@[simp] theorem evalLinear_map_zero (expr : VarLitMapSum) (x : Assignment) :
    evalLinear (expr.map (fun _ _ => 0)) x = 0
```

And reword `LinearExpr.lean:57-58` to: "`simp` has only `mul_one`, `one_mul`,
`mul_zero`, `zero_mul` and `neg_neg` for `Rat`; it does not close `c + 0 = c`.
`decide` does not evaluate `Rat` arithmetic."

### 5. nit: `m.getD v 0` and `assignmentOf m v` are not joined by a lemma

**Location.** `LinearExpr.lean:651-706` (section `assignmentOf`).

**Evidence.** `unapplyTransformToVarMap` reads values with
`valMap.getD shiftedVar 0` (`TwoPhase.lean:616`, `:620`, `:621`). After
`simp [unapplyTransformToVarMap]` the goal has
`TreeMap.getD valMap pos 0 - TreeMap.getD valMap neg 0` next to
`assignmentOf valMap v` (`Consumers.lean:273`). It closes by `rfl`, but there
is nothing to rewrite with, and a larger goal will not close by `rfl`.

**Change.** Add to the `assignmentOf` section, not `@[simp]` (as a `simp`
lemma it would also rewrite an expression's `getD`, where `coeff` is meant):

```lean
/-- The solver reads a result map with `getD _ 0`; that is `assignmentOf`. -/
theorem getD_zero_eq_assignmentOf (m : VarLitMap) (v : Var) : m.getD v 0 = assignmentOf m v := rfl
```

With it the goal above closes by
`simp [unapplyTransformToVarMap, getD_zero_eq_assignmentOf]`
(`Proposals.lean:197`).

### 6. nit: the two files do not set `autoImplicit false`

**Location.** `MapLemmas.lean:40`, `LinearExpr.lean:61` (the `namespace`
lines).

**Evidence.** `TwoPhase.lean:32` sets `set_option autoImplicit false`; the two
proof files do not, and rely on auto-bound universe names (`Type u`). With the
default settings a misspelt identifier in a theorem statement becomes a new
implicit variable instead of an error, and these statements are what later
branches build on. Nothing is wrong today: both files compile unchanged with
the option set and the universes declared (`AutoImplicit_MapLemmas.lean`,
`AutoImplicit_LinearExpr.lean`: no errors), so the only auto-bound names are
the universes.

**Change.** After `namespace Linear.Simplex` in both files add:

```lean
set_option autoImplicit false

universe u v w x
```
