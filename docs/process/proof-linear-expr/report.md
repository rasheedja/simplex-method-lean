# Report: the linear-expression lemma library

Branch `proof/linear-expr`. The brief is carried out in full: both modules
exist, build with no errors and no warnings from a clean build directory, and
every declaration in them depends on at most `propext`, `Classical.choice`,
`Quot.sound`. No statement of the plan or the review turned out false, and none
was weakened. No git writes were made and the scratch folders were not edited.

## What was produced

| File | Change |
|---|---|
| `Linear/Simplex/Proofs/MapLemmas.lean` | new, 538 lines, 39 theorems: the `Util` stand-ins |
| `Linear/Simplex/Proofs/LinearExpr.lean` | new, 777 lines, 73 theorems and 2 definitions: `coeff` and `evalLinear` |
| `Linear/Simplex/Util.lean` | one sentence added to the docstring of `tableauInDictionaryForm` |
| `Linear.lean` | two import lines |
| `docs/process/proof-linear-expr/impl-check/Axioms.lean` | the `#print axioms` file, and a completeness check |
| `docs/process/proof-linear-expr/impl-check/Usage.lean` | the library applied to the shapes `TwoPhase.lean` writes |
| `docs/process/proof-linear-expr/axioms.out` | output of `Axioms.lean` |

`LinearExpr.lean` imports `SpecSanity` and `MapLemmas`, not `TwoPhase`: nothing
in the library depends on the solver. Neither file opens `SpecSanity`.

The sentence added in `Util.lean`: "A row whose basic variable has coefficient
0 becomes a row of zeros here (in Lean `c / 0 = 0`), where the Haskell throws."

## Deviations from the plan and the review

None changes what a statement says. They are renames, restatements in an
equivalent form, additions, and one omission the review marked optional.

### Renames

| Plan / scratch name | Final name | Why |
|---|---|---|
| `bound` | `keyBound` | asked for by the plan reviewer (round 2): `bound` reads as a variable bound in a library with `lowerBound`, `boundedRange`, `addUpperBound` |
| `lt_bound` | `lt_keyBound` | follows the rename |
| `evalLinear_insert'` | `evalLinear_insert` | scratch name only; plain name, no `open SpecSanity` |
| `evalLinear_emptyc` | `evalLinear_empty` | same |
| `evalLinear_congr_of_coeff_ne_zero` | `evalLinear_congr` | Revision 2 item 5 lists `evalLinear_congr` as the third plain name |
| `evalLinear_add_smul` | `evalLinear_add_mul` | the statement has `+` and `*`, no scalar action |
| `evalLinear_withoutKeys_of_zero` | `evalLinear_withoutKeys_of_assignment_eq_zero` | says which thing is zero |
| `evalLinear_withoutKeys_of_coeff_zero` | `evalLinear_withoutKeys_of_coeff_eq_zero` | same |
| `evalLinear_foldl_combine`, `coeff_foldl_combine` | `evalLinear_foldl_combineVarLitMapSums`, `coeff_foldl_combineVarLitMapSums` | full name of the function |
| `getElem?_foldl_alter` | `getElem?_foldl_alter_add` | it is about one particular `alter` body |
| `foldl_min_mem`, `foldl_min_not_lt` | `foldl_minimumBy_mem`, `foldl_minimumBy_not_lt` | names the function they serve |

### The three names shared with `SpecSanity`

The plain name is the new lemma; the old one is reached as `SpecSanity.<name>`.

| Name | `Linear.Simplex.<name>` (new) | `Linear.Simplex.SpecSanity.<name>` (old) |
|---|---|---|
| `evalLinear_empty` | `evalLinear ∅ x = 0` | `expr.isEmpty → evalLinear expr x = 0` |
| `evalLinear_insert` | `evalLinear (expr.insert v c) x = evalLinear expr x + (c - coeff expr v) * x v`, no hypothesis | needs `var ∉ expr`; right side `coeff * x var + evalLinear expr x` |
| `evalLinear_congr` | agreement where `coeff expr v ≠ 0` | agreement at every key (the new library has this form as `evalLinear_congr_of_mem`) |

A file that opens both `Linear.Simplex` and `Linear.Simplex.SpecSanity` from
outside gets "ambiguous" on these three. Files under `Proofs/` do not open
`SpecSanity`.

### Statements given in a different but equivalent form

- **`getElem?_insertWith_self`.** The `Util` reviewer's scratch states the value
  as `some (match m[k]? with | none => v | some old => f v old)`. The library
  states `some (m[k]?.elim new (f new))`. Same value; no `match` in the
  statement, so `Option.elim_none`/`Option.elim_some` finish it and no
  auxiliary matcher appears in a later goal.
- **`sum_map_single`, `sum_map_eq_of_nodup_of_subset`.** Stated for any `α`
  with `DecidableEq`, not for `Var` only. The scratch versions are the instance
  `α := Var`.
- **`mapAccumLM` "the two equations".** `mapAccumLM_nil` is `= .ok (s, [])`.
  `mapAccumLM_cons` is stated as a nested `match` on `f s x` and on the
  recursive call rather than as a `do` block, so that the error cases are
  visible. The inversion form `mapAccumLM_cons_eq_ok` is as pinned.
- **`evalLinear_eq_sum`.** The review asks for it "as a stated part of the
  library" and the plan says to import `SpecSanity` and not copy. It is made
  available as `export SpecSanity (evalLinear_eq_sum)`: the plain name
  `Linear.Simplex.evalLinear_eq_sum` is the `SpecSanity` declaration itself, so
  there is no fourth clashing pair and opening both namespaces is not ambiguous
  (checked in `Usage.lean`). `SpecSanity.perm_sum_eq` is used qualified and not
  exported, as the round 2 review says.

### Additions beyond the listed deliverables

All small, all in the style of the listed ones.

| Lemma | Why it is there |
|---|---|
| `getElem?_insertWith` (the `if` form) | one lemma for a proof that splits on whether the keys agree; `_self` and `_of_ne` follow from it |
| `mem_insertWith_self` | the inserted key is present |
| `mem_unions_append`, `mem_unions_map` | `collectAllVars` is `unions (l.map f ++ l'.map g)`. Core `simp` does not collapse `∃ s, (∃ a ∈ l, f a = s) ∧ k ∈ s`, so with `mem_unions` alone the statement "`v ∈ collectAllVars objs cs ↔ Mentions objs cs v`" needed manual work. With these two it is `simp [collectAllVars, Mentions]` (`Usage.lean`) |
| `mem_foldl_combineVarLitMapSums`, `coeff_foldl_combineVarLitMapSums`, `evalLinear_foldl_combineVarLitMapSums` | the accumulator forms behind the three `foldVarLitMap` lemmas, kept public |
| `mapAccumLM_nil_eq_ok` | base case to go with `mapAccumLM_cons_eq_ok` |
| `minimumBy_nil`, `minimumBy_cons` | the defining equations, so the section's proofs do not unfold |
| `mem_of_coeff_ne_zero`, `getElem?_eq_some_coeff` | the two directions between a key and its coefficient |
| `evalLinear_eq_sum_keys`, `evalLinear_eq_sum_of_nodup` | the sum over the keys and the plan's duplicate-free-list form; `evalLinear_eq_sum_range` is now a corollary of the latter |
| `evalLinear_insert_of_not_mem`, `evalLinear_erase_of_not_mem` | the fresh-variable cases (`withSlackVar`, `artificialRow`) without arithmetic |
| `evalLinear_congr_of_mem` | key-agreement form, one line from `evalLinear_congr` |
| `evalLinear_zero`, `evalLinear_restrictKeys_of_assignment_eq_zero` | steps of `evalLinear_withoutKeys_of_assignment_eq_zero`, useful on their own |
| `assignmentOf_withoutKeys` | companion of `assignmentOf_restrictKeys` |
| `assignmentOf_insert_eq_update`, `assignmentOf_erase_eq_update` | `assignmentOf` of an edited result map in the shape `evalLinear_update` takes, so `evalLinear expr (assignmentOf (m.insert k c))` is two rewrites (`Usage.lean`) |

### Omitted

- **`computeObjective_eq`.** The review calls it optional (the solver does not
  call `computeObjective`). It would make `LinearExpr.lean` import the solver.
  It is a two-line example in `Usage.lean`.
- **Point 5 of the review** (`shiftVarInMap`, `splitVarInMap`, dictionary
  lookups, the ratio-test order) is not on this branch, as Revision 2 says. The
  two fresh-variable lemmas and the ratio-test instance are re-proved in
  `Usage.lean` against the final names, as a check that the library composes.

### Open choices of the plan, as settled

- `coeff_map` needs `f 0 = 0`; `coeff_map'` is the form without it. The
  counterexample (`f c = c + 1`, `expr = ∅`) is in `Usage.lean`.
- The `map` forms `c * k`, `c / k`, `-c`, `(-c) / k` need no `k ≠ 0`.
- `minimumBy_not_lt` has exactly the hypotheses irreflexive and transitive;
  both counterexamples are in `Usage.lean`.
- `div_nonneg_of_signum_eq` holds for every `c`, including 0.

## Which lemmas are `simp`, and why

The rule: a lemma is `@[simp]` when it has no hypothesis and rewrites an
application of a stand-in, an edited map, or `assignmentOf` of an edited map,
into a statement about the unedited arguments. So the left side is always the
more complex one and `simp` cannot loop on them.

`MapLemmas.lean` (21): `getElem?_insertWith`, `getElem?_insertWith_self`,
`mem_insertWith`, `getElem?_withoutKeys`, `mem_withoutKeys`,
`getElem?_restrictKeys`, `mem_restrictKeys`, `mem_keysSet`, `mem_unions`,
`mem_unions_append`, `mem_unions_map`, `mem_combineVarLitMapSums`,
`mem_foldVarLitMap`, `mapAccumL_nil`, `length_mapAccumL`, `mapAccumLM_nil`,
`minimumBy_nil`, `minimumBy_eq_none_iff`, `signum_eq_zero_iff`,
`signum_eq_one_iff`, `signum_eq_neg_one_iff`.

`LinearExpr.lean` (27): `coeff_empty`, `coeff_insert`, `coeff_erase`,
`coeff_filter`, `coeff_alter`, `coeff_insertWith_add`, `coeff_withoutKeys`,
`coeff_restrictKeys`, `coeff_combineVarLitMapSums`, `coeff_foldVarLitMap`,
`evalLinear_empty`, `evalLinear_singleton`, `evalLinear_insert`,
`evalLinear_erase`, `evalLinear_map_mul_left`, `evalLinear_map_mul_right`,
`evalLinear_map_div`, `evalLinear_map_neg`, `evalLinear_map_neg_div`,
`evalLinear_combineVarLitMapSums`, `evalLinear_foldVarLitMap`,
`evalLinear_insertWith_add`, `assignmentOf_empty`, `assignmentOf_insert`,
`assignmentOf_erase`, `assignmentOf_restrictKeys`, `assignmentOf_withoutKeys`.

Three have priority `high`, each because a more general `simp` lemma matches
the same term and would give a worse result: `evalLinear_singleton` over
`evalLinear_insert` (which would leave `0 + (c - 0) * x v`, and `simp` has no
`Rat` arithmetic to clean it), and `mem_unions_append`, `mem_unions_map` over
`mem_unions`.

Not `simp`, with the reason:

- a hypothesis `simp` cannot discharge: `coeff_map`, `evalLinear_map_of_linear`,
  every `_of_…` lemma, `getElem?_insertWith_of_ne`, `minimumBy_mem`,
  `minimumBy_not_lt`, `length_of_mapAccumLM_eq_ok`, the two
  `minKey?_filter_eq_*`;
- the right side is not simpler: `coeff_map'` (a membership test),
  `getElem?_combineVarLitMapSums` and `mapAccumLM_cons` (a `match`),
  `mapAccumL_cons` and `mapAccumL_append` (the recursive call is repeated),
  `signum_eq_signum_iff` (a three-way disjunction), the two `_eq_ok`
  inversions (an existential);
- they unfold rather than simplify: `coeff_eq_getElem?_getD`,
  `evalLinear_eq_sum*`, `assignmentOf_eq_coeff`, `minimumBy_cons`;
- no canonical direction: `evalLinear_withoutKeys_add_restrictKeys`, the four
  coefficientwise lemmas, `evalLinear_congr*`;
- the left side is a lambda that must match literally: `evalLinear_add_mul`,
  `evalLinear_update`, the two `_eq_update` lemmas.

Two things a user of the `simp` set should know:

- The `evalLinear_map_*` lemmas match the lambda as the solver writes it. A
  `map` with a named function (`pivotEnteringRow` has one) needs the name
  unfolded first, or `evalLinear_map_of_linear`.
- `simp` with these lemmas ends in `Rat` arithmetic, often with an
  `if k = v`. That goal is for `grind`.
  `coeff_insert`, `coeff_erase` and the `assignmentOf` forms write the test as
  `k = v` (edited key first, as `Std`'s `getD_insert`); `evalLinear_update` and
  the `_eq_update` lemmas write `v = w` (bound variable first).

## What was hard

Nothing blocked. The reviewer's scratch proofs carried over almost unchanged;
the work was organisation, names, generality, `simp` attributes and replacing
every bare `simp` by `simp only [...]`, `rw` or a term. Both library files now
contain no bare `simp`. The points that cost a compile round:

- `if_pos` and `if_neg` are deprecated in this toolchain. The proofs use
  `simp only [h, ↓reduceIte]`.
- `rw [TreeSet.mem_iff_contains]` under an `if k ∈ ks` fails with "motive is
  not type correct" (the `Decidable` instance depends on the proposition).
  `simp only` does it.
- `mapAccumLM_cons` in `match` form is not closed by `rfl` after `cases`; the
  inner `match` has to be restated with `show` first. `mapAccumLM_cons_eq_ok`
  is proved from the definition, as in the scratch, not through
  `mapAccumLM_cons`.
- The unused-`simp`-argument linter makes one `simp only [...]` after
  `cases … <;> cases …` impractical when the branches need different lemmas, so
  those proofs name each case.
- `unions` over a mapped list (see `mem_unions_map` above) was found only by
  writing the `collectAllVars` example; it is the one gap the usage check
  exposed.

During the runs `nix` printed "error (ignored): SQLite database … eval-cache …
is busy" a few times. It is `nix`'s evaluation cache being held by another
process; the commands ran normally.

## Every theorem, with its final statement

Copied from the source. Each has a doc comment there saying what it is for.
All are in `namespace Linear.Simplex` with `open Std`. A `variable` line gives
the binders of the lemmas that follow it in the same block.

### `Linear/Simplex/Proofs/MapLemmas.lean` (39 theorems)

**`insertWith`**

```lean
variable {α : Type u} {β : Type v} {cmp : α → α → Ordering} [TransCmp cmp]
@[simp] theorem getElem?_insertWith (f : β → β → β) (k k' : α) (new : β) (m : TreeMap α β cmp) :
    (insertWith f k new m)[k']?
      = if cmp k k' = .eq then some (m[k]?.elim new (f new)) else m[k']?
@[simp] theorem getElem?_insertWith_self (f : β → β → β) (k : α) (new : β) (m : TreeMap α β cmp) :
    (insertWith f k new m)[k]? = some (m[k]?.elim new (f new))
theorem getElem?_insertWith_of_ne (f : β → β → β) (k k' : α) (new : β) (m : TreeMap α β cmp)
    (h : cmp k k' ≠ .eq) : (insertWith f k new m)[k']? = m[k']?
@[simp] theorem mem_insertWith (f : β → β → β) (k k' : α) (new : β) (m : TreeMap α β cmp) :
    k' ∈ insertWith f k new m ↔ cmp k k' = .eq ∨ k' ∈ m
theorem mem_insertWith_self (f : β → β → β) (k : α) (new : β) (m : TreeMap α β cmp) :
    k ∈ insertWith f k new m
```

**`withoutKeys` and `restrictKeys`**

```lean
variable {α : Type u} {β : Type v} {cmp : α → α → Ordering} [TransCmp cmp] [LawfulEqCmp cmp]
@[simp] theorem getElem?_withoutKeys (m : TreeMap α β cmp) (ks : TreeSet α cmp) (k : α) :
    (withoutKeys m ks)[k]? = if k ∈ ks then none else m[k]?
@[simp] theorem mem_withoutKeys (m : TreeMap α β cmp) (ks : TreeSet α cmp) (k : α) :
    k ∈ withoutKeys m ks ↔ k ∈ m ∧ k ∉ ks
@[simp] theorem getElem?_restrictKeys (m : TreeMap α β cmp) (ks : TreeSet α cmp) (k : α) :
    (restrictKeys m ks)[k]? = if k ∈ ks then m[k]? else none
@[simp] theorem mem_restrictKeys (m : TreeMap α β cmp) (ks : TreeSet α cmp) (k : α) :
    k ∈ restrictKeys m ks ↔ k ∈ m ∧ k ∈ ks
```

**`keysSet` and `unions`**

```lean
@[simp] theorem mem_keysSet {β : Type v} (m : TreeMap Var β) (k : Var) : k ∈ keysSet m ↔ k ∈ m
@[simp] theorem mem_unions (ss : List (TreeSet Var compare)) (k : Var) :
    k ∈ unions ss ↔ ∃ s ∈ ss, k ∈ s
@[simp high] theorem mem_unions_append (ss tt : List (TreeSet Var compare)) (k : Var) :
    k ∈ unions (ss ++ tt) ↔ k ∈ unions ss ∨ k ∈ unions tt
@[simp high] theorem mem_unions_map {γ : Type u} (l : List γ) (f : γ → TreeSet Var compare)
    (k : Var) : k ∈ unions (l.map f) ↔ ∃ a ∈ l, k ∈ f a
```

**`combineVarLitMapSums` and `foldVarLitMap`**

```lean
theorem getElem?_foldl_alter_add (l : List (Var × SimplexNum)) (a : VarLitMap) (k : Var)
    (hd : l.Pairwise (fun p q => ¬ compare p.1 q.1 = .eq)) :
    (l.foldl
        (fun acc p => acc.alter p.1 (fun | none => some p.2 | some old => some (old + p.2))) a)[k]?
      = match a[k]?, l.find? (compare ·.1 k == .eq) with
        | x, none => x
        | none, some p => some p.2
        | some x, some p => some (x + p.2)
theorem getElem?_combineVarLitMapSums (a b : VarLitMapSum) (k : Var) :
    (combineVarLitMapSums a b)[k]?
      = match a[k]?, b[k]? with
        | x, none => x
        | none, some y => some y
        | some x, some y => some (x + y)
@[simp] theorem mem_combineVarLitMapSums (a b : VarLitMapSum) (k : Var) :
    k ∈ combineVarLitMapSums a b ↔ k ∈ a ∨ k ∈ b
theorem mem_foldl_combineVarLitMapSums (ms : List VarLitMap) (init : VarLitMap) (k : Var) :
    k ∈ ms.foldl combineVarLitMapSums init ↔ k ∈ init ∨ ∃ m ∈ ms, k ∈ m
@[simp] theorem mem_foldVarLitMap (ms : List VarLitMap) (k : Var) :
    k ∈ foldVarLitMap ms ↔ ∃ m ∈ ms, k ∈ m
```

**`mapAccumL`**

```lean
variable {σ : Type u} {α : Type v} {β : Type w}
@[simp] theorem mapAccumL_nil (f : σ → α → σ × β) (s : σ) : mapAccumL f s [] = (s, [])
theorem mapAccumL_cons (f : σ → α → σ × β) (s : σ) (x : α) (xs : List α) :
    mapAccumL f s (x :: xs)
      = ((mapAccumL f (f s x).1 xs).1, (f s x).2 :: (mapAccumL f (f s x).1 xs).2)
@[simp] theorem length_mapAccumL (f : σ → α → σ × β) (s : σ) (xs : List α) :
    (mapAccumL f s xs).2.length = xs.length
theorem mapAccumL_append (f : σ → α → σ × β) (s : σ) (xs ys : List α) :
    mapAccumL f s (xs ++ ys)
      = ((mapAccumL f (mapAccumL f s xs).1 ys).1,
         (mapAccumL f s xs).2 ++ (mapAccumL f (mapAccumL f s xs).1 ys).2)
```

**`mapAccumLM` in `Except`**

```lean
variable {ε : Type u} {σ : Type v} {α : Type w} {β : Type x}
@[simp] theorem mapAccumLM_nil (f : σ → α → Except ε (σ × β)) (s : σ) :
    mapAccumLM f s [] = .ok (s, [])
theorem mapAccumLM_cons (f : σ → α → Except ε (σ × β)) (s : σ) (x : α) (xs : List α) :
    mapAccumLM f s (x :: xs)
      = match f s x with
        | .error e => .error e
        | .ok (s', y) =>
          match mapAccumLM f s' xs with
          | .error e => .error e
          | .ok (s'', ys) => .ok (s'', y :: ys)
theorem mapAccumLM_nil_eq_ok (f : σ → α → Except ε (σ × β)) (s s' : σ) (ys : List β) :
    mapAccumLM f s [] = .ok (s', ys) ↔ s' = s ∧ ys = []
theorem mapAccumLM_cons_eq_ok (f : σ → α → Except ε (σ × β)) (s s'' : σ) (x : α)
    (xs : List α) (ys : List β) :
    mapAccumLM f s (x :: xs) = .ok (s'', ys) ↔
      ∃ s' y ys', f s x = .ok (s', y) ∧ mapAccumLM f s' xs = .ok (s'', ys') ∧ ys = y :: ys'
theorem length_of_mapAccumLM_eq_ok (f : σ → α → Except ε (σ × β)) (s s' : σ)
    (xs : List α) (ys : List β) (h : mapAccumLM f s xs = .ok (s', ys)) : ys.length = xs.length
```

**`minimumBy`**

```lean
variable {α : Type u}
@[simp] theorem minimumBy_nil (lt : α → α → Bool) : minimumBy lt [] = none
theorem minimumBy_cons (lt : α → α → Bool) (x : α) (xs : List α) :
    minimumBy lt (x :: xs) = some (xs.foldl (fun best y => if lt y best then y else best) x)
@[simp] theorem minimumBy_eq_none_iff (lt : α → α → Bool) (xs : List α) :
    minimumBy lt xs = none ↔ xs = []
theorem foldl_minimumBy_mem (lt : α → α → Bool) (ys : List α) (b : α) :
    ys.foldl (fun best y => if lt y best then y else best) b ∈ b :: ys
theorem minimumBy_mem (lt : α → α → Bool) (xs : List α) (m : α)
    (h : minimumBy lt xs = some m) : m ∈ xs
theorem foldl_minimumBy_not_lt (lt : α → α → Bool) (hirr : ∀ a, lt a a = false)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (ys seen : List α) (b : α) (hb : ∀ z ∈ seen, lt z b = false) (hbs : b ∈ seen) :
    ∀ z ∈ seen ++ ys, lt z (ys.foldl (fun best y => if lt y best then y else best) b) = false
theorem minimumBy_not_lt (lt : α → α → Bool) (hirr : ∀ a, lt a a = false)
    (htrans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (xs : List α) (m : α) (h : minimumBy lt xs = some m) : ∀ y ∈ xs, lt y m = false
```

**`signum`**

```lean
@[simp] theorem signum_eq_zero_iff (q : SimplexNum) : signum q = 0 ↔ q = 0
@[simp] theorem signum_eq_one_iff (q : SimplexNum) : signum q = 1 ↔ 0 < q
@[simp] theorem signum_eq_neg_one_iff (q : SimplexNum) : signum q = -1 ↔ q < 0
theorem signum_eq_signum_iff (a b : SimplexNum) :
    signum a = signum b ↔ (a < 0 ∧ b < 0) ∨ (a = 0 ∧ b = 0) ∨ (0 < a ∧ 0 < b)
theorem div_nonneg_of_signum_eq (c r : SimplexNum) (h : ¬(r ≠ 0 ∧ signum c ≠ signum r)) :
    0 ≤ r / c
```

### `Linear/Simplex/Proofs/LinearExpr.lean` (73 theorems, 2 definitions, 1 export)

**Sums of rationals over a list**

```lean
variable {α : Type u}
theorem sum_map_add (l : List α) (f g : α → SimplexNum) :
    (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum
theorem sum_map_mul_left (l : List α) (k : SimplexNum) (f : α → SimplexNum) :
    (l.map (fun a => k * f a)).sum = k * (l.map f).sum
theorem sum_map_eq_zero (l : List α) (f : α → SimplexNum) (h : ∀ a ∈ l, f a = 0) :
    (l.map f).sum = 0
theorem sum_map_single [DecidableEq α] (l : List α) (hnd : l.Nodup) (w : α) (hw : w ∈ l)
    (c : SimplexNum) : (l.map (fun a => if a = w then c else 0)).sum = c
theorem sum_map_eq_of_nodup_of_subset [DecidableEq α] (keys vars : List α) (f : α → SimplexNum)
    (hk : keys.Nodup) (hv : vars.Nodup) (hsub : ∀ k ∈ keys, k ∈ vars)
    (hz : ∀ v ∈ vars, v ∉ keys → f v = 0) : (vars.map f).sum = (keys.map f).sum
```

**`coeff`: the coefficient function**

```lean
def coeff (expr : VarLitMapSum) (var : Var) : SimplexNum
theorem coeff_eq_getElem?_getD (expr : VarLitMapSum) (v : Var) : coeff expr v = expr[v]?.getD 0
theorem coeff_of_getElem?_eq_some {expr : VarLitMapSum} {v : Var} {c : SimplexNum}
    (h : expr[v]? = some c) : coeff expr v = c
theorem coeff_of_getElem?_eq_none {expr : VarLitMapSum} {v : Var}
    (h : expr[v]? = none) : coeff expr v = 0
theorem coeff_of_not_mem {expr : VarLitMapSum} {v : Var} (h : v ∉ expr) : coeff expr v = 0
theorem mem_of_coeff_ne_zero {expr : VarLitMapSum} {v : Var} (h : coeff expr v ≠ 0) : v ∈ expr
theorem getElem?_eq_some_coeff {expr : VarLitMapSum} {v : Var} (h : v ∈ expr) :
    expr[v]? = some (coeff expr v)
```

**`coeff` of each edit**

```lean
@[simp] theorem coeff_empty (v : Var) : coeff ∅ v = 0
@[simp] theorem coeff_insert (expr : VarLitMapSum) (k v : Var) (c : SimplexNum) :
    coeff (expr.insert k c) v = if k = v then c else coeff expr v
@[simp] theorem coeff_erase (expr : VarLitMapSum) (k v : Var) :
    coeff (expr.erase k) v = if k = v then 0 else coeff expr v
theorem coeff_map (expr : VarLitMapSum) (f : SimplexNum → SimplexNum) (hf : f 0 = 0) (v : Var) :
    coeff (expr.map (fun _ c => f c)) v = f (coeff expr v)
theorem coeff_map' (expr : VarLitMapSum) (f : SimplexNum → SimplexNum) (v : Var) :
    coeff (expr.map (fun _ c => f c)) v = if v ∈ expr then f (coeff expr v) else 0
@[simp] theorem coeff_filter (expr : VarLitMapSum) (p : Var → SimplexNum → Bool) (v : Var) :
    coeff (expr.filter p) v = if p v (coeff expr v) then coeff expr v else 0
@[simp] theorem coeff_alter (expr : VarLitMapSum) (k v : Var)
    (f : Option SimplexNum → Option SimplexNum) :
    coeff (expr.alter k f) v = if k = v then (f expr[k]?).getD 0 else coeff expr v
@[simp] theorem coeff_insertWith_add (expr : VarLitMapSum) (k v : Var) (c : SimplexNum) :
    coeff (insertWith (· + ·) k c expr) v = coeff expr v + if k = v then c else 0
@[simp] theorem coeff_withoutKeys (expr : VarLitMapSum) (ks : TreeSet Var) (v : Var) :
    coeff (withoutKeys expr ks) v = if v ∈ ks then 0 else coeff expr v
@[simp] theorem coeff_restrictKeys (expr : VarLitMapSum) (ks : TreeSet Var) (v : Var) :
    coeff (restrictKeys expr ks) v = if v ∈ ks then coeff expr v else 0
@[simp] theorem coeff_combineVarLitMapSums (a b : VarLitMapSum) (v : Var) :
    coeff (combineVarLitMapSums a b) v = coeff a v + coeff b v
theorem coeff_foldl_combineVarLitMapSums (ms : List VarLitMap) (init : VarLitMap) (v : Var) :
    coeff (ms.foldl combineVarLitMapSums init) v = coeff init v + (ms.map (coeff · v)).sum
@[simp] theorem coeff_foldVarLitMap (ms : List VarLitMap) (v : Var) :
    coeff (foldVarLitMap ms) v = (ms.map (coeff · v)).sum
```

**The spine: `evalLinear` as a sum of `coeff * x`**

```lean
export SpecSanity (evalLinear_eq_sum)
theorem evalLinear_eq_sum_keys (expr : VarLitMapSum) (x : Assignment) :
    evalLinear expr x = (expr.keys.map (fun v => coeff expr v * x v)).sum
theorem evalLinear_eq_sum_of_nodup (expr : VarLitMapSum) (x : Assignment) (vars : List Var)
    (hv : vars.Nodup) (hsub : ∀ k, k ∈ expr → k ∈ vars) :
    evalLinear expr x = (vars.map (fun v => coeff expr v * x v)).sum
theorem le_foldl_max (l : List Nat) (i : Nat) : i ≤ l.foldl max i
theorem le_foldl_max_of_mem (l : List Nat) (k init : Nat) (h : k ∈ l) : k ≤ l.foldl max init
def keyBound (expr : VarLitMapSum) : Nat
theorem lt_keyBound (expr : VarLitMapSum) (k : Var) (h : k ∈ expr) : k < keyBound expr
theorem evalLinear_eq_sum_range (expr : VarLitMapSum) (x : Assignment) (n : Nat)
    (hn : keyBound expr ≤ n) :
    evalLinear expr x = ((List.range n).map (fun v => coeff expr v * x v)).sum
```

**The coefficientwise lemmas**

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
@[simp] theorem evalLinear_empty (x : Assignment) : evalLinear ∅ x = 0
theorem evalLinear_eq_zero_of_coeff (expr : VarLitMapSum) (x : Assignment)
    (h : ∀ v, coeff expr v = 0) : evalLinear expr x = 0
```

**The value under each edit**

```lean
@[simp high] theorem evalLinear_singleton (v : Var) (c : SimplexNum) (x : Assignment) :
    evalLinear ((∅ : VarLitMapSum).insert v c) x = c * x v
@[simp] theorem evalLinear_insert (expr : VarLitMapSum) (v : Var) (c : SimplexNum)
    (x : Assignment) :
    evalLinear (expr.insert v c) x = evalLinear expr x + (c - coeff expr v) * x v
theorem evalLinear_insert_of_not_mem (expr : VarLitMapSum) (v : Var) (c : SimplexNum)
    (x : Assignment) (h : v ∉ expr) :
    evalLinear (expr.insert v c) x = evalLinear expr x + c * x v
@[simp] theorem evalLinear_erase (expr : VarLitMapSum) (v : Var) (x : Assignment) :
    evalLinear (expr.erase v) x = evalLinear expr x - coeff expr v * x v
theorem evalLinear_erase_of_not_mem (expr : VarLitMapSum) (v : Var) (x : Assignment)
    (h : v ∉ expr) : evalLinear (expr.erase v) x = evalLinear expr x
theorem evalLinear_map_of_linear (expr : VarLitMapSum) (f : SimplexNum → SimplexNum)
    (k : SimplexNum) (hf : ∀ c, f c = k * c) (x : Assignment) :
    evalLinear (expr.map (fun _ c => f c)) x = k * evalLinear expr x
@[simp] theorem evalLinear_map_mul_left (expr : VarLitMapSum) (k : SimplexNum) (x : Assignment) :
    evalLinear (expr.map (fun _ c => k * c)) x = k * evalLinear expr x
@[simp] theorem evalLinear_map_mul_right (expr : VarLitMapSum) (k : SimplexNum) (x : Assignment) :
    evalLinear (expr.map (fun _ c => c * k)) x = evalLinear expr x * k
@[simp] theorem evalLinear_map_div (expr : VarLitMapSum) (k : SimplexNum) (x : Assignment) :
    evalLinear (expr.map (fun _ c => c / k)) x = evalLinear expr x / k
@[simp] theorem evalLinear_map_neg (expr : VarLitMapSum) (x : Assignment) :
    evalLinear (expr.map (fun _ c => -c)) x = -evalLinear expr x
@[simp] theorem evalLinear_map_neg_div (expr : VarLitMapSum) (k : SimplexNum) (x : Assignment) :
    evalLinear (expr.map (fun _ c => (-c) / k)) x = -evalLinear expr x / k
@[simp] theorem evalLinear_combineVarLitMapSums (a b : VarLitMapSum) (x : Assignment) :
    evalLinear (combineVarLitMapSums a b) x = evalLinear a x + evalLinear b x
theorem evalLinear_foldl_combineVarLitMapSums (ms : List VarLitMap) (init : VarLitMap)
    (x : Assignment) :
    evalLinear (ms.foldl combineVarLitMapSums init) x
      = evalLinear init x + (ms.map (evalLinear · x)).sum
@[simp] theorem evalLinear_foldVarLitMap (ms : List VarLitMap) (x : Assignment) :
    evalLinear (foldVarLitMap ms) x = (ms.map (evalLinear · x)).sum
@[simp] theorem evalLinear_insertWith_add (expr : VarLitMapSum) (v : Var) (c : SimplexNum)
    (x : Assignment) :
    evalLinear (insertWith (· + ·) v c expr) x = evalLinear expr x + c * x v
theorem evalLinear_withoutKeys_add_restrictKeys (expr : VarLitMapSum) (ks : TreeSet Var)
    (x : Assignment) :
    evalLinear expr x = evalLinear (withoutKeys expr ks) x + evalLinear (restrictKeys expr ks) x
theorem evalLinear_withoutKeys_of_coeff_eq_zero (expr : VarLitMapSum) (ks : TreeSet Var)
    (x : Assignment) (h : ∀ v ∈ ks, coeff expr v = 0) :
    evalLinear (withoutKeys expr ks) x = evalLinear expr x
```

**The value under a change of assignment**

```lean
theorem evalLinear_congr (expr : VarLitMapSum) (x y : Assignment)
    (h : ∀ v, coeff expr v ≠ 0 → x v = y v) : evalLinear expr x = evalLinear expr y
theorem evalLinear_congr_of_mem (expr : VarLitMapSum) (x y : Assignment)
    (h : ∀ v, v ∈ expr → x v = y v) : evalLinear expr x = evalLinear expr y
theorem evalLinear_zero (expr : VarLitMapSum) : evalLinear expr (fun _ => 0) = 0
theorem evalLinear_restrictKeys_of_assignment_eq_zero (expr : VarLitMapSum) (ks : TreeSet Var)
    (x : Assignment) (h : ∀ v ∈ ks, x v = 0) : evalLinear (restrictKeys expr ks) x = 0
theorem evalLinear_withoutKeys_of_assignment_eq_zero (expr : VarLitMapSum) (ks : TreeSet Var)
    (x : Assignment) (h : ∀ v ∈ ks, x v = 0) :
    evalLinear (withoutKeys expr ks) x = evalLinear expr x
theorem evalLinear_add_mul (expr : VarLitMapSum) (x d : Assignment) (t : SimplexNum) :
    evalLinear expr (fun v => x v + t * d v) = evalLinear expr x + t * evalLinear expr d
theorem evalLinear_update (expr : VarLitMapSum) (x : Assignment) (w : Var) (a : SimplexNum) :
    evalLinear expr (fun v => if v = w then a else x v)
      = evalLinear expr x + coeff expr w * (a - x w)
theorem evalLinear_update_of_not_mem (expr : VarLitMapSum) (x : Assignment) (w : Var)
    (a : SimplexNum) (hw : w ∉ expr) :
    evalLinear expr (fun v => if v = w then a else x v) = evalLinear expr x
```

**`assignmentOf`**

```lean
theorem assignmentOf_eq_coeff (m : VarLitMap) : assignmentOf m = coeff m
@[simp] theorem assignmentOf_empty (v : Var) : assignmentOf ∅ v = 0
@[simp] theorem assignmentOf_insert (m : VarLitMap) (k v : Var) (c : SimplexNum) :
    assignmentOf (m.insert k c) v = if k = v then c else assignmentOf m v
@[simp] theorem assignmentOf_erase (m : VarLitMap) (k v : Var) :
    assignmentOf (m.erase k) v = if k = v then 0 else assignmentOf m v
@[simp] theorem assignmentOf_restrictKeys (m : VarLitMap) (ks : TreeSet Var) (v : Var) :
    assignmentOf (restrictKeys m ks) v = if v ∈ ks then assignmentOf m v else 0
@[simp] theorem assignmentOf_withoutKeys (m : VarLitMap) (ks : TreeSet Var) (v : Var) :
    assignmentOf (withoutKeys m ks) v = if v ∈ ks then 0 else assignmentOf m v
theorem assignmentOf_insert_eq_update (m : VarLitMap) (k : Var) (c : SimplexNum) :
    assignmentOf (m.insert k c) = fun v => if v = k then c else assignmentOf m v
theorem assignmentOf_erase_eq_update (m : VarLitMap) (k : Var) :
    assignmentOf (m.erase k) = fun v => if v = k then 0 else assignmentOf m v
```

**Folds and tests over the entries of an expression**

```lean
theorem foldr_eq_add_evalLinear {σ : Type u} (expr : VarLitMapSum)
    (step : Var → SimplexNum → σ → σ) (init : σ) (val : σ → SimplexNum) (g : Assignment)
    (hstep : ∀ v c acc, val (step v c acc) = val acc + c * g v) :
    val (expr.foldr step init) = val init + evalLinear expr g
theorem toList_all_eq_zero_iff (expr : VarLitMapSum) :
    expr.toList.all (fun entry => entry.2 == 0) = true ↔ ∀ v, coeff expr v = 0
theorem minKey?_filter_eq_some (expr : VarLitMapSum) (p : Var → SimplexNum → Bool) (k : Var)
    (h : (expr.filter p).minKey? = some k) : ∃ c, expr[k]? = some c ∧ p k c = true
theorem minKey?_filter_eq_none (expr : VarLitMapSum) (p : Var → SimplexNum → Bool)
    (h : (expr.filter p).minKey? = none) (k : Var) (c : SimplexNum) (hc : expr[k]? = some c) :
    p k c = false
```

## Verification

Run from the worktree root, in this order, after the last edit to any file
under `Linear/`.

| Check | Result |
|---|---|
| 1. Clean build directory | done (`.lake/` is git-ignored and holds only `build/`) |
| 2. Default target | `Build completed successfully (18 jobs)`; no errors, no warnings |
| 3. Test target | `Build completed successfully (18 jobs)`; no errors, no warnings |
| 4. Forbidden words, whole-word, in `Linear/` and `Linear.lean` | no hits (grep exit 1) |
| 5. Axioms | exit 0; see below |
| 6. Usage check | exit 0, no output |

```sh
rm -rf .lake/build                                                             # 1
nix develop -c lake build                                                      # 2
nix develop -c lake build Test                                                 # 3
grep -rnwE "sorry|axiom|native_decide|unsafe|partial" Linear/ Linear.lean      # 4
nix develop -c lake env lean docs/process/proof-linear-expr/impl-check/Axioms.lean \
  > docs/process/proof-linear-expr/axioms.out 2>/dev/null                      # 5
nix develop -c lake env lean docs/process/proof-linear-expr/impl-check/Usage.lean   # 6
```

In command 5, Lean writes its messages, errors included, to standard output;
standard error carries only `nix`'s messages, which is why it is dropped.

The only messages in either build were `nix`'s own ("fetching git input",
"Git tree is dirty", the cache message above); Lean and Lake printed no warning.

`axioms.out` has one `#print axioms` result for each of the 112 theorems and
the 2 definitions (114 results; the list in `Axioms.lean` is generated from the
`theorem` and `def` lines of the two files):

| Axioms | Declarations |
|---|---|
| `propext`, `Classical.choice`, `Quot.sound` | 96 |
| `propext` | 6 |
| none | 12 |

Its last two lines are the completeness check, which walks every declaration
Lean recorded for the two modules, auxiliary ones included, and fails if one
depends on any other axiom:

```
checked 223 theorems and 15 other declarations of the two modules
all depend on at most propext, Classical.choice, Quot.sound
```

`git status --short` at the end:

```
 M Linear.lean
 M Linear/Simplex/Util.lean
?? Linear/Simplex/Proofs/
?? docs/process/proof-linear-expr/
```

Nothing is staged or committed.

---

# Fix round 1

Carries out `fix-brief-round1.md`: all six findings of `review-round1.md`
(reviewed commit a7cfde0) are applied as the review proposes. 13 lemmas are
added, 5 of them `@[simp]`; both files set `autoImplicit false`; no existing
statement changed. Everything above this line describes the library as it was
at a7cfde0; the counts are now:

| File | Theorems | `@[simp]` |
|---|---|---|
| `MapLemmas.lean` | 42 (was 39) | 24 (was 21) |
| `LinearExpr.lean` | 83 (was 73), and the 2 definitions | 29 (was 27) |

No git writes were made.

## Added lemmas

Statements are copied from the source and are the review's, word for word.
Each has a doc comment in the style of its section.

### Finding 1: the `m[k]` companions (`MapLemmas.lean`)

In the sections `insertWith` and `withoutKeys` and `restrictKeys`, each after
the lookup lemma it accompanies. All three are `@[simp]`.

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

The module doc's `simp` rule said "no hypothesis". It now says why these three
are `simp` all the same: the hypothesis is the membership proof that `m[k]`
carries, not a side condition.

### Finding 2: signs (`LinearExpr.lean`)

The three list-sum lemmas are in "Sums of rationals over a list".

```lean
theorem sum_map_neg (l : List α) (f : α → SimplexNum) :
    (l.map (fun a => -f a)).sum = -(l.map f).sum
theorem sum_map_nonneg (l : List α) (f : α → SimplexNum) (h : ∀ a ∈ l, 0 ≤ f a) :
    0 ≤ (l.map f).sum
theorem sum_map_eq_zero_iff_of_nonneg (l : List α) (f : α → SimplexNum)
    (h : ∀ a ∈ l, 0 ≤ f a) : (l.map f).sum = 0 ↔ ∀ a ∈ l, f a = 0
```

The two about a value are at the end of "The coefficientwise lemmas", next to
`evalLinear_eq_zero_of_coeff`: that section is where a pointwise fact becomes
a fact about the value, and its introduction now says so for signs.

```lean
theorem evalLinear_nonneg (expr : VarLitMapSum) (x : Assignment)
    (h : ∀ v, 0 ≤ coeff expr v * x v) : 0 ≤ evalLinear expr x
theorem evalLinear_nonpos (expr : VarLitMapSum) (x : Assignment)
    (h : ∀ v, coeff expr v * x v ≤ 0) : evalLinear expr x ≤ 0
```

### Finding 3: the `coeff` forms of the `minKey?` lemmas (`LinearExpr.lean`)

After the two existing lemmas, which are kept.

```lean
theorem minKey?_filter_eq_some_coeff (expr : VarLitMapSum) (p : Var → SimplexNum → Bool) (k : Var)
    (h : (expr.filter p).minKey? = some k) : k ∈ expr ∧ p k (coeff expr k) = true
theorem coeff_eq_zero_of_minKey?_filter_eq_none (expr : VarLitMapSum)
    (p : Var → SimplexNum → Bool) (h : (expr.filter p).minKey? = none) (v : Var)
    (hp : p v (coeff expr v) = true) : coeff expr v = 0
```

### Finding 4: `map` lambdas that `simp` has already simplified (`LinearExpr.lean`)

After `evalLinear_map_neg_div`. Both are `@[simp]`.

```lean
@[simp] theorem evalLinear_map_id (expr : VarLitMapSum) (x : Assignment) :
    evalLinear (expr.map (fun _ c => c)) x = evalLinear expr x
@[simp] theorem evalLinear_map_zero (expr : VarLitMapSum) (x : Assignment) :
    evalLinear (expr.map (fun _ _ => 0)) x = 0
```

The module doc's last convention is reworded as the review gives it: "`simp`
has only `mul_one`, `one_mul`, `mul_zero`, `zero_mul` and `neg_neg` for `Rat`;
it does not close `c + 0 = c`. `decide` does not evaluate `Rat` arithmetic."
The same claim in this report ("`simp` has no `Rat` arithmetic", under "Which
lemmas are `simp`") is corrected by that sentence.

### Finding 5: `getD _ 0` and `assignmentOf` (`LinearExpr.lean`)

In the `assignmentOf` section, after `assignmentOf_eq_coeff`. Not `@[simp]`,
as the review says: as a `simp` lemma it would also rewrite the `getD` of an
expression, where `coeff` is meant.

```lean
theorem getD_zero_eq_assignmentOf (m : VarLitMap) (v : Var) : m.getD v 0 = assignmentOf m v
```

### Finding 6: `autoImplicit false`

After `namespace Linear.Simplex` in both files:

```lean
set_option autoImplicit false

universe u v w x
```

Both files compiled with it unchanged; the universes were the only auto-bound
names.

## Where this differs from the review's text

Nothing in a statement. Three things in how it was done:

- **`evalLinear_nonpos` is proved from the spine**, with `sum_map_nonneg` and
  `sum_map_neg`, not through `evalLinear_map_neg` as in `Proposals.lean`. That
  lets it sit beside `evalLinear_nonneg` instead of after the `map` lemmas.
  The statement is the review's.
- **`sum_map_neg`** is the review's optional lemma; the brief lists it, so it
  is in.
- **`impl-check/Axioms.lean` was edited**, although the brief says nothing
  outside the two library files is to be edited. Its list of `#print axioms`
  lines is generated from the `theorem` and `def` lines of the two files, and
  regenerating `axioms.out` with a line for each new lemma needs the 13 new
  lines there. Only that generated list changed (13 lines added). No other
  file outside the two library files was touched, apart from `axioms.out`,
  this report and `fix-round1.done`.

## Checks

- The goals the review recorded as stuck now close with bare `simp`: the three
  lookups of finding 1, the three `map` goals of finding 4, and the
  `unapplyTransformToVarMap` goal of finding 5 with
  `getD_zero_eq_assignmentOf`. Optimality (`evalLinear expr y ≤ 0` for
  `y ≥ 0` when no variable can enter) is five lines from `evalLinear_nonpos`
  and `coeff_eq_zero_of_minKey?_filter_eq_none`. These were run as a scratch
  file outside the repository, with the reviewer's own examples.
- `review-scratch/Statements.lean` and `Consumers.lean` still give no errors
  and no warnings.
- `review-scratch/SimpSet.lean` now reports 7 errors, all "the tactic provided
  to `fail_if_success` succeeded": lines 92, 99, 104 (finding 1) and 140, 144,
  148, 152 (finding 4). Those are the reviewer's recorded negative results,
  which the fix removes. The file was not edited.
- `impl-check/Usage.lean`: exit 0, no output.

## Verification

Same commands and order as in "Verification" above, after the last edit to a
file under `Linear/`.

| Check | Result |
|---|---|
| 1. Clean build directory (`rm -rf .lake/build`) | done |
| 2. `nix develop -c lake build` | `Build completed successfully (18 jobs)`; no errors, no warnings |
| 3. `nix develop -c lake build Test` | `Build completed successfully (18 jobs)`; no errors, no warnings |
| 4. Forbidden words, whole-word, in `Linear/` and `Linear.lean` | no hits (grep exit 1) |
| 5. `axioms.out` regenerated | exit 0; see below |

`axioms.out` now has 127 results, one for each of the 125 theorems and the 2
definitions:

| Axioms | Declarations |
|---|---|
| `propext`, `Classical.choice`, `Quot.sound` | 109 |
| `propext` | 6 |
| none | 12 |

Its last two lines:

```
checked 243 theorems and 15 other declarations of the two modules
all depend on at most propext, Classical.choice, Quot.sound
```
