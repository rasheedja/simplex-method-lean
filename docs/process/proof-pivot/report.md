# Report: `proof/pivot` implementation

Everything in the plan (with Revision 2) is proved. No statement was weakened,
no library file needed a new lemma, and the verification passes.

| | |
|---|---|
| New files | `Linear/Simplex/Proofs/Dict.lean` (380 lines), `Linear/Simplex/Proofs/Pivot.lean` (841 lines) |
| Edited | `Linear.lean`: two import lines added at the end |
| Not edited | every other tracked file; no git writes |
| Declarations | 5 definitions and 26 theorems in `Dict.lean`; 32 theorems in `Pivot.lean`, and 7 definitions and 24 theorems in its counterexample namespace |
| Base | `1d1d262` (current `proof/linear-expr`) |

Two things to know before reading on:

- **The worktree was mid-rebase when I started.** `Linear.lean`, `Util.lean`,
  `Solver/TwoPhase.lean` and two test files held conflict markers. I read
  nothing under `Linear/` until the orchestrator's note said it had settled at
  `1d1d262`, then confirmed a clean `git status` and re-read from there. All
  work is against the settled tree.
- **The reviewer's scratch files no longer compile against this tree.**
  `scratch/Pivot.lean`, `Verbatim.lean` and `Notation.lean` each `import Linear`
  and then declare `DictValue.value`, `Dict.Sat` and the rest, which the
  library now exports ("has already been declared"). They are evidence for the
  review as it stood at a7cfde0; I did not edit them.

## Verification

Run from the worktree root, in this order, after the last edit to any file
under `Linear/`.

| Step | Result |
|---|---|
| `rm -rf .lake/build`, then `nix develop -c lake build` | exit 0, 26 jobs, no errors, no warnings |
| `nix develop -c lake build Test` | exit 0, 18 jobs, no errors, no warnings |
| whole-word grep for `sorry`, `axiom`, `native_decide`, `unsafe`, `partial` in `Linear/` and `Linear.lean` | no hits |
| bare `simp` in the two new files | none; every call is `simp only [...]` |
| `#print axioms`, `docs/process/proof-pivot/axioms.out` | 94 named declarations, each `[propext, Classical.choice, Quot.sound]` |
| completeness check at the end of `axioms.out` | "checked 107 theorems and 14 other declarations of the two modules", "all depend on at most propext, Classical.choice, Quot.sound" |

The only `warning` line in either build log is nix's "Git tree is dirty".

`axioms.out` is produced by `docs/process/proof-pivot/impl-check/Axioms.lean`,
which I added, modelled on the one of `proof-linear-expr`. Its list is
generated from the `theorem`/`def` lines of the two files, and its last
command walks every declaration Lean recorded for the two modules, auxiliary
ones included. To rerun:

    nix develop -c lake env lean docs/process/proof-pivot/impl-check/Axioms.lean \
      > docs/process/proof-pivot/axioms.out 2>/dev/null

I also checked the notation claim of the module doc against the built
library (not kept as a file): `d.Sat x`, `(pivot.updatedRows l e d p).Sat x`
and `fs.dict.Sat x` elaborate; `(d.insert v row).Sat x` and
`(d.erase v).WellFormed` fail with "does not contain `Std.TreeMap.Sat`";
`Dict.Sat (d.insert v row) x` works.

## Deviations

None weakens a statement. Each is a change of form, a rename, or an addition.

1. **`value_pivotEnteringRow_iff` is oriented as the plan writes it**,
   `x l = row.value x ↔ x e = (pivot.pivotEnteringRow l e row c).value x`. The
   scratch file has the two sides swapped.
2. **`sat_updatedRows_iff` has a simpler right-hand side.** The scratch form
   says the other rows hold with the pivot row substituted in,
   `x v = (pivot.substitute e p r).value x`. Mine says they hold as they were,
   `x v = r.value x`. The two are equivalent given the first conjunct
   (`value_substitute_of_eq`), and the simpler one makes both directions of the
   main theorem three lines each. It is a helper, not a named deliverable.
3. **Renames.**

   | Scratch | Here | Why |
   |---|---|---|
   | `value_pivotEnteringRow_plan` | `value_pivotEnteringRow_of_coeff_eq_zero` | named for its hypothesis |
   | `not_mem_of_wellFormed` | `Dict.WellFormed.not_mem_of_getElem?_eq_some` | its statement has no `pivot` in it, so it is in `Dict.lean`, and `hwf.not_mem_of_getElem?_eq_some` reads by dot notation |
   | `namespace Counter` | `namespace PivotCounterexamples` | a name that says what it is, from outside the file |
   | `dC`, `dL`, `dE` and their lemmas | `dictC`, `dictL`, `dictE`, lemmas renamed to match | |

4. **Implicit arguments.** An argument that a hypothesis determines is
   implicit, as in the library's `coeff_of_getElem?_eq_some`. The scratch file
   has them explicit in `Dict.extend_of_not_mem`,
   `Dict.extend_of_getElem?_eq_some`, `Dict.value_extend` and
   `Dict.extend_single_of_getElem?_eq_some`. Their statements are unchanged.
5. **Item 2 for `pivot l e d = .ok d'`** is one lemma for all `v`,
   `getElem?_of_pivot_eq_ok`, in place of the plan's two sentences ("at `e`",
   "for `v ≠ e`"), and `mem_of_pivot_eq_ok`.
6. **Not carried over from the scratch file**, as the review itself advises:
   `coeff_substitute_leaving` ("I would not make it a deliverable") and the
   three `example`s for `l = e` and for a basic `e`. What those examples show
   is in the module doc of `Pivot.lean`, and follows from
   `getElem?_updatedRows` and `mem_updatedRows`, which have no hypothesis.
7. **Additions**, each because it removed repetition from the proofs or is the
   form a caller will want:

   | Lemma | Use |
   |---|---|
   | `pivot_eq_ok` | the `←` direction of the inversion as a rewrite; also "pivot does not fail here" |
   | `eq_updatedRows_of_pivot_eq_ok` | the inversion when `hrow` and `hc` are in hand; replaces a four-line `obtain`/`rw`/`cases` block the scratch file repeats |
   | `getElem?_updatedRows_self`, `getElem?_updatedRows_eq_some_iff` | the second replaces the nested case split on `v = e`, `v = l`, `d[v]?` that the scratch file writes out four times |
   | `value_substitute_of_eq` | substitution does not change a row's value where the pivot equation holds |
   | `wellFormed_updatedRows` | the half of `pivot_wellFormed` that is about any pivot row |
   | `DictValue.value_congr`, `DictValue.value_update` | `value_congr` is used by `value_extend` and `extend_congr`; `value_update` gives `value_single` |
   | `Dict.WellFormed.coeff_self`, `Dict.WellFormed.not_mem_of_coeff_ne_zero` | how `hl` and `he` come out of `WellFormed` |
   | `Dict.extend_of_getElem?_eq_none`, `Dict.extend_zero_of_getElem?_eq_some`, `Dict.extend_zero_of_not_mem` | `Dict.extend_zero` is stated with a `match`, as agreed, and `rw` cannot use a statement with an anonymous matcher; these two are the same fact in a usable form |
   | `mem_of_getElem?_eq_some`, `not_mem_of_getElem?_eq_none` | see "Lemmas added to the library" |

## Lemmas added to the library

**None** to `Proofs/LinearExpr.lean` or `Proofs/MapLemmas.lean`. Every fact
about `coeff`, `evalLinear` and the stand-ins that the proofs needed was
already there.

Two general lemmas about lookups sit at the top of `Dict.lean`:

```lean
theorem mem_of_getElem?_eq_some {β : Type u} {m : TreeMap Var β} {k : Var} {b : β}
    (h : m[k]? = some b) : k ∈ m
theorem not_mem_of_getElem?_eq_none {β : Type u} {m : TreeMap Var β} {k : Var}
    (h : m[k]? = none) : k ∉ m
```

`Std` has neither in this direction (it has `TreeMap.getElem?_eq_none` for the
converse of the second). They are about `TreeMap`, not about `coeff`,
`evalLinear` or a stand-in, so the brief's exception did not cover putting
them in a library file. They are used on dictionaries and on expressions, and
the library proves the first inline twice (`LinearExpr.lean:865`,
`MapLemmas.lean:262`). **Decision for you:** `MapLemmas.lean` would be the
natural home; I left them where the rules put them.

## The three counterexamples

Each is a theorem that the statement of `pivot_sat_iff` without one hypothesis
is false. All pivot on `l = 0`, `e = 1`. They are in
`namespace PivotCounterexamples` at the end of `Pivot.lean`.

| Dropped | Dictionary | After the pivot | Witness | Theorem |
|---|---|---|---|---|
| `hc0` | `x0 = 5 + 0·x1` | `x1 = 0` (division by 0) | `x = 0` solves the result, not the original | `hc0_needed_mp` |
| `hc0` | same | same | `x0 = 5`, `x1 = 1` solves the original, not the result | `hc0_needed_mpr` |
| `hl` | `x0 = x0 + x1` | `x1 = x0` | `x ≡ 1` solves the result, not the original | `hl_needed_mp` |
| `hl` | same | same | `x0 = 1`, `x1 = 0` solves the original, not the result | `hl_needed_mpr` |
| `he` | `x0 = x1`, `x1 = 5` | the single row `x1 = x0` | `x = 0` solves the result, not the original | `he_needed` |

`he` has one theorem because the other direction holds without it
(`pivot_sat_of_sat`).

```lean
theorem hc0_needed_mp :
    ¬ ∀ (l e : Var) (d d' : Dict) (row : DictValue) (c : SimplexNum),
      d[l]? = some row → row.varMapSum[e]? = some c → coeff row.varMapSum l = 0 → e ∉ d →
      pivot l e d = .ok d' → ∀ x, d'.Sat x → d.Sat x
theorem hc0_needed_mpr :  -- as above, ending `∀ x, d.Sat x → d'.Sat x`
theorem hl_needed_mp :
    ¬ ∀ (l e : Var) (d d' : Dict) (row : DictValue) (c : SimplexNum),
      d[l]? = some row → row.varMapSum[e]? = some c → c ≠ 0 → e ∉ d →
      pivot l e d = .ok d' → ∀ x, d'.Sat x → d.Sat x
theorem hl_needed_mpr :   -- as above, ending `∀ x, d.Sat x → d'.Sat x`
theorem he_needed :
    ¬ ∀ (l e : Var) (d d' : Dict) (row : DictValue) (c : SimplexNum),
      d[l]? = some row → row.varMapSum[e]? = some c → c ≠ 0 → coeff row.varMapSum l = 0 →
      pivot l e d = .ok d' → ∀ x, d'.Sat x → d.Sat x
```

The supporting declarations in the namespace are the dictionaries and rows
(`rowC`, `dictC`, `rowL`, `dictL`, `rowE0`, `rowE1`, `dictE`), their lookups
and values, and three lemmas about a dictionary with one row
(`getElem?_singleRow`, `sat_singleRow`, `sat_updatedRows_singleRow`).

## Final statements: `Proofs/Dict.lean`

No dependence on `pivot`; it imports `Proofs/LinearExpr.lean` only.

### Definitions

The four of the plan, with Revision 2 item 1 (binder types in `WellFormed`,
and the same in `Sat`), and `WellFormedKeys` from Revision 2 item 7.

```lean
def DictValue.value (row : DictValue) (x : Assignment) : SimplexNum :=
  row.constant + evalLinear row.varMapSum x

def Dict.Sat (dict : Dict) (x : Assignment) : Prop :=
  ∀ (var : Var) (row : DictValue), dict[var]? = some row → x var = row.value x

def Dict.WellFormed (dict : Dict) : Prop :=
  ∀ (var : Var) (row : DictValue), dict[var]? = some row →
    ∀ basic, basic ∈ dict → coeff row.varMapSum basic = 0

def Dict.extend (dict : Dict) (y : Assignment) : Assignment :=
  fun var => match dict[var]? with
    | some row => row.value y
    | none => y var

def Dict.WellFormedKeys (dict : Dict) : Prop :=
  ∀ (var : Var) (row : DictValue), dict[var]? = some row →
    ∀ basic, basic ∈ dict → basic ∉ row.varMapSum
```

### `DictValue.value`

```lean
theorem DictValue.value_congr (row : DictValue) (x y : Assignment)
    (h : ∀ v, coeff row.varMapSum v ≠ 0 → x v = y v) : row.value x = row.value y
theorem DictValue.value_zero (row : DictValue) : row.value (fun _ => 0) = row.constant
theorem DictValue.value_add_mul (row : DictValue) (x w : Assignment) (t : SimplexNum) :
    row.value (fun v => x v + t * w v) = row.value x + t * evalLinear row.varMapSum w
theorem DictValue.value_update (row : DictValue) (x : Assignment) (w : Var) (a : SimplexNum) :
    row.value (fun v => if v = w then a else x v)
      = row.value x + coeff row.varMapSum w * (a - x w)
theorem DictValue.value_single (row : DictValue) (e : Var) (t : SimplexNum) :
    row.value (fun v => if v = e then t else 0) = row.constant + coeff row.varMapSum e * t
```

### `WellFormed` and `WellFormedKeys`

```lean
theorem Dict.WellFormed.coeff_self (hwf : d.WellFormed) {v : Var} {row : DictValue}
    (hrow : d[v]? = some row) : coeff row.varMapSum v = 0
theorem Dict.WellFormed.not_mem_of_coeff_ne_zero (hwf : d.WellFormed) {v e : Var}
    {row : DictValue} (hrow : d[v]? = some row) (h : coeff row.varMapSum e ≠ 0) : e ∉ d
theorem Dict.WellFormed.not_mem_of_getElem?_eq_some (hwf : d.WellFormed) {l e : Var}
    {row : DictValue} {c : SimplexNum} (hrow : d[l]? = some row)
    (hc : row.varMapSum[e]? = some c) (hc0 : c ≠ 0) : e ∉ d
theorem Dict.WellFormedKeys.wellFormed (h : d.WellFormedKeys) : d.WellFormed
```

The third is Revision 2 item 4, "under `WellFormed` the entering variable is
not basic".

### `extend` (item 6)

```lean
theorem Dict.extend_of_getElem?_eq_some (d : Dict) (y : Assignment) {v : Var} {row : DictValue}
    (h : d[v]? = some row) : d.extend y v = row.value y
theorem Dict.extend_of_getElem?_eq_none (d : Dict) (y : Assignment) {v : Var}
    (h : d[v]? = none) : d.extend y v = y v
theorem Dict.extend_of_not_mem (d : Dict) (y : Assignment) {v : Var} (hv : v ∉ d) :
    d.extend y v = y v
theorem Dict.value_extend {d : Dict} (hwf : d.WellFormed) (y : Assignment) {v : Var}
    {row : DictValue} (h : d[v]? = some row) : row.value (d.extend y) = row.value y
theorem Dict.sat_extend {d : Dict} (hwf : d.WellFormed) (y : Assignment) : d.Sat (d.extend y)
theorem Dict.extend_eq_self_of_sat {d : Dict} {x : Assignment} (hs : d.Sat x) : d.extend x = x
theorem Dict.sat_iff_eq_extend {d : Dict} (hwf : d.WellFormed) (x : Assignment) :
    d.Sat x ↔ x = d.extend x
theorem Dict.extend_congr {d : Dict} (hwf : d.WellFormed) (x y : Assignment)
    (h : ∀ v, v ∉ d → x v = y v) : d.extend x = d.extend y
theorem Dict.eq_of_sat_of_agree {d : Dict} (hwf : d.WellFormed) {x y : Assignment}
    (hx : d.Sat x) (hy : d.Sat y) (h : ∀ v, v ∉ d → x v = y v) : x = y
```

`extend_of_not_mem` and `extend_eq_self_of_sat` need no `WellFormed`.

### The basic solution and the ray (item 7, Revision 2 item 10)

```lean
theorem Dict.extend_zero_of_getElem?_eq_some (d : Dict) {v : Var} {row : DictValue}
    (h : d[v]? = some row) : d.extend (fun _ => 0) v = row.constant
theorem Dict.extend_zero_of_not_mem (d : Dict) {v : Var} (hv : v ∉ d) :
    d.extend (fun _ => 0) v = 0
theorem Dict.extend_zero (d : Dict) (v : Var) :
    d.extend (fun _ => 0) v = match d[v]? with
      | some row => row.constant
      | none => 0
theorem Dict.extend_single_of_getElem?_eq_some (d : Dict) (e : Var) (t : SimplexNum) {v : Var}
    {row : DictValue} (h : d[v]? = some row) :
    d.extend (fun w => if w = e then t else 0) v = row.constant + coeff row.varMapSum e * t
```

### Determined by basis and solutions (Revision 2 item 10)

```lean
theorem Dict.extend_eq_of_sat_iff (h₁ : d₁.WellFormed) (h₂ : d₂.WellFormed)
    (hkeys : ∀ v, v ∈ d₁ ↔ v ∈ d₂) (hsat : ∀ x, d₁.Sat x ↔ d₂.Sat x) (y : Assignment) :
    d₁.extend y = d₂.extend y
theorem Dict.row_eq_of_sat_iff (h₁ : d₁.WellFormed) (h₂ : d₂.WellFormed)
    (hkeys : ∀ v, v ∈ d₁ ↔ v ∈ d₂) (hsat : ∀ x, d₁.Sat x ↔ d₂.Sat x)
    {v : Var} {r₁ r₂ : DictValue} (hr₁ : d₁[v]? = some r₁) (hr₂ : d₂[v]? = some r₂) :
    r₁.constant = r₂.constant ∧ ∀ j, coeff r₁.varMapSum j = coeff r₂.varMapSum j
```

## Final statements: `Proofs/Pivot.lean`

`l` is the leaving variable, `e` the entering one, `row` the row of `l`, `c`
the coefficient of `e` in `row`, `p` any pivot row.

### Inversion (item 1)

```lean
theorem pivot_eq_ok {l e : Var} {d : Dict} {row : DictValue} {c : SimplexNum}
    (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c) :
    pivot l e d = .ok (pivot.updatedRows l e d (pivot.pivotEnteringRow l e row c))
theorem pivot_eq_error_basic (l e : Var) (d : Dict) (h : d[l]? = none) :
    pivot l e d = .error (.impossible "pivot: Basic variable not found in Dict")
theorem pivot_eq_error_nonbasic (l e : Var) (d : Dict) (row : DictValue) (h : d[l]? = some row)
    (hc : row.varMapSum[e]? = none) :
    pivot l e d = .error (.impossible "pivot: non basic variable not found in basic row")
theorem pivot_eq_ok_iff (l e : Var) (d d' : Dict) :
    pivot l e d = .ok d' ↔
      ∃ row c, d[l]? = some row ∧ row.varMapSum[e]? = some c ∧
        d' = pivot.updatedRows l e d (pivot.pivotEnteringRow l e row c)
theorem eq_updatedRows_of_pivot_eq_ok {l e : Var} {d d' : Dict} {row : DictValue}
    {c : SimplexNum} (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c)
    (h : pivot l e d = .ok d') :
    d' = pivot.updatedRows l e d (pivot.pivotEnteringRow l e row c)
```

### Lookups in the result (item 2)

No hypothesis on `l`, `e` or `d` in the first four.

```lean
theorem getElem?_updatedRows (l e : Var) (d : Dict) (p : DictValue) (v : Var) :
    (pivot.updatedRows l e d p)[v]?
      = if v = e then some p
        else if v = l then none else d[v]?.map (pivot.substitute e p)
theorem getElem?_updatedRows_self (l e : Var) (d : Dict) (p : DictValue) :
    (pivot.updatedRows l e d p)[e]? = some p
theorem getElem?_updatedRows_eq_some_iff (l e : Var) (d : Dict) (p : DictValue) (v : Var)
    (r : DictValue) :
    (pivot.updatedRows l e d p)[v]? = some r ↔
      (v = e ∧ r = p) ∨
        (v ≠ e ∧ v ≠ l ∧ ∃ r₀, d[v]? = some r₀ ∧ r = pivot.substitute e p r₀)
theorem mem_updatedRows (l e : Var) (d : Dict) (p : DictValue) (v : Var) :
    v ∈ pivot.updatedRows l e d p ↔ v = e ∨ (v ∈ d ∧ v ≠ l)
theorem getElem?_of_pivot_eq_ok {l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum}
    (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c) (h : pivot l e d = .ok d')
    (v : Var) :
    d'[v]? = if v = e then some (pivot.pivotEnteringRow l e row c)
      else if v = l then none
      else d[v]?.map (pivot.substitute e (pivot.pivotEnteringRow l e row c))
theorem mem_of_pivot_eq_ok {l e : Var} {d d' : Dict} (h : pivot l e d = .ok d') (v : Var) :
    v ∈ d' ↔ v = e ∨ (v ∈ d ∧ v ≠ l)
```

### Coefficients, constants and keys (new item 8, Revision 2 items 9 and 10)

No hypothesis on the first six.

```lean
theorem pivotEnteringRow_constant (l e : Var) (row : DictValue) (c : SimplexNum) :
    (pivot.pivotEnteringRow l e row c).constant = row.constant / (-c)
theorem coeff_pivotEnteringRow (l e : Var) (row : DictValue) (c : SimplexNum) (v : Var) :
    coeff (pivot.pivotEnteringRow l e row c).varMapSum v
      = (if v = l then -1 else if v = e then 0 else coeff row.varMapSum v) / (-c)
theorem mem_pivotEnteringRow (l e : Var) (row : DictValue) (c : SimplexNum) (v : Var) :
    v ∈ (pivot.pivotEnteringRow l e row c).varMapSum ↔ v = l ∨ (v ∈ row.varMapSum ∧ v ≠ e)
theorem substitute_constant (e : Var) (p r : DictValue) :
    (pivot.substitute e p r).constant = r.constant + coeff r.varMapSum e * p.constant
theorem coeff_substitute (e : Var) (p r : DictValue) (v : Var) :
    coeff (pivot.substitute e p r).varMapSum v
      = coeff r.varMapSum e * coeff p.varMapSum v
        + (if v = e then 0 else coeff r.varMapSum v)
theorem mem_substitute (e : Var) (p r : DictValue) (v : Var)
    (h : v ∈ (pivot.substitute e p r).varMapSum) :
    v ∈ p.varMapSum ∨ (v ∈ r.varMapSum ∧ v ≠ e)
theorem pivot_constant {l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum}
    (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c)
    (h : pivot l e d = .ok d') {v : Var} {r : DictValue} (hv : d[v]? = some r)
    (hve : v ≠ e) (hvl : v ≠ l) :
    ∃ r', d'[v]? = some r' ∧
      r'.constant = r.constant + coeff r.varMapSum e * (row.constant / (-c))
```

### Row values (item 3)

```lean
theorem value_pivotEnteringRow (l e : Var) (row : DictValue) (c : SimplexNum) (x : Assignment) :
    (pivot.pivotEnteringRow l e row c).value x
      = (row.value x - coeff row.varMapSum e * x e
          + (-1 - (if e = l then 0 else coeff row.varMapSum l)) * x l) / (-c)
theorem value_pivotEnteringRow_of_coeff_eq_zero (l e : Var) (row : DictValue) (c : SimplexNum)
    (x : Assignment) (hc : row.varMapSum[e]? = some c) (hl : coeff row.varMapSum l = 0) :
    (pivot.pivotEnteringRow l e row c).value x = (x l - (row.value x - c * x e)) / c
theorem value_pivotEnteringRow_iff (l e : Var) (row : DictValue) (c : SimplexNum)
    (x : Assignment) (hc : row.varMapSum[e]? = some c) (hc0 : c ≠ 0)
    (hl : coeff row.varMapSum l = 0) :
    x l = row.value x ↔ x e = (pivot.pivotEnteringRow l e row c).value x
theorem value_substitute (e : Var) (p r : DictValue) (x : Assignment) :
    (pivot.substitute e p r).value x
      = r.value x + coeff r.varMapSum e * (p.value x - x e)
theorem value_substitute_of_eq (e : Var) (p r : DictValue) (x : Assignment)
    (h : x e = p.value x) : (pivot.substitute e p r).value x = r.value x
```

These use the lemma library only. Nothing in either file unfolds `evalLinear`
or `combineVarLitMapSums`.

### The main theorem (item 4) and its forms (Revision 2 item 4)

```lean
theorem sat_updatedRows_iff (l e : Var) (d : Dict) (p : DictValue) (x : Assignment) :
    (pivot.updatedRows l e d p).Sat x ↔
      x e = p.value x ∧
        ∀ (v : Var) (r : DictValue), v ≠ e → v ≠ l → d[v]? = some r → x v = r.value x
theorem pivot_sat_of_sat {l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum}
    (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c) (hc0 : c ≠ 0)
    (hl : coeff row.varMapSum l = 0)
    (h : pivot l e d = .ok d') (x : Assignment) (hs : d.Sat x) : d'.Sat x
theorem sat_of_pivot_sat {l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum}
    (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c) (hc0 : c ≠ 0)
    (hl : coeff row.varMapSum l = 0) (he : e ∉ d)
    (h : pivot l e d = .ok d') (x : Assignment) (hs : d'.Sat x) : d.Sat x
theorem pivot_sat_iff {l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum}
    (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c) (hc0 : c ≠ 0)
    (hl : coeff row.varMapSum l = 0) (he : e ∉ d)
    (h : pivot l e d = .ok d') (x : Assignment) : d'.Sat x ↔ d.Sat x
theorem pivot_sat_iff_of_wellFormed {l e : Var} {d d' : Dict} {row : DictValue} {c : SimplexNum}
    (hwf : d.WellFormed) (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c)
    (hc0 : c ≠ 0) (h : pivot l e d = .ok d') (x : Assignment) : d'.Sat x ↔ d.Sat x
```

`pivot_sat_iff` is the statement of `plan.md:72-75`, character for character.

### Well-formedness (item 5 as revised, Revision 2 item 7)

```lean
theorem wellFormed_updatedRows {l e : Var} {d : Dict} {p : DictValue} (hwf : d.WellFormed)
    (hp : ∀ b, b ∈ pivot.updatedRows l e d p → coeff p.varMapSum b = 0) :
    (pivot.updatedRows l e d p).WellFormed
theorem pivot_wellFormed {l e : Var} {d d' : Dict} (hwf : d.WellFormed)
    (h : pivot l e d = .ok d') : d'.WellFormed
theorem pivot_wellFormedKeys {l e : Var} {d d' : Dict} (hwf : d.WellFormedKeys)
    (h : pivot l e d = .ok d') : d'.WellFormedKeys
```

## Style

As in `Proofs/LinearExpr.lean`: a module doc that says what the file is for,
how its proofs are organised and what conventions hold; a `/-! ## -/` header
and a `section` per topic; a doc comment on every definition and theorem
saying what it is for; `set_option autoImplicit false` in both files;
`Std`-style names; `simp only [...]`, `rw` and named lemmas throughout.

- **No lemma is `@[simp]`.** Each has a hypothesis or rewrites an assignment,
  so by the library's own convention it is used by name. Both module docs say
  so.
- **`grind` is used ten times, each on a `Rat` identity** that `simp only` or
  `rw` has already exposed: once each in `DictValue.value_single` and
  `Dict.row_eq_of_sat_iff`, five times in the four row-value lemmas, and three
  times in the counterexamples. Where a named `Rat.*` lemma does it in one
  step the proof uses that instead. The scratch file's uses of `grind` on
  membership goals (`mem_pivotEnteringRow`, `mem_substitute`) are replaced by
  explicit case analysis.

## What was hard

Little. The scratch proofs were right, and the work was reorganising them.

- **`if_pos` and `if_neg` are deprecated in this toolchain**, in favour of
  `ite_eq_left` and `ite_eq_right`. The first compile of `Pivot.lean` warned at
  every use; the proofs now use the new names.
- **`decide` on `Rat`.** `(0 : Rat) = 5` and `(1 : Rat) = 0` are decided, but
  `(1 : Rat) = 1 + 1` is not: reduction gets stuck at `Rat.add`, as the
  library's module doc warns. `hl_needed_mp` closes that one with `grind`.
- **Unification of a constant assignment.** With `x := fun _ => 1`, Lean could
  not infer the assignment from the expected type `1 = p.value (fun _ => 1)`,
  because `x 0` had already reduced to `1`. The counterexample proofs pass the
  assignment explicitly.
- **The repeated case split.** The scratch file takes a row of the new
  dictionary apart by cases on `v = e`, `v = l` and `d[v]?` in four proofs.
  `getElem?_updatedRows_eq_some_iff` does it once. With it and the simpler
  `sat_updatedRows_iff`, `pivot_sat_of_sat` is two lines and `sat_of_pivot_sat`
  ten.

## Files written

- `Linear/Simplex/Proofs/Dict.lean`, `Linear/Simplex/Proofs/Pivot.lean` (new)
- `Linear.lean` (two import lines)
- `docs/process/proof-pivot/impl-check/Axioms.lean`, `docs/process/proof-pivot/axioms.out`
- `docs/process/proof-pivot/report.md`

`.lake/build` was deleted and rebuilt for the verification. Nothing is
committed or staged.

---

# Fix round 1

All four findings of `review-round1.md` are applied as the review proposes.
No existing statement changes meaning, and the verification passes again from
a deleted build directory. Base: 478a784.

Where this section and the text above differ, this section is the current
state: the statements of the four lemmas of finding 3, the home of the two
lookup lemmas, and the counts.

## What changed

| # | Finding | Change | Files |
|---|---|---|---|
| 1 | no lemma about the sign of a row's value | `DictValue.value_le_constant` and `DictValue.constant_le_value` added after `DictValue.value_single` | `Dict.lean` |
| 2 | the two lookup lemmas belong in the library | `mem_of_getElem?_eq_some` and `not_mem_of_getElem?_eq_none` moved, stated for any `α β cmp` with `[TransCmp cmp]`; the first used at the inline proof in `minKey?_filter_eq_some_coeff` | `MapLemmas.lean`, `Dict.lean`, `LinearExpr.lean` |
| 3 | explicit arguments that a hypothesis determines | made implicit in four lemmas; six uses updated | `Pivot.lean` |
| 4 | the reason given for "no `@[simp]`" | the note reworded as the review gives it | `Pivot.lean` |

### 1. The sign of a row's value

```lean
theorem DictValue.value_le_constant (row : DictValue) (x : Assignment)
    (h : ∀ v, coeff row.varMapSum v * x v ≤ 0) : row.value x ≤ row.constant
theorem DictValue.constant_le_value (row : DictValue) (x : Assignment)
    (h : ∀ v, 0 ≤ coeff row.varMapSum v * x v) : row.constant ≤ row.value x
```

Statements, doc comments and proofs are the review's. Each is
`evalLinear_nonpos` or `evalLinear_nonneg` and one `grind` on the resulting
`Rat` inequality. The module doc's list of contents mentions them.

### 2. The lookup lemmas, in `MapLemmas.lean`

```lean
theorem mem_of_getElem?_eq_some {m : TreeMap α β cmp} {k : α} {b : β} (h : m[k]? = some b) :
    k ∈ m
theorem not_mem_of_getElem?_eq_none {m : TreeMap α β cmp} {k : α} (h : m[k]? = none) :
    k ∉ m
```

`MapLemmas.lean` had one section per stand-in and none for plain lookups, so
they are in a new first section, "Lookups and membership", with their own
`variable` line, and the module doc's contents list names it. Neither is
`@[simp]`: each has a hypothesis.

In `Dict.lean` the two lemmas, their section and the `universe u` line that
only they used are gone. No call site in `Dict.lean` or `Pivot.lean` changed.

`LinearExpr.lean:865` now reads `refine ⟨mem_of_getElem?_eq_some hc, ?_⟩`.
That is the only edit to that file. `MapLemmas.lean:262` proves the same fact
inline inside `getElem?_combineVarLitMapSums`; the review did not name it and
I left it.

### 3. Implicit arguments

| Lemma | Now implicit | Still explicit |
|---|---|---|
| `value_pivotEnteringRow_of_coeff_eq_zero` | `l e row c` | `x`, `hc`, `hl` |
| `value_pivotEnteringRow_iff` | `l e row c` | `x`, `hc`, `hc0`, `hl` |
| `value_substitute_of_eq` | `e p x` | `r`, `h` |
| `mem_substitute` | `e p r v` | `h` |

```lean
theorem value_pivotEnteringRow_of_coeff_eq_zero {l e : Var} {row : DictValue} {c : SimplexNum}
    (x : Assignment) (hc : row.varMapSum[e]? = some c) (hl : coeff row.varMapSum l = 0) :
    (pivot.pivotEnteringRow l e row c).value x = (x l - (row.value x - c * x e)) / c
theorem value_pivotEnteringRow_iff {l e : Var} {row : DictValue} {c : SimplexNum}
    (x : Assignment) (hc : row.varMapSum[e]? = some c) (hc0 : c ≠ 0)
    (hl : coeff row.varMapSum l = 0) :
    x l = row.value x ↔ x e = (pivot.pivotEnteringRow l e row c).value x
theorem value_substitute_of_eq {e : Var} {p : DictValue} (r : DictValue) {x : Assignment}
    (h : x e = p.value x) : (pivot.substitute e p r).value x = r.value x
theorem mem_substitute {e : Var} {p r : DictValue} {v : Var}
    (h : v ∈ (pivot.substitute e p r).varMapSum) :
    v ∈ p.varMapSum ∨ (v ∈ r.varMapSum ∧ v ≠ e)
```

The uses now read `value_pivotEnteringRow_iff x hc hc0 hl`,
`value_substitute_of_eq r hpe` and `mem_substitute hbr`.

One note for callers of `value_substitute_of_eq`: Lean reads `x` and `e` off
the hypothesis `x e = p.value x` when `x` is a variable, as at both uses here.
For a literal assignment such as `fun _ => 0` the hypothesis no longer shows
`x e`, and Lean takes them from the expected type instead; I checked that this
works with the goal stated. Where there is no expected type I expect they need
to be given by name, `(x := fun _ => 0) (e := e)`; that case I did not test.

### 4. The `@[simp]` note

The "Conventions" paragraph of `Pivot.lean` is now three bullets. The first is
the review's text:

> No lemma here is `@[simp]`. The lookups and the helper lemmas have no
> hypothesis, but they are used by name: as `simp` lemmas, a lookup next to
> `mem_updatedRows` is rewritten by core's `getElem?_pos` first and gets
> stuck.

## Verification

Run after the last edit under `Linear/`.

| Step | Result |
|---|---|
| `rm -rf .lake/build`, then `nix develop -c lake build` | exit 0, 26 jobs, no errors, no warnings |
| `nix develop -c lake build Test` | exit 0, 18 jobs, no errors, no warnings |
| whole-word grep for `sorry`, `axiom`, `native_decide`, `unsafe`, `partial` in `Linear/` and `Linear.lean` | no hits |
| bare `simp` in `Dict.lean` and `Pivot.lean` | none |
| `axioms.out`, regenerated | 97 named declarations, each `[propext, Classical.choice, Quot.sound]` |
| completeness check | "Dict and Pivot: checked 109 theorems and 14 other declarations", "MapLemmas and LinearExpr: checked 245 theorems and 15 other declarations", "all depend on at most propext, Classical.choice, Quot.sound" |

Two notes on these:

- **The clean build was slow, and it was the machine, not the code.** Every
  module compiled in under two seconds, but lake reported 898 s for the
  import-only `Linear` and 257 s for `Test`. Compiled directly, `Linear.lean`
  takes 0.5 s and `Test.lean` 0.7 s. The load average was 31 at the time.
- **I regenerated `impl-check/Axioms.lean` as well as `axioms.out`.** The brief
  lists four files to edit and asks for `axioms.out` to be regenerated; the
  list in `Axioms.lean` is what produces it, so it had to follow the files. It
  now also prints the two moved lemmas and `minKey?_filter_eq_some_coeff`, and
  its completeness check walks the two library modules this round edited as
  well as the two new ones.

The counts: `Dict.lean` still has 5 definitions and 26 theorems (two moved
out, two added), `Pivot.lean` is unchanged at 32 theorems plus the
counterexample namespace. The walk finds 109 theorems where it found 107,
because each of the two new lemmas brings one auxiliary theorem
(`value_le_constant._proof_1_2`, `constant_le_value._proof_1_2`).
The library walk finds 245 where `proof-linear-expr` recorded 243: the two
moved lemmas.

## The reviewer's scratch files

Checked against the new tree, for whoever reruns them. I did not edit them.

| File | Now | Why |
|---|---|---|
| `review-scratch/NextStep.lean` | no errors | |
| `review-scratch/Axioms.lean` | no errors | |
| `review-scratch/Statements.lean` | 3 errors, lines 114, 119, 254 | it applies three of the lemmas of finding 3 with the arguments that are now implicit |
| `review-scratch/Proposals.lean` | 2 errors, lines 27, 35 | it declares the two lemmas of finding 1, which the library now has |

All five are the expected effect of accepting findings 1 and 3.

## Files changed in this round

- `Linear/Simplex/Proofs/Dict.lean`, `Pivot.lean`, `MapLemmas.lean`, `LinearExpr.lean`
- `docs/process/proof-pivot/impl-check/Axioms.lean`, `axioms.out`, `report.md`
- `docs/process/proof-pivot/fix-round1.done`

No git writes. Nothing is committed or staged.
