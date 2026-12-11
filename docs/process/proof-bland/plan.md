# Plan: `simplexPivot` terminates under Bland's rule

Branch `proof/bland`, worktree
`/Users/junaid/Documents/personal/git/simplex-worktrees/lean-bland`. The
worktree sits on `proof/simplify-system` (97e9b3a). The stack tip has moved on
since (`proof/phase-one`, d0c1c82, with `proof/sound` in progress on it);
rebase onto the tip before implementing. The proof does not care which: it
imports `Proofs/SimplexPivot.lean` only, and compiles unchanged on d0c1c82
with the whole library imported.

This file is generated: edit `scratch/plan.md.in` and run
`python3 docs/process/proof-bland/scratch/gen_plan.py`. Every Lean statement
below is copied from `scratch/Bland.lean` by that script, which fails if a
definition or theorem of the scratch file is listed twice or not at all. The
comment above each statement is its line in `Bland.lean`.

## Intention

Prove

```lean
theorem simplexPivot_terminates (z : Var) (d : Dict) (hf : d.Feasible z) (hz : z ∈ d) :
    ∃ fuel r, simplexPivot fuel z d = .ok r
```

`proof/sound` takes a term of exactly this type as the hypothesis of
`solve_correct_of_simplexPivot`. With it, `Correct solve` has no hypothesis
left.

**The proof exists.** `scratch/Bland.lean` (820 lines) proves the
theorem from the library as it stands: no `sorry`, no warning, the standard
axioms only, no Mathlib. Every lemma below is proved there; none is open. So
this plan is a conversion brief: move the scratch into the library in four
commits, in the style of `Proofs/SimplexPivot.lean`.

No algorithm, spec or test file is edited.

## The argument, in this solver's conventions

A row reads `x_b = constant + Σ coeff · x_j`, and the row of `z` is the
objective, maximised. When the loop pivots on a dictionary, `e` is the least
variable with a positive coefficient in the row of `z`, and `l` is chosen
among the rows other than `z`'s with a negative coefficient at `e`: least
ratio `constant / (-coeff)` first, least variable among ties.

1. **One iteration** (`PivotStep`). It keeps `Feasible` and the solutions.
   The new row of `e` has constant `t ≥ 0`, the step, and the objective
   constant grows by `c_e · t` with `c_e > 0`. So if the objective value of the
   basic solution did not change, `t = 0` and the basic solution is the same
   point (`PivotStep.extend_zero_eq`).
2. **Bland's identity** (`Dict.coeff_eq_evalLinear_direction`). Let `z` be
   basic in `d₁` and `d₂`, with rows `r₁` and `r₂`, and let every solution of
   `d₁` solve `d₂`. Then `coeff r₁ e = evalLinear r₂ (d₁.direction e)`, where
   `d₁.direction e` is the direction of the ray of `e` in `d₁`: the row's
   coefficient of `e` at a basic variable, 1 at `e`, 0 elsewhere. The proof
   evaluates the equation of `z` in `d₂` at two solutions of `d₁`, the basic
   solution and the point of the ray at 1, and subtracts. Neither point need
   be non-negative, which is why `pivot_sat_iff` was stated for all
   assignments. In the textbook's notation this is
   `c_e = c*_e + Σ_{i ∈ B} c*_i a_ie`.
3. **No basis occurs twice in a run** (`IsRun.basis_ne`). Suppose a run
   `D 0, …, D n` with `n > 0` ends on its first basis.
   - `D 0` and `D n` have the same basis and the same solutions, so the same
     basic solution (`Dict.extend_eq_of_sat_iff`). The objective value is
     monotone along the run, so it is constant, so by 1 every `D k` has the
     same basic solution.
   - Let `t = E q` be the largest variable that enters. It also leaves, at
     some `p`: otherwise it stays basic from `q + 1` to `n`, so it is basic at
     0, so it stays basic up to `q`, where it enters. Let `s = E p`. Then
     `s < t`.
   - `s` enters at `D p`, so `c_s > 0` there. `t` is the least improving
     variable at `D q` and `s < t`, so `c*_s ≤ 0`. The identity, in its sign
     form `Dict.exists_mul_direction_pos`, gives `r` with
     `c*_r · (D p).direction s r > 0`. If `r` is not basic in `D p` this says
     `c*_s > 0`. So `r` is basic in `D p` with `c*_r · a_rs > 0`.
   - `c*_r ≠ 0` makes `r` non-basic in `D q`. So `r` enters somewhere
     (otherwise non-basic from `q` to `n`, at 0, and up to `p`), hence
     `r ≤ t`. At `t` the product is negative (`c*_t > 0`, `a_ts < 0`), so
     `r < t`, so `c*_r ≤ 0`, so `c*_r < 0` and `a_rs < 0`: the row of `r`
     limits `s` in `D p`.
   - `r` is 0 in the basic solution (not basic in `D q`), and so is `t` (not
     basic in `D (p + 1)`). So both rows have constant 0 in `D p`, the ratios
     tie at 0, and the ratio test took the smaller variable: `t ≤ r`.
     Contradiction.
4. **Counting** (`IsRun.length_lt`). A pivot introduces no variable, so with
   `N` above every variable of `D 0` every basis of the run is a set of
   variables below `N`, coded as a number below `2 ^ N` (`basisCode`). The
   `n + 1` codes are distinct by 3, so `n < 2 ^ N` (pigeonhole, from core's
   `List.Nodup.length_le_of_subset`).
5. **Fuel** (`exists_isRun_of_outOfFuel`). A run of the loop that reports
   `.outOfFuel` with fuel `n` made `n` pivots. So with fuel `2 ^ N` it does
   not run out, and `simplexPivot_error` says that is the only error.

Compared with the textbook: "fickle" is replaced by "largest entering
variable", which needs only the two lemmas "a basic variable stays basic until
it leaves" and "a non-basic variable stays non-basic until it enters"; the
cycle is stated from position 0 (`IsRun.shift` moves a run), so there is no
wrap-around; and the identity compares two points instead of all `y`.

### Why this is true of this code and not only of the textbook rule

`scratch/Sanity.lean` traces the loop. On Chvátal's, Beale's and Kuhn's
examples under every renumbering of the seven variables with `z` first, in the
middle and last (45,360 runs), and on 14,000 random degenerate feasible
dictionaries with random numbering and explicit zero keys, no basis repeated,
every run answered, and the traced loop returned what `simplexPivot` returns
(`scratch/sanity-results.txt`). About two thirds of the pivots were
degenerate.

The three places the brief asks about:

- **The objective row is an ordinary row.** `z` never enters (its coefficient
  is 0 in every row, by `WellFormed`) and never leaves (the ratio test skips
  it). The proof needs `r ≠ z` once, from `c*_r ≠ 0`. Where `z` sits in the
  order of the variables does not matter.
- **The `constant ≥ 0` filter** is vacuous on a `Feasible` dictionary. The
  proof passes `0 ≤ constant` to `ratioTest_eq_some` from `rowr.constant = 0`.
- **Absent against zero coefficients.** Both selections are read as signs of
  `coeff` (`coeff_pos_of_minKey?_filter_eq_some`, `ratioTest_eq_some`), and so
  is everything here. Only the counting step reads keys.

## Definitions

Fixed by this plan: use exactly these, or stop and say why not. None appears
in the statement of `simplexPivot_terminates`, so a reader of the end result
does not have to trust them. Mark each as the library does
(`Proofs/SimplifySystem.lean`): "For the proofs of this file only" in its doc
comment, and one bullet in the module doc. The exceptions are `PivotStep` and
`IsRun`, which the second new file uses, and `Dict.VarsBelow`, which is in
the statement of `simplexPivot_terminates_of_varsBelow`.

```lean
/-- The direction of the ray of `e` in `d`: how fast each variable moves when
the non-basic variable `e` grows and the other non-basic variables stay 0. A
basic variable moves by its row's coefficient of `e`; `e` itself moves by 1; no
other variable moves. -/
def Dict.direction (dict : Dict) (e : Var) : Assignment :=
  fun var => match dict[var]? with
    | some row => coeff row.varMapSum e
    | none => if var = e then 1 else 0
```

A definition and not an inline `fun`, because the identity is then one
equation and the ray is "basic solution plus `t` times direction" for every
`t` (`Dict.extend_single_eq_add_mul`). It is general: nothing about the
solver.

```lean
/-- One iteration of the loop of `simplexPivot` that pivots: on the dictionary
`d` the solver selects `e` to enter and `l` to leave, the pivot succeeds, and
the loop goes on with `d'`. -/
def PivotStep (z : Var) (d : Dict) (e l : Var) (d' : Dict) : Prop :=
  ∃ rowz, d[z]? = some rowz ∧ (rowz.varMapSum.filter (fun _ c => c > 0)).minKey? = some e ∧
    simplexPivot.ratioTest z d e = some l ∧ pivot l e d = .ok d'
```

A `Prop` over the solver's own functions: the hypotheses of
`simplexPivot_succ_of_pivot` and the success of the pivot. There is no copy of
the loop's control flow to keep in step with the solver. `e` and `l` are
arguments because the argument names them. It does not ask for `Feasible`;
the lemmas that need it take it.

```lean
/-- `n` consecutive pivoting iterations of the loop of `simplexPivot`: it
visits `D 0, …, D n`, and at `D k` the variable `E k` enters and `L k`
leaves. Nothing is said about `D`, `E`, `L` beyond position `n`. -/
def IsRun (z : Var) (n : Nat) (D : Nat → Dict) (E L : Nat → Var) : Prop :=
  ∀ k, k < n → PivotStep z (D k) (E k) (L k) (D (k + 1))
```

Three sequences indexed by position, not the closure of a relation: Bland's
argument is about positions ("the largest variable that enters", "where it
leaves", "from `q` to the end"), and with numbers these are plain
quantifiers. It constrains nothing beyond position `n`, so a sequence can be
extended arbitrarily, and `exists_isRun_of_outOfFuel` builds one by putting an
element in front.

```lean
/-- Every basic variable of the dictionary, and every key of every row, is
below `N`. -/
def Dict.VarsBelow (N : Nat) (dict : Dict) : Prop :=
  ∀ (var : Var) (row : DictValue), dict[var]? = some row →
    var < N ∧ ∀ w, w ∈ row.varMapSum → w < N
```

`Var` is `Nat`, so "a subset of a fixed finite set" is "below a bound", and
no finite sets are needed. Keys and not coefficients: the lemmas that say a
pivot introduces no variable are about keys (`mem_pivotEnteringRow`,
`mem_substitute`), and a variable with a nonzero coefficient is a key.

```lean
/-- The basic variables below `n`, as a number: bit `v` is set when `v` is
basic. -/
def basisCode (d : Dict) : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * basisCode d n + if n ∈ d then 1 else 0
```

The basis below `n` as a number, so that "distinct bases" is "distinct
numbers below `2 ^ n`" and the candidate list is `List.range (2 ^ n)`. This
replaces the list of all subsets the termination spec review expected to be
written by hand.

```lean
/-- A sequence with one more element in front. -/
def seqCons {α : Type} (a : α) (f : Nat → α) : Nat → α
  | 0 => a
  | k + 1 => f k
```

Used once, in `exists_isRun_of_outOfFuel`.

## Lemmas, by commit

All proved in `scratch/Bland.lean`. A statement may be adjusted in form
(binder order, implicit arguments) but not weakened; each adjustment and its
reason goes in the report. The doc comments of the scratch file say what each
lemma is for; keep them.

### Commit 1: four general lemmas, into shared files

`Proofs/MapLemmas.lean`, a new `section RatMulSign` with the heading
"Signs of a product on `Rat`", between `end RatOrder` and the `signum`
heading. `grind` does not decide the sign of a product on `Rat`; these two are
all the proof needs.

```lean
-- Bland.lean:63
theorem not_mul_pos_of_pos_of_neg {a b : SimplexNum} (ha : 0 < a) (hb : b < 0) :
    ¬ 0 < a * b

-- Bland.lean:71
theorem neg_of_mul_pos_of_nonpos {a b : SimplexNum} (h : 0 < a * b) (ha : a ≤ 0) :
    a < 0 ∧ b < 0
```

`Proofs/LinearExpr.lean`, a new `section PositiveTerm` directly after
`evalLinear_nonpos`, of which this is the contrapositive:

```lean
-- Bland.lean:85
theorem exists_mul_pos_of_evalLinear_pos (expr : VarLitMapSum) (x : Assignment)
    (h : 0 < evalLinear expr x) : ∃ v, 0 < coeff expr v * x v
```

`Proofs/LinearExpr.lean`, a new `section LeastKey` directly after
`minKey?_filter_eq_none`. The library says what a selected key satisfies and
what an empty selection means; that the selected key is the least was left
for this branch.

```lean
-- Bland.lean:42
theorem le_of_minKey?_filter_eq_some (expr : VarLitMapSum) (p : Var → SimplexNum → Bool)
    (k : Var) (h : (expr.filter p).minKey? = some k) (v : Var) (c : SimplexNum)
    (hc : expr[v]? = some c) (hp : p v c = true) : k ≤ v
```

### Commit 2: `Proofs/Bland.lean`, first half

New file. Its sections "The direction of a ray, and Bland's identity" and
"One pivoting iteration of the loop".

```lean
-- Bland.lean:111
theorem Dict.direction_of_getElem?_eq_some (d : Dict) (e : Var) {v : Var} {row : DictValue}
    (h : d[v]? = some row) : d.direction e v = coeff row.varMapSum e

-- Bland.lean:116
theorem Dict.direction_of_not_mem (d : Dict) (e : Var) {v : Var} (hv : v ∉ d) :
    d.direction e v = if v = e then 1 else 0

-- Bland.lean:122
theorem Dict.extend_single_eq_add_mul (d : Dict) (e : Var) (t : SimplexNum) :
    d.extend (fun w => if w = e then t else 0)
      = fun v => d.extend (fun _ => 0) v + t * d.direction e v

-- Bland.lean:149
theorem Dict.coeff_eq_evalLinear_direction {d₁ d₂ : Dict} (h₁ : d₁.WellFormed)
    (hsat : ∀ x, d₁.Sat x → d₂.Sat x) {z : Var} {r₁ r₂ : DictValue}
    (hr₁ : d₁[z]? = some r₁) (hr₂ : d₂[z]? = some r₂) (e : Var) :
    coeff r₁.varMapSum e = evalLinear r₂.varMapSum (d₁.direction e)

-- Bland.lean:164
theorem Dict.exists_mul_direction_pos {d₁ d₂ : Dict} (h₁ : d₁.WellFormed)
    (hsat : ∀ x, d₁.Sat x → d₂.Sat x) {z e : Var} {r₁ r₂ : DictValue}
    (hr₁ : d₁[z]? = some r₁) (hr₂ : d₂[z]? = some r₂) (hpos : 0 < coeff r₁.varMapSum e) :
    ∃ v, 0 < coeff r₂.varMapSum v * d₁.direction e v
```

The entering variable is the least improving one. It goes at the top of the
`PivotStep` section, not into `Proofs/SimplexPivot.lean`, whose module doc
says Bland's rule is not there:

```lean
-- Bland.lean:52
theorem le_of_coeff_pos_of_minKey?_filter_eq_some {expr : VarLitMapSum} {e : Var}
    (h : (expr.filter (fun _ c => c > 0)).minKey? = some e) {v : Var} (hv : 0 < coeff expr v) :
    e ≤ v
```

Everything the argument reads off one iteration. After this section no proof
mentions `simplexPivot.ratioTest`, `minKey?` or `pivot`, except the counting
lemma `pivot_varsBelow` and the fuel lemma of commit 4.

```lean
variable {z e l : Var} {d d' : Dict}

-- Bland.lean:194
theorem PivotStep.entering (h : PivotStep z d e l d') :
    ∃ rowz, d[z]? = some rowz ∧ 0 < coeff rowz.varMapSum e ∧
      ∀ v, 0 < coeff rowz.varMapSum v → e ≤ v

-- Bland.lean:204
theorem PivotStep.leaving (h : PivotStep z d e l d') :
    l ≠ z ∧ ∃ row, d[l]? = some row ∧ coeff row.varMapSum e < 0 ∧ 0 ≤ row.constant ∧
      ∀ (v : Var) (r : DictValue), v ≠ z → d[v]? = some r → coeff r.varMapSum e < 0 →
        0 ≤ r.constant →
        row.constant / (-coeff row.varMapSum e) ≤ r.constant / (-coeff r.varMapSum e) ∧
        (row.constant / (-coeff row.varMapSum e) = r.constant / (-coeff r.varMapSum e) →
          l ≤ v)

-- Bland.lean:216
theorem PivotStep.mem_iff (h : PivotStep z d e l d') (v : Var) :
    v ∈ d' ↔ v = e ∨ (v ∈ d ∧ v ≠ l)

-- Bland.lean:222
theorem PivotStep.leaving_mem (h : PivotStep z d e l d') : l ∈ d

-- Bland.lean:228
theorem PivotStep.entering_not_mem (hwf : d.WellFormed) (h : PivotStep z d e l d') : e ∉ d

-- Bland.lean:233
theorem PivotStep.entering_mem (h : PivotStep z d e l d') : e ∈ d'

-- Bland.lean:238
theorem PivotStep.leaving_not_mem (hwf : d.WellFormed) (h : PivotStep z d e l d') : l ∉ d'

-- Bland.lean:245
theorem PivotStep.feasible (hf : d.Feasible z) (h : PivotStep z d e l d') : d'.Feasible z

-- Bland.lean:253
theorem PivotStep.sat_iff (hf : d.Feasible z) (h : PivotStep z d e l d') (x : Assignment) :
    d'.Sat x ↔ d.Sat x

-- Bland.lean:265
theorem PivotStep.constants (hf : d.Feasible z) (h : PivotStep z d e l d') :
    ∃ rowz rowz' rowe', d[z]? = some rowz ∧ d'[z]? = some rowz' ∧ d'[e]? = some rowe' ∧
      0 < coeff rowz.varMapSum e ∧ 0 ≤ rowe'.constant ∧
      rowz'.constant = rowz.constant + coeff rowz.varMapSum e * rowe'.constant

-- Bland.lean:283
theorem PivotStep.objective_le (hf : d.Feasible z) (h : PivotStep z d e l d') :
    d.extend (fun _ => 0) z ≤ d'.extend (fun _ => 0) z

-- Bland.lean:293
theorem PivotStep.extend_zero_eq (hf : d.Feasible z) (h : PivotStep z d e l d')
    (hobj : d'.extend (fun _ => 0) z = d.extend (fun _ => 0) z) :
    d'.extend (fun _ => 0) = d.extend (fun _ => 0)
```

### Commit 3: `Proofs/Bland.lean`, second half

Its sections "Runs" and "No basis occurs twice in a run".

```lean
variable {z : Var} {n : Nat} {D : Nat → Dict} {E L : Nat → Var}

-- Bland.lean:328
theorem IsRun.feasible (hrun : IsRun z n D E L) (hf : (D 0).Feasible z) {k : Nat} (hk : k ≤ n) :
    (D k).Feasible z

-- Bland.lean:336
theorem IsRun.sat_iff (hrun : IsRun z n D E L) (hf : (D 0).Feasible z) {k : Nat} (hk : k ≤ n)
    (x : Assignment) : (D k).Sat x ↔ (D 0).Sat x

-- Bland.lean:346
theorem IsRun.objective_le (hrun : IsRun z n D E L) (hf : (D 0).Feasible z) {a b : Nat}
    (hab : a ≤ b) (hb : b ≤ n) :
    (D a).extend (fun _ => 0) z ≤ (D b).extend (fun _ => 0) z

-- Bland.lean:361
theorem IsRun.mem_of_mem (hrun : IsRun z n D E L) {v : Var} {a b : Nat} (hab : a ≤ b)
    (hb : b ≤ n) (hstay : ∀ k, a ≤ k → k < b → L k ≠ v) (hv : v ∈ D a) : v ∈ D b

-- Bland.lean:377
theorem IsRun.not_mem_of_not_mem (hrun : IsRun z n D E L) {v : Var} {a b : Nat} (hab : a ≤ b)
    (hb : b ≤ n) (hstay : ∀ k, a ≤ k → k < b → E k ≠ v) (hv : v ∉ D a) : v ∉ D b

-- Bland.lean:395
theorem IsRun.shift (hrun : IsRun z n D E L) {i m : Nat} (h : i + m ≤ n) :
    IsRun z m (fun k => D (i + k)) (fun k => E (i + k)) (fun k => L (i + k))

-- Bland.lean:400
theorem exists_max_lt (f : Nat → Nat) {n : Nat} (hn : 0 < n) :
    ∃ q, q < n ∧ ∀ k, k < n → f k ≤ f q
```

```lean
variable {z : Var} {n : Nat} {D : Nat → Dict} {E L : Nat → Var}

-- Bland.lean:442
theorem IsRun.basis_ne (hrun : IsRun z n D E L) (hf : (D 0).Feasible z) (hn : 0 < n) :
    ¬ ∀ v, v ∈ D 0 ↔ v ∈ D n

-- Bland.lean:561
theorem IsRun.basis_ne_of_lt (hrun : IsRun z n D E L) (hf : (D 0).Feasible z) {i j : Nat}
    (hij : i < j) (hj : j ≤ n) : ¬ ∀ v, v ∈ D i ↔ v ∈ D j
```

`IsRun.basis_ne` is the one long proof (about 115 lines in scratch). Keep its
comments: they are the steps of item 3 above.

### Commit 4: `Proofs/SimplexPivotTermination.lean`

New file, with the import lines in `Linear.lean`. Its sections "The bases of a
run are subsets of a fixed finite set" and "`simplexPivot` terminates".

```lean
-- Bland.lean:588
theorem exists_bound_of_list (rows : List (Var × DictValue)) :
    ∃ N, ∀ p, p ∈ rows → p.1 < N ∧ keyBound p.2.varMapSum ≤ N

-- Bland.lean:604
theorem Dict.exists_varsBelow (d : Dict) : ∃ N, d.VarsBelow N

-- Bland.lean:611
theorem Dict.VarsBelow.lt_of_mem {N : Nat} {d : Dict} (hN : d.VarsBelow N) {v : Var}
    (hv : v ∈ d) : v < N

-- Bland.lean:616
theorem pivot_varsBelow {l e : Var} {d d' : Dict} {N : Nat} (hN : d.VarsBelow N)
    (h : pivot l e d = .ok d') : d'.VarsBelow N

-- Bland.lean:638
theorem IsRun.varsBelow {z : Var} {n N : Nat} {D : Nat → Dict} {E L : Nat → Var}
    (hrun : IsRun z n D E L) (hN : (D 0).VarsBelow N) {k : Nat} (hk : k ≤ n) :
    (D k).VarsBelow N

-- Bland.lean:654
theorem basisCode_lt (d : Dict) (n : Nat) : basisCode d n < 2 ^ n

-- Bland.lean:663
theorem mem_iff_of_basisCode_eq {d d' : Dict} {n : Nat} (h : basisCode d n = basisCode d' n)
    {v : Var} (hv : v < n) : v ∈ d ↔ v ∈ d'

-- Bland.lean:687
theorem not_injective_of_lt {M : Nat} (f : Nat → Nat) (hlt : ∀ k, k ≤ M → f k < M)
    (hinj : ∀ i j, i < j → j ≤ M → f i ≠ f j) : False

-- Bland.lean:705
theorem IsRun.length_lt {z : Var} {n N : Nat} {D : Nat → Dict} {E L : Nat → Var}
    (hrun : IsRun z n D E L) (hf : (D 0).Feasible z) (hN : (D 0).VarsBelow N) : n < 2 ^ N
```

```lean
-- Bland.lean:733
theorem pivot_ne_outOfFuel (l e : Var) (d : Dict) : pivot l e d ≠ .error .outOfFuel

-- Bland.lean:750
theorem exists_isRun_of_outOfFuel {fuel : Nat} {z : Var} {d : Dict}
    (h : simplexPivot fuel z d = .error .outOfFuel) :
    ∃ (D : Nat → Dict) (E L : Nat → Var), D 0 = d ∧ IsRun z fuel D E L

-- Bland.lean:789
theorem simplexPivot_terminates_of_varsBelow {z : Var} {d : Dict} {N : Nat} (hf : d.Feasible z)
    (hz : z ∈ d) (hN : d.VarsBelow N) : ∃ r, simplexPivot (2 ^ N) z d = .ok r

-- Bland.lean:802
theorem simplexPivot_terminates (z : Var) (d : Dict) (hf : d.Feasible z) (hz : z ∈ d) :
    ∃ fuel r, simplexPivot fuel z d = .ok r
```

`simplexPivot_terminates_of_varsBelow` is more than the brief asks: it names
enough fuel, `2 ^ N`. It costs nothing, since the proof goes through it.

## Staging

Each commit builds and passes the checks on its own. Lines are scratch lines
plus an allowance for module docs.

| Commit | Files | Scratch sections (lines) | Library lines, about | Needs |
| --- | --- | --- | --- | --- |
| 1 `feat(proofs)`: general lemmas for the termination proof | `MapLemmas.lean`, `LinearExpr.lean` | `Least` (first lemma), `Signs` (32) | 60 | core: `TreeMap.minKey?_eq_some_iff_mem_and_forall`, `TreeMap.getElem?_filter'`, `Nat.isLE_compare`, `Rat.mul_pos`, `Rat.mul_nonneg`, `Rat.mul_neg`, `Rat.neg_mul`; library: `evalLinear_nonpos` |
| 2 `feat(proofs)`: Bland's identity and one iteration of the loop | `Bland.lean` (new), `Linear.lean` | `Direction` (73), `Least` (second lemma), `PivotStep` (128) | 310 | commit 1; `Dict.lean`: `sat_extend`, `extend_single_of_getElem?_eq_some`, `extend_zero_of_getElem?_eq_some`, `extend_zero_of_not_mem`, `extend_of_getElem?_eq_none`, `eq_of_sat_of_agree`, `DictValue.value_add_mul`, `WellFormed.not_mem_of_coeff_ne_zero`; `Pivot.lean`: `mem_of_pivot_eq_ok`, `pivot_constant`, `getElem?_of_pivot_eq_ok`, `pivotEnteringRow_constant`; `SimplexPivot.lean`: `ratioTest_eq_some`, `simplexPivot_step`, `coeff_pos_of_minKey?_filter_eq_some`; `MapLemmas.lean`: `div_nonneg_of_pos` |
| 3 `feat(proofs)`: no basis occurs twice in a run | `Bland.lean` | `Run` (108), `NoRepeat` (134) | 270 | commits 1 and 2; `Dict.extend_eq_of_sat_iff` |
| 4 `feat(proofs)`: prove `simplexPivot` terminates | `SimplexPivotTermination.lean` (new), `Linear.lean` | `Counting` (139), `Terminates` (84) | 290 | commit 3; `Fuel.lean`: the four conditional equations of `simplexPivot_succ`; `ExceptLemmas.lean`: `ok_bind`, `error_bind`; `SimplexPivot.lean`: `simplexPivot_error`; `Pivot.lean`: `pivot_eq_ok_iff`, `pivot_eq_ok`, `pivot_eq_error_basic`, `pivot_eq_error_nonbasic`, `getElem?_updatedRows_eq_some_iff`, `mem_pivotEnteringRow`, `mem_substitute`; `LinearExpr.lean`: `keyBound`, `lt_keyBound`; core: `List.Nodup.length_le_of_subset`, `List.pairwise_map`, `List.pairwise_lt_range`, `List.Pairwise.imp_of_mem` |

`Bland.lean` ends at about 580 lines over two commits, each under 500.

## Shared files

Other branches are adding to `LinearExpr.lean`, `MapLemmas.lean`, `Dict.lean`
and `Feasible.lean`.

- This branch adds to two of them, in commit 1 only: the three named sections
  above (`RatMulSign` in `MapLemmas.lean`; `PositiveTerm` and `LeastKey` in
  `LinearExpr.lean`), four lemmas, about 50 lines. Each is general: none
  mentions a dictionary or the solver.
- Do not edit the contents lists in the headers of those two files; the
  orchestrator merges them. List the additions in the report.
- `Dict.lean`, `Feasible.lean`, `Pivot.lean`, `SimplexPivot.lean` and
  `Fuel.lean` are not edited.
- `Linear.lean` gains `import Linear.Simplex.Proofs.Bland` (commit 2) and
  `import Linear.Simplex.Proofs.SimplexPivotTermination` (commit 4), at the
  end.
- The file name `Proofs/Termination.lean` is taken by `proof/sound`.

## Rules

As for the other proof branches:

- Lean 4.36.0, core and `Std` only. No Mathlib: the proof does not need it.
- No `sorry`, `axiom`, `native_decide`, `unsafe` or `partial`; the standard
  axioms only; no warnings; `autoImplicit false`.
- A doc comment on every definition and theorem, saying what it is for; a
  module doc on each new file in the style of `Proofs/SimplexPivot.lean` (what
  the file proves, the main theorems quoted, how the proofs are organised,
  what is not there, conventions).
- `simp only [...]` and named lemmas, no bare `simp`. No lemma here is
  `@[simp]`. `Rat` arithmetic is closed by `grind` or a named `Rat.*` lemma.
- Nothing of the solver is unfolded. The scratch never unfolds `simplexPivot`,
  `simplexPivot.ratioTest`, `pivot` or `Dict.extend`; it uses the equations of
  `Proofs/Fuel.lean` and the lemmas of `Proofs/Pivot.lean`,
  `Proofs/SimplexPivot.lean` and `Proofs/Dict.lean`. Keep it so.
- On the result of a map operation the predicates are written
  `Dict.Feasible z (…)`; see the module doc of `Proofs/Dict.lean`.
- `omega` does not use a hypothesis whose type is written with `Var`, such as
  `E p ≠ E q` or `e ≤ v`: it reads `Nat` only. For facts about variables use
  named lemmas (`Nat.lt_of_le_of_ne`, `Nat.not_le_of_lt`), as the scratch does.
  `omega` is fine for positions and for `basisCode`.
- No git writes by the implementer beyond what its brief allows; nothing
  edited outside the files named here.

## Out of scope

- `Terminates solve`, `Correct solve`, the total solver: `proof/sound` and
  after. This branch delivers the one hypothesis they wait for.
- The pivots of `removeBasic`: not selected by the loop, and finitely many by
  construction.
- A good bound on the number of pivots. `2 ^ N` with `N` above every variable
  is enough for "terminates" and is not meant as a cost.
- That the run is periodic, that the selection depends on the dictionary only
  through coefficients, uniqueness of the run: true and not needed.
- Any other pivoting rule. The proof is specific to Bland's: it uses "least
  improving variable enters" once (`PivotStep.entering`) and "least variable
  among tied rows leaves" once (`PivotStep.leaving`). If the Haskell's
  `perf/dantzig-entering` branch is ever mirrored, `IsRun.basis_ne` has to be
  redone.

## Verification and report

- From a clean build directory: `nix develop -c lake build` and
  `nix develop -c lake build Test`, no warnings.
- Banned-word grep over the new and edited files.
- `#print axioms` for every new theorem, into
  `docs/process/proof-bland/axioms.out`.
- The statement check at the end of `scratch/Bland.lean` (an `example` whose
  type is the statement `proof/sound` takes), against the library theorem.
- Once commit 1 is in, `scratch/Bland.lean` no longer compiles against the
  library: its copies of the four general lemmas have the library's names.
  That is expected. Do not edit the scratch to keep it building.
- Report (`docs/process/proof-bland/report.md`): every definition and theorem
  with its final statement, deviations from this plan and why, the additions
  to shared files, what was hard.

## Questions for the plan reviewer

1. **Where the identity lives.** `Dict.direction` and Bland's identity are
   about dictionaries only and would fit `Proofs/Dict.lean`, after "A
   well-formed dictionary is determined by its basis and its solutions". The
   plan puts them in `Bland.lean` to keep `Dict.lean`, which other branches
   edit, untouched, and because nothing else uses them.
2. **`simplexPivot_terminates_of_varsBelow`.** Keep it as a stated result, or
   make it a step of the proof and mark `Dict.VarsBelow` as internal too?
3. **Two files or one.** `SimplexPivotTermination.lean` could be the last
   sections of `Bland.lean` (about 870 lines in all). Two files keep "no basis
   twice", which is the mathematics, apart from the counting.

---

# Revision 2: changes agreed in plan review round 1

Every point of `plan-review-round1.md` is accepted as written (the reviewer
needs no second round). **Where this section and the text above differ, this
section wins.**

1. **Base (review point 6).** The branch is on `proof/sound` (d9a5086), the
   stack tip. The scratch compiles there unchanged.
2. **`basisCode` doc comment (point 4):** "The basic variables below `n`, as a
   number below `2 ^ n`: its `n` binary digits, most significant first, say
   whether `0, 1, …, n - 1` are basic. So variable `v` is bit `n - 1 - v`."
   The definition is unchanged.
3. **Marking of definitions (point 5).** `Dict.direction`, `basisCode`,
   `seqCons`: "For the proofs of this file only." plus the module-doc bullet,
   as `Proofs/SimplifySystem.lean` does. `PivotStep`, `IsRun`: "For the proofs
   of `Proofs/Bland.lean` and `Proofs/SimplexPivotTermination.lean` only.",
   and both module docs say no main theorem mentions them.
   `Dict.VarsBelow` is not internal: the module doc of
   `SimplexPivotTermination.lean` lists it under "The definitions a reader has
   to trust" for `simplexPivot_terminates_of_varsBelow` (and says a reader of
   `simplexPivot_terminates` need not read it). That theorem's doc comment
   says `2 ^ N` is a bound for the proof, not a cost (the longest of 6.96
   million test runs made 13 pivots).
4. **Out of scope (point 6).** The sentences of `Proofs/Termination.lean` and
   `Proofs/Sound.lean` that say termination of `simplexPivot` is not proved
   yet become out of date after commit 4. This branch does not edit those
   files; the final branch rewrites them. List them in the report.
5. **Verification (point 7).** Add the check file
   `docs/process/proof-bland/impl-check/Compose.lean` with the two lines of
   the review (expected: no output). `Proofs/Bland.lean` imports
   `Linear.Simplex.Proofs.SimplexPivot`; `Proofs/SimplexPivotTermination.lean`
   imports `Linear.Simplex.Proofs.Bland`; neither imports a phase-one,
   phase-two or soundness file.
6. **Optional (point 8), taken:** `not_mul_pos_of_pos_of_neg` by the one-line
   proof from `Rat.mul_pos_iff_of_pos_left`.
7. **The planner's questions:** the identity stays in `Bland.lean`;
   `simplexPivot_terminates_of_varsBelow` is kept as a stated result; two
   files.
