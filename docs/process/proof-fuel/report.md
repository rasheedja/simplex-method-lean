# Report: more fuel never changes an answer

Branch `proof/fuel`. The brief is carried out in full: both modules exist, the
lemma is added to `MapLemmas.lean`, `Linear.lean` imports the two modules, and
both targets build with no errors and no warnings from a clean build
directory. Every new declaration depends on at most `propext`,
`Classical.choice`, `Quot.sound`. No statement of the plan or the review turned
out false, and none was weakened. No git writes were made, and the reviewer's
`scratch/` folder was not edited.

The two results the plan's intention asks for:

```lean
theorem solve_fuelMonotone : FuelMonotone solve

theorem only_error_is_outOfFuel (h : Terminates solve) {e : SolverError}
    (he : twoPhaseSimplex fuel domainMap objs constraints = .error e) : e = .outOfFuel
```

In the second, `fuel`, `domainMap`, `objs` and `constraints` are implicit.
Both are stated against the definitions of `SpecTermination.lean`, which
`Fuel.lean` imports; the copies in `Port.lean` are not carried over.

## What was produced

| File | Change |
|---|---|
| `Linear/Simplex/Proofs/ExceptLemmas.lean` | new, 357 lines, 25 theorems; imports nothing |
| `Linear/Simplex/Proofs/Fuel.lean` | new, 500 lines, 34 theorems, 1 definition (`Refines`), 2 `example`s |
| `Linear/Simplex/Proofs/MapLemmas.lean` | `mapAccumLM_eq_ok_of_forall` added at the end of the `MapAccumLM` section, after `length_of_mapAccumLM_eq_ok`; one clause added to the contents list of the file header |
| `Linear.lean` | two import lines |
| `docs/process/proof-fuel/impl-check/Axioms.lean` | the `#print axioms` file, and a completeness check |
| `docs/process/proof-fuel/impl-check/Statements.lean` | every statement of the plan and the review as written there, closed with the library theorem |
| `docs/process/proof-fuel/impl-check/Usage.lean` | the library applied to the shapes later proofs will meet |
| `docs/process/proof-fuel/axioms.out` | output of `Axioms.lean` |

`Fuel.lean` imports `SpecTermination`, `Solver/TwoPhase` and `ExceptLemmas`.
`ExceptLemmas.lean` mentions nothing of the solver.

The three files under `impl-check/` are outside the four source files the
brief names. They are check files, as on `proof/linear-expr`; nothing in the
build depends on them, and they can be deleted without touching the
development.

## Deviations from the plan and the review

None changes what a statement says. `impl-check/Statements.lean` restates each
statement in the words of the plan or the review (for item 1, of
`scratch/PlanReview.lean`) and closes it with the library theorem in one step;
it compiles with exit 0.

### Which arguments are implicit

The plan names the theorems of items 1 to 5 without fixing their binders, and
the scratch files give them explicit arguments throughout. In the library:

| Theorems | Library form | Scratch form |
|---|---|---|
| the eight `f_refines` | `{fuel fuel' : Nat} (hle : fuel ≤ fuel')`, then the arguments of `f`, explicit | `(fuel fuel' : Nat) (hle : fuel ≤ fuel')`, then the arguments. `simplexPivot_refines` alone had another shape: `(objectiveVar : Var) : ∀ (fuel fuel' : Nat) (dictionary : Dict), fuel ≤ fuel' → …` |
| the eight `f_eq_ok_of_le`, `impossible_persists` | `{fuel fuel'} (hle : fuel ≤ fuel')`, the rest implicit, then the hypothesis | `impossible_persists` had every argument explicit |
| `solve_eq_some_iff` | every argument implicit | every argument explicit |
| `only_error_is_outOfFuel` | `(h : Terminates solve) {e} (he : … = .error e)`, the rest implicit | every argument explicit; the plan writes `∀ fuel dm objs cs e` |

The two amounts of fuel are fixed by `hle`, and the other arguments by the
hypothesis, so a call is `simplexPivot_eq_ok_of_le hle h` or
`only_error_is_outOfFuel hterm he`. All eight `f_refines` now have the same
shape.

The statements of review points 3, 5, 6 and 7 (`Refines.eq_*`,
`twoPhaseSimplex_ok_unique`, `ExceptLemmas`, the `simplexPivot` equations) have
the binders the review gives.

### Universes: three generalisations

| Lemmas | Review | Library |
|---|---|---|
| the eight `mapM` lemmas, the four `foldlM` lemmas | `{ε : Type u} {α β : Type v}` | the element type of the list is in its own universe: `{α : Type w}` |
| `map_of_mapM_eq_ok` | `{δ : Type v}` | `{δ : Type x}` |
| `mapAccumLM_eq_ok_of_forall` | `σ α β` all in `Type v` | the variables of the `MapAccumLM` section, `ε σ α β` each in its own universe, as review round 2 allows |

`mapM_refines` likewise takes `{α : Type u}` for the inputs. The lemmas about
`>>=` keep `{α β : Type v}`: `Except ε` forces the two types of a bind into one
universe. `Usage.lean` has an instance of each generalisation.

### Names the plan left open

Item 2 gives the eight "answer is kept" theorems no names. They are
`<f>_eq_ok_of_le`:

`simplexPivot_eq_ok_of_le`, `runPhaseOne_eq_ok_of_le`,
`findFeasibleSolutionReserving_eq_ok_of_le`, `findFeasibleSolution_eq_ok_of_le`,
`optimizeFeasibleSystem_eq_ok_of_le`, `optimizeOne_eq_ok_of_le`,
`optimizeAllObjectives_eq_ok_of_le`, `twoPhaseSimplex_eq_ok_of_le`.

`impossible_persists` keeps the name the plan gives it. It is the one theorem
of that section not named after its function; in the pattern of the others it
would be `twoPhaseSimplex_eq_impossible_of_le`. I did not rename it, because
the plan names it. Say if it should be renamed.

The two conditional equations lifted from `Prove.lean` take the review's
names: `simplexPivot_missing_row` is `simplexPivot_succ_of_missing`, and
`simplexPivot_optimal` is `simplexPivot_succ_of_optimal`.

### Additions beyond the listed deliverables

- `Refines.trans`. It is in `scratch/PlanReview.lean` but not in the list of
  Revision 2 item 3. Nothing in the branch uses it; `Usage.lean` has one use
  (fuel raised in two steps).
- Two `example`s under the definition of `Refines`, which check the two claims
  of its docstring: `Refines (.error .outOfFuel) (.ok 0)` holds, and
  `Refines (.ok 0) (.error .outOfFuel)` does not.
- In the header of `MapLemmas.lean`, the contents line for `mapAccumLM` now
  ends "and the introduction form that shows a run answers".

Each can be deleted without touching anything else.

### Not lifted, as Revision 2 item 1 says

`Prove.lean` section 4 (`simplexPivot_fuel_succ` and the `_fuel_mono`
theorems), `bind_congr_ok`, `mapM_congr_ok`, and the three lemmas already in
`MapLemmas.lean` (`getElem?_withoutKeys`, `mem_withoutKeys`, `minimumBy_mem`).
`optimizeAllObjectives_terminates` of `PlanReview.lean` is a step of
`Terminates solve`, which is out of scope; it is kept as the first check of
`Usage.lean`, proved with the library's names.

### A consequence for the reviewer's scratch file

`scratch/PlanReview.lean` no longer compiles as it stands. It imports
`MapLemmas.lean` and declares `Linear.Simplex.mapAccumLM_eq_ok_of_forall`
itself, so Lean now reports one error, "has already been declared", at its
line 198. That is the lemma arriving where the plan puts it. The file was not
edited. `Port.lean` and `Prove.lean` do not import the new modules; both still
give exit 0 and no error.

## What was lifted, and what is new

| Source | Theorems |
|---|---|
| `termination-spec/scratch/Port.lean` | `Refines` (the definition, unchanged), `Refines.refl`, `Refines.bind`, `mapM_refines`, `simplexPivot_refines`, `runPhaseOne_refines`, `findFeasibleSolutionReserving_refines`, `optimizeFeasibleSystem_refines`, `optimizeOne_refines`, `twoPhaseSimplex_refines`, `solve_eq_some_iff`, `solve_fuelMonotone`, `impossible_persists`, `only_error_is_outOfFuel` |
| `port-two-phase/review-scratch/prove/Prove.lean` | `bind_eq_ok`, `pure_eq_ok`, `throw_ne_ok`, `ok_bind`, `map_of_mapM_eq_ok`, `simplexPivot_zero`, `simplexPivot_succ_of_missing`, `simplexPivot_succ_of_optimal` |
| `proof-fuel/scratch/PlanReview.lean` only (the plan reviewer's proofs) | `pure_eq`, `throw_eq`, `error_bind`, `bind_eq_error`, `pure_ne_error`, `throw_eq_error`, `eq_ok_or_eq_error`, `toOption_eq_some`, `toOption_eq_none`, the other seven `mapM` lemmas, the four `foldlM` lemmas, `mapAccumLM_eq_ok_of_forall`, `Refines.eq_ok`, `Refines.eq_impossible`, `Refines.eq_outOfFuel`, `Refines.trans`, `findFeasibleSolution_refines`, `optimizeAllObjectives_refines`, `twoPhaseSimplex_ok_unique`, `simplexPivot_succ` in the form that ends in the bind, `simplexPivot_succ_of_unbounded`, `simplexPivot_succ_of_pivot` |
| new on this branch | the eight `f_eq_ok_of_le` theorems. Each is `Refines.eq_ok` applied to `f_refines`; no scratch file states them |

`PlanReview.lean` also has its own proof of every theorem in the first two
rows, and the library started from that file, as the plan says.

How the proofs differ from the scratch proofs:

- The two new modules contain no call of `simp`. The scratch proofs of the
  `Except` lemmas were `cases x <;> simp [bind, Except.bind]` and
  `simp [pure, Except.pure]`; they are now `cases` with `rw [ok_bind]`,
  `rw [error_bind]`, `rw [pure_eq, Except.ok.injEq]`. `Fuel.lean` uses
  `dsimp only` nine times, with no lemma, to reduce a `let` or a `match` on a
  constructor.
- `simplexPivot_refines` rewrites with `simplexPivot_zero` and
  `simplexPivot_succ` where the scratch had `simp only [simplexPivot]`, and
  takes `fuel'` apart with `cases` where the scratch had `omega`. So the
  section on the fuel equations comes before the section on `f_refines`.
- `twoPhaseSimplex_refines` uses `optimizeAllObjectives_refines`; in
  `Port.lean` that step was inline.
- `solve_fuelMonotone`, `twoPhaseSimplex_ok_unique` and the second half of
  `only_error_is_outOfFuel` go through `twoPhaseSimplex_eq_ok_of_le`.
- `solve_eq_some_iff` states what `solve` unfolds to with `show`, then is
  `toOption_eq_some`.

## Which lemmas are `simp`

Four, all in `ExceptLemmas.lean`, as Revision 2 item 6 says: `pure_eq_ok`,
`throw_ne_ok`, `pure_ne_error`, `throw_eq_error`. `pure_eq` and `throw_eq` are
not. Nothing in `Fuel.lean` is `simp`, and `mapAccumLM_eq_ok_of_forall` is not.
The last command of `Statements.lean` reads this off the environment and fails
if it is otherwise; it prints

```
simp lemmas of the two new modules: #[Linear.Simplex.pure_eq_ok, Linear.Simplex.pure_ne_error, Linear.Simplex.throw_eq_error, Linear.Simplex.throw_ne_ok]
as expected: the four pure/throw lemmas, and nothing else
```

`Usage.lean` checks that `simp at h` and `simpa using h` decide the four kinds
of leaf with them.

## Shapes of the solver that a proof has to work around

The plan asks for these. No definition was reshaped, and none needs to be.

- `runPhaseOne` and `twoPhaseSimplex` bind pairs with `let (a, b) := …` before
  their first `←`. After `unfold`, the bind is under those `let`s, and
  `dsimp only` brings it to the head. Both proofs start
  `unfold f; dsimp only; refine Refines.bind …`.
- The entering-variable test of `simplexPivot` is `fun _ coeff => coeff > 0`
  used as a `Bool` function, so the term Lean stores is `decide (coeff > 0)`.
  The proof of `simplexPivot_succ` does `cases` on that expression and has to
  write the `decide`. The statements are not affected: `Statements.lean` closes
  the review's text with the theorem.
- `optimizeAllObjectives.optimizeOne` takes its pair by pattern matching, so
  `optimizeOne_refines` takes `pair` apart before `unfold`.

One note about a tactic, found while writing `Usage.lean`, for whoever writes
the next proofs. `split at h` on `h : (if c then a else b) = _` with `c`
already a hypothesis gave two cases in which `h` was the `then` branch both
times; the second case has `c` and `¬c` in context and can still be closed,
but not by looking at `h`. `simp only [hc, ↓reduceIte] at h` does what is
wanted. (`if_pos` and `if_neg` are deprecated in this toolchain, as the
previous report notes.)

## What was hard

Nothing blocked. One compile round on the library: in the error case of
`bind_eq_error` the two sides of the `↔` are equations between errors of
different result types (`Except ε β` on the left, `Except ε α` on the right),
so a hypothesis of one is not a proof of the other; `cases h` does it.
`Usage.lean` and `Statements.lean` each failed once on mistakes of their own
(a deprecated name, the `split` behaviour above, a shadowed variable); neither
failure was about the library.

## Every statement

Copied from the source by script. Each theorem has a doc comment there saying
what it is for. All are in `namespace Linear.Simplex`. A `variable` line gives
the binders of the theorems that follow it in the same block.

### `Linear/Simplex/Proofs/ExceptLemmas.lean` (25 theorems)

**`pure`, `throw` and `>>=`**

```lean
variable {ε : Type u} {α β : Type v}
theorem pure_eq (a : α) : (pure a : Except ε α) = .ok a
theorem throw_eq (e : ε) : (throw e : Except ε α) = .error e
theorem ok_bind (a : α) (f : α → Except ε β) : ((.ok a : Except ε α) >>= f) = f a
theorem error_bind (e : ε) (f : α → Except ε β) :
    ((.error e : Except ε α) >>= f) = .error e
theorem bind_eq_ok {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b
theorem bind_eq_error {x : Except ε α} {f : α → Except ε β} {e : ε} :
    (x >>= f) = .error e ↔ x = .error e ∨ ∃ a, x = .ok a ∧ f a = .error e
@[simp] theorem pure_eq_ok {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b
@[simp] theorem throw_ne_ok {e : ε} {b : α} : (throw e : Except ε α) ≠ .ok b
@[simp] theorem pure_ne_error {a : α} {e : ε} : (pure a : Except ε α) ≠ .error e
@[simp] theorem throw_eq_error {e e' : ε} : (throw e : Except ε α) = .error e' ↔ e = e'
theorem eq_ok_or_eq_error (x : Except ε α) : (∃ a, x = .ok a) ∨ ∃ e, x = .error e
```

**`Except.toOption`**

```lean
variable {ε : Type u} {α : Type v}
theorem toOption_eq_some {x : Except ε α} {b : α} : x.toOption = some b ↔ x = .ok b
theorem toOption_eq_none {x : Except ε α} : x.toOption = none ↔ ∃ e, x = .error e
```

**`List.mapM`**

```lean
variable {ε : Type u} {α : Type w} {β : Type v}
theorem mapM_nil_eq_ok {f : α → Except ε β} {ys : List β} :
    ([] : List α).mapM f = .ok ys ↔ ys = []
theorem mapM_cons_eq_ok {f : α → Except ε β} {x : α} {xs : List α} {ys : List β} :
    (x :: xs).mapM f = .ok ys ↔
      ∃ y ys', f x = .ok y ∧ xs.mapM f = .ok ys' ∧ ys = y :: ys'
theorem length_of_mapM_eq_ok {f : α → Except ε β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) : ys.length = xs.length
theorem getElem_of_mapM_eq_ok {f : α → Except ε β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) (i : Nat) (hx : i < xs.length) (hy : i < ys.length) :
    f xs[i] = .ok ys[i]
theorem exists_of_mem_of_mapM_eq_ok {f : α → Except ε β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) {y : β} (hy : y ∈ ys) : ∃ x ∈ xs, f x = .ok y
theorem map_of_mapM_eq_ok {δ : Type x} {f : α → Except ε β} {g : β → δ} {g' : α → δ}
    (hfg : ∀ x y, f x = .ok y → g y = g' x) {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) : ys.map g = xs.map g'
theorem mapM_eq_ok_of_forall {f : α → Except ε β} {xs : List α}
    (h : ∀ x ∈ xs, ∃ y, f x = .ok y) : ∃ ys, xs.mapM f = .ok ys
theorem exists_of_mapM_eq_error {f : α → Except ε β} {xs : List α} {e : ε}
    (h : xs.mapM f = .error e) : ∃ x ∈ xs, f x = .error e
```

**`List.foldlM`**

```lean
variable {ε : Type u} {α : Type w} {β : Type v}
theorem foldlM_nil_eq_ok {f : β → α → Except ε β} {b r : β} :
    ([] : List α).foldlM f b = .ok r ↔ b = r
theorem foldlM_cons_eq_ok {f : β → α → Except ε β} {b r : β} {x : α} {xs : List α} :
    (x :: xs).foldlM f b = .ok r ↔ ∃ b', f b x = .ok b' ∧ xs.foldlM f b' = .ok r
theorem foldlM_eq_ok_induction {f : β → α → Except ε β} (P : β → Prop) {xs : List α} {b r : β}
    (h : xs.foldlM f b = .ok r) (h0 : P b)
    (hstep : ∀ b x b', x ∈ xs → P b → f b x = .ok b' → P b') : P r
theorem foldlM_eq_ok_of_forall {f : β → α → Except ε β} (P : β → Prop) {xs : List α} {b : β}
    (h0 : P b) (hstep : ∀ b x, x ∈ xs → P b → ∃ b', f b x = .ok b' ∧ P b') :
    ∃ r, xs.foldlM f b = .ok r ∧ P r
```

### `Linear/Simplex/Proofs/Fuel.lean` (34 theorems, 1 definition)

`open Std`, so `TreeSet` is `Std.TreeSet`.

**`Refines`**

```lean
def Refines {α : Type} (a b : Except SolverError α) : Prop := a = b ∨ a = .error .outOfFuel
theorem Refines.refl {α : Type} (a : Except SolverError α) : Refines a a
theorem Refines.bind {α β : Type} {a b : Except SolverError α}
    {k k' : α → Except SolverError β} (hab : Refines a b) (hk : ∀ x, Refines (k x) (k' x)) :
    Refines (a >>= k) (b >>= k')
theorem mapM_refines {α : Type u} {β : Type} {g g' : α → Except SolverError β}
    (h : ∀ x, Refines (g x) (g' x)) (l : List α) : Refines (l.mapM g) (l.mapM g')
theorem Refines.eq_ok {α : Type} {a b : Except SolverError α} (h : Refines a b) {r : α}
    (ha : a = .ok r) : b = .ok r
theorem Refines.eq_impossible {α : Type} {a b : Except SolverError α} (h : Refines a b)
    {m : String} (ha : a = .error (.impossible m)) : b = .error (.impossible m)
theorem Refines.eq_outOfFuel {α : Type} {a b : Except SolverError α} (h : Refines a b)
    (hb : b = .error .outOfFuel) : a = .error .outOfFuel
theorem Refines.trans {α : Type} {a b c : Except SolverError α} (hab : Refines a b)
    (hbc : Refines b c) : Refines a c
```

**The fuel equations of `simplexPivot`**

```lean
theorem simplexPivot_zero (v : Var) (d : Dict) : simplexPivot 0 v d = .error .outOfFuel
theorem simplexPivot_succ (fuel : Nat) (v : Var) (d : Dict) :
    simplexPivot (fuel + 1) v d =
      match d[v]? with
      | none => .error (.impossible "simplexPivot: objective row missing from the dictionary")
      | some objectiveRow =>
        match (objectiveRow.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? with
        | none => .ok (some d)
        | some pivotNonBasicVar =>
          match simplexPivot.ratioTest v d pivotNonBasicVar with
          | none => .ok none
          | some pivotBasicVar =>
            pivot pivotBasicVar pivotNonBasicVar d >>= simplexPivot fuel v
theorem simplexPivot_succ_of_missing {fuel : Nat} {v : Var} {d : Dict} (h : d[v]? = none) :
    simplexPivot (fuel + 1) v d
      = .error (.impossible "simplexPivot: objective row missing from the dictionary")
theorem simplexPivot_succ_of_optimal {fuel : Nat} {v : Var} {d : Dict} {row : DictValue}
    (h : d[v]? = some row)
    (hopt : (row.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? = none) :
    simplexPivot (fuel + 1) v d = .ok (some d)
theorem simplexPivot_succ_of_unbounded {fuel : Nat} {v : Var} {d : Dict} {row : DictValue}
    {e : Var} (h : d[v]? = some row)
    (he : (row.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? = some e)
    (hr : simplexPivot.ratioTest v d e = none) :
    simplexPivot (fuel + 1) v d = .ok none
theorem simplexPivot_succ_of_pivot {fuel : Nat} {v : Var} {d : Dict} {row : DictValue}
    {e l : Var} (h : d[v]? = some row)
    (he : (row.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? = some e)
    (hr : simplexPivot.ratioTest v d e = some l) :
    simplexPivot (fuel + 1) v d = pivot l e d >>= simplexPivot fuel v
```

**More fuel refines every fueled function**

```lean
variable {fuel fuel' : Nat}
theorem simplexPivot_refines (hle : fuel ≤ fuel') (objectiveVar : Var) (dictionary : Dict) :
    Refines (simplexPivot fuel objectiveVar dictionary)
      (simplexPivot fuel' objectiveVar dictionary)
theorem runPhaseOne_refines (hle : fuel ≤ fuel') (reservedVars : TreeSet Var)
    (system : List PolyConstraint) :
    Refines (runPhaseOne fuel reservedVars system) (runPhaseOne fuel' reservedVars system)
theorem findFeasibleSolutionReserving_refines (hle : fuel ≤ fuel') (reservedVars : TreeSet Var)
    (system : List PolyConstraint) :
    Refines (findFeasibleSolutionReserving fuel reservedVars system)
      (findFeasibleSolutionReserving fuel' reservedVars system)
theorem findFeasibleSolution_refines (hle : fuel ≤ fuel') (system : List PolyConstraint) :
    Refines (findFeasibleSolution fuel system) (findFeasibleSolution fuel' system)
theorem optimizeFeasibleSystem_refines (hle : fuel ≤ fuel') (objFunction : ObjectiveFunction)
    (feasibleSystem : FeasibleSystem) :
    Refines (optimizeFeasibleSystem fuel objFunction feasibleSystem)
      (optimizeFeasibleSystem fuel' objFunction feasibleSystem)
theorem optimizeOne_refines (hle : fuel ≤ fuel') (originalVars : TreeSet Var)
    (transforms : List VarTransform) (feasibleSystem : FeasibleSystem)
    (pair : ObjectiveFunction × ObjectiveFunction) :
    Refines (optimizeAllObjectives.optimizeOne fuel originalVars transforms feasibleSystem pair)
      (optimizeAllObjectives.optimizeOne fuel' originalVars transforms feasibleSystem pair)
theorem optimizeAllObjectives_refines (hle : fuel ≤ fuel') (originalVars : TreeSet Var)
    (transforms : List VarTransform) (feasibleSystem : FeasibleSystem)
    (objPairs : List (ObjectiveFunction × ObjectiveFunction)) :
    Refines (optimizeAllObjectives fuel originalVars transforms feasibleSystem objPairs)
      (optimizeAllObjectives fuel' originalVars transforms feasibleSystem objPairs)
theorem twoPhaseSimplex_refines (hle : fuel ≤ fuel') (domainMap : VarDomainMap)
    (objs : List ObjectiveFunction) (constraints : List PolyConstraint) :
    Refines (twoPhaseSimplex fuel domainMap objs constraints)
      (twoPhaseSimplex fuel' domainMap objs constraints)
```

**An answer is kept when fuel is added**

```lean
variable {fuel fuel' : Nat}
theorem simplexPivot_eq_ok_of_le (hle : fuel ≤ fuel') {objectiveVar : Var} {dictionary : Dict}
    {result : Option Dict} (h : simplexPivot fuel objectiveVar dictionary = .ok result) :
    simplexPivot fuel' objectiveVar dictionary = .ok result
theorem runPhaseOne_eq_ok_of_le (hle : fuel ≤ fuel') {reservedVars : TreeSet Var}
    {system : List PolyConstraint} {result : Option FeasibleSystem}
    (h : runPhaseOne fuel reservedVars system = .ok result) :
    runPhaseOne fuel' reservedVars system = .ok result
theorem findFeasibleSolutionReserving_eq_ok_of_le (hle : fuel ≤ fuel')
    {reservedVars : TreeSet Var} {system : List PolyConstraint} {result : Option FeasibleSystem}
    (h : findFeasibleSolutionReserving fuel reservedVars system = .ok result) :
    findFeasibleSolutionReserving fuel' reservedVars system = .ok result
theorem findFeasibleSolution_eq_ok_of_le (hle : fuel ≤ fuel') {system : List PolyConstraint}
    {result : Option FeasibleSystem} (h : findFeasibleSolution fuel system = .ok result) :
    findFeasibleSolution fuel' system = .ok result
theorem optimizeFeasibleSystem_eq_ok_of_le (hle : fuel ≤ fuel') {objFunction : ObjectiveFunction}
    {feasibleSystem : FeasibleSystem} {result : OptimisationOutcome}
    (h : optimizeFeasibleSystem fuel objFunction feasibleSystem = .ok result) :
    optimizeFeasibleSystem fuel' objFunction feasibleSystem = .ok result
theorem optimizeOne_eq_ok_of_le (hle : fuel ≤ fuel') {originalVars : TreeSet Var}
    {transforms : List VarTransform} {feasibleSystem : FeasibleSystem}
    {pair : ObjectiveFunction × ObjectiveFunction} {result : ObjectiveResult}
    (h : optimizeAllObjectives.optimizeOne fuel originalVars transforms feasibleSystem pair
      = .ok result) :
    optimizeAllObjectives.optimizeOne fuel' originalVars transforms feasibleSystem pair
      = .ok result
theorem optimizeAllObjectives_eq_ok_of_le (hle : fuel ≤ fuel') {originalVars : TreeSet Var}
    {transforms : List VarTransform} {feasibleSystem : FeasibleSystem}
    {objPairs : List (ObjectiveFunction × ObjectiveFunction)} {result : List ObjectiveResult}
    (h : optimizeAllObjectives fuel originalVars transforms feasibleSystem objPairs = .ok result) :
    optimizeAllObjectives fuel' originalVars transforms feasibleSystem objPairs = .ok result
theorem twoPhaseSimplex_eq_ok_of_le (hle : fuel ≤ fuel') {domainMap : VarDomainMap}
    {objs : List ObjectiveFunction} {constraints : List PolyConstraint} {result : SimplexResult}
    (h : twoPhaseSimplex fuel domainMap objs constraints = .ok result) :
    twoPhaseSimplex fuel' domainMap objs constraints = .ok result
theorem impossible_persists (hle : fuel ≤ fuel') {domainMap : VarDomainMap}
    {objs : List ObjectiveFunction} {constraints : List PolyConstraint} {message : String}
    (h : twoPhaseSimplex fuel domainMap objs constraints = .error (.impossible message)) :
    twoPhaseSimplex fuel' domainMap objs constraints = .error (.impossible message)
```

**`solve`**

```lean
variable {fuel fuel' : Nat} {domainMap : VarDomainMap} {objs : List ObjectiveFunction}
  {constraints : List PolyConstraint}
theorem solve_eq_some_iff {result : SimplexResult} :
    solve fuel domainMap objs constraints = some result ↔
      twoPhaseSimplex fuel domainMap objs constraints = .ok result
theorem solve_fuelMonotone : FuelMonotone solve
theorem twoPhaseSimplex_ok_unique {r r' : SimplexResult}
    (h : twoPhaseSimplex fuel domainMap objs constraints = .ok r)
    (h' : twoPhaseSimplex fuel' domainMap objs constraints = .ok r') : r = r'
theorem only_error_is_outOfFuel (h : Terminates solve) {e : SolverError}
    (he : twoPhaseSimplex fuel domainMap objs constraints = .error e) : e = .outOfFuel
```

### `Linear/Simplex/Proofs/MapLemmas.lean` (1 theorem added)

```lean
variable {ε : Type u} {σ : Type v} {α : Type w} {β : Type x}
theorem mapAccumLM_eq_ok_of_forall {f : σ → α → Except ε (σ × β)} (P : σ → Prop)
    {xs : List α} {s : σ} (h0 : P s)
    (hstep : ∀ s x, x ∈ xs → P s → ∃ s' y, f s x = .ok (s', y) ∧ P s') :
    ∃ s' ys, mapAccumLM f s xs = .ok (s', ys) ∧ P s'
```

## Verification

Run from the worktree root, in this order, after the last edit to any file
under `Linear/` and to `Linear.lean`.

| Check | Result |
|---|---|
| 1. Clean build directory | done; `.lake/` held only `build/` |
| 2. Default target | exit 0, `Build completed successfully (26 jobs)`; no errors, no warnings |
| 3. Test target | exit 0, `Build completed successfully (18 jobs)`; no errors, no warnings |
| 4. Forbidden words, whole-word, in `Linear/` and `Linear.lean` | no hits (grep exit 1) |
| 5. Axioms | exit 0; see below |
| 6. Statements check | exit 0; output is the two lines quoted above |
| 7. Usage check | exit 0, no output |

```sh
/bin/rm -rf .lake/build                                                        # 1
nix develop -c lake build                                                      # 2
nix develop -c lake build Test                                                 # 3
grep -rnwE "sorry|axiom|native_decide|unsafe|partial" Linear/ Linear.lean      # 4
nix develop -c lake env lean docs/process/proof-fuel/impl-check/Axioms.lean \
  > docs/process/proof-fuel/axioms.out 2>/dev/null                             # 5
nix develop -c lake env lean docs/process/proof-fuel/impl-check/Statements.lean   # 6
nix develop -c lake env lean docs/process/proof-fuel/impl-check/Usage.lean        # 7
```

In command 5, Lean writes its messages, errors included, to standard output;
standard error carries only `nix`'s messages, which is why it is dropped.

The only messages in either build were `nix`'s own ("fetching git input" and
"Git tree … is dirty"); Lean and Lake printed no warning.

`axioms.out` has one `#print axioms` result for each of the 59 theorems of the
two new modules, for `Refines`, and for `mapAccumLM_eq_ok_of_forall` (61
results; the list in `Axioms.lean` is generated from the `theorem` and `def`
lines of the two new files):

| Axioms | Declarations |
|---|---|
| `propext`, `Classical.choice`, `Quot.sound` | 27 |
| `propext`, `Quot.sound` | 8 |
| `propext` | 7 |
| none | 19 |

`mapAccumLM_eq_ok_of_forall` is among the 19 with none. Its last two lines are
the completeness check, which walks every declaration Lean recorded for
`ExceptLemmas`, `Fuel` and the whole of `MapLemmas`, auxiliary ones included,
and fails if one depends on any other axiom:

```
checked 181 theorems and 19 other declarations of the three modules
all depend on at most propext, Classical.choice, Quot.sound
```

`git status --short` at the end:

```
 M Linear.lean
 M Linear/Simplex/Proofs/MapLemmas.lean
?? Linear/Simplex/Proofs/ExceptLemmas.lean
?? Linear/Simplex/Proofs/Fuel.lean
?? docs/process/proof-fuel/
```

Nothing is staged or committed.
