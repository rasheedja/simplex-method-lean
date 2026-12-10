# Plan review, round 1: `proof/simplify-system`

**Verdict: changes needed.**

Every statement of items 1 to 6 is true. I found no counterexample in 313,111
evaluated inputs, and I proved all six items from the existing library, with
standard axioms only. The changes are small: a simpler invariant for item 1
written into "How", one corollary for the fresh-id argument, and three
corrections of detail.

| # | Kind | Point |
|---|---|---|
| 1 | none | Truth: items 1 to 6 hold as written; items 4 and 5 need a binder for `constraints` |
| 2 | none | Truth: the filter of item 5 is the term `runPhaseOne` uses, once its `let`s are reduced |
| 3 | should | Route: a simpler invariant than the one suggested; replace the "How" paragraph |
| 4 | minor | Route: the cited `evalLinear_eq_of_constraintKey_eq` unfolds `evalLinear`; one library lemma is missing |
| 5 | should | Coverage: the fresh-id argument needs the keys of the survivors; add the corollary, and do not weaken item 2 |
| 6 | none | Coverage: what phase one does not need from these functions |
| 7 | optional | Scope: item 6 has no consumer that I could find |
| 8 | minor | Scope: one branch; it does share two files with `proof/simplex-pivot` |

## Evidence

All in `docs/process/proof-simplify-system/scratch/`. Run from the worktree
root with `nix develop -c lake env lean <file>`, after `nix develop -c lake build`.

| File | Contents | Result |
|---|---|---|
| `Search.lean`, `search.out` | items 1, 3, 4, 5 and 6 evaluated on small inputs | 313,111 systems, 0 failures; about 7 minutes |
| `Prove.lean`, `prove.out` | items 1 to 6 proved; the corollaries of point 5; the two branches of `findFeasibleSolutionReserving` | no errors, no warnings; 8 `#print axioms` lines, all `propext`, `Classical.choice`, `Quot.sound` |
| `Filter.lean` | whether the filter of item 5 occurs in `runPhaseOne` (point 2) | no errors; four linter warnings about an unused `h`, which are expected |

`Prove.lean` uses bare `simp` and `simpa` in places. It is evidence that the
statements hold and that the route works, not a proof in the style the plan's
rules ask for.

Nothing outside the scratch folder was written and no git writes were made.

---

## Truth

### 1. none: items 1 to 6 hold as written

**Search.** `Search.lean` decides `Holds` at 49 assignments (`x 1` and `x 2`
each over `-2, -1, 0, 1/2, 4, 5, 6`) and checks item 1, item 4, item 5 and
item 6 on each system:

| Section | Systems | Inputs |
|---|---|---|
| E1 | 9,841 | every list of length 0 to 8 over the three relations at one key |
| E1c | 9,840 | the same up to length 7 at three constant keys: `{1:0} = 0`, `∅ = 1`, `{1:0, 2:0} = -1` |
| E2 | 66,430 | length 0 to 5 over three relations and three left-hand sides with right-hand side 5: `{1:1}`, `{1:1, 2:0}`, and a second map with the list `[(1,1), (2,0)]` |
| E3 | 115,849 | three relations, eight left-hand sides (`∅`, two all-zero maps, the three of E2, `{1:1, 2:1}`, `{1:2, 2:-1}`): length 0 to 2 with three right-hand sides, length 3 with two |
| E4 | 111,151 | length 0 to 4 over 18 constraints mixing constant and variable ones |

No failure of any item. The cases the brief names are all inside:

- The documented corner `[leq l r, geq l r, leq l r]` gives `[eq l r, leq l r]`,
  which has the same solutions. E1 covers three relations on one key in every
  order up to length 8.
- Keys that differ only by an explicit zero are two groups with the same
  value. Each is reduced on its own; nothing goes wrong.
- Maps equal as lists: the second map of E2 is built by other insertions and an
  `erase`. It is a different tree (root key 2, against 1) with the same
  `toList`, and `compare` on the two keys gives `.eq`. The two are one group,
  and the emitted `eq` carries the left-hand side of the group's first
  constraint.
- Empty and all-zero left-hand sides: E1c, E3, E4. 114,424 of the systems have
  a non-empty `contradictingConstantConstraints`, and none of those has a
  solution on the grid (item 4).

Item 3's second part was checked on 96 single constraints, and its first part
is `toList_all_eq_zero_iff`.

**Proof.** `Prove.lean` proves each item with the statement of the plan:

| Item | Name in `Prove.lean` | Lines, statements included |
|---|---|---|
| 1 | `simplifySystem_holds_iff` | 326 with its lemmas (point 3) |
| 2 | `mem_simplifySystem`, `lhs_rhs_of_mem_simplifySystem` | 22 |
| 3 | `isConstantConstraint_iff`, `evalLinear_lhs_of_isConstantConstraint`, `isContradiction_iff_not_holds` | 26 |
| 4 | `not_holds_of_contradictingConstantConstraints_ne_nil` | 13 |
| 5 | `variableConstraints_holds_iff` | 23 |
| 6 | `exists_coeff_ne_zero_of_mem_variableConstraints` | 11 |

Item 1 is true for a simple reason. Within one key, the emitted constraints
are the first constraint of the first relation, as it is or as an `eq`, and
sometimes the second constraint of that relation as it is. The first becomes
an `eq` exactly when the key also has another relation or the first relation
is `eq`, and in both cases the key's constraints together are the equation.

**One correction of form.** Items 4 and 5 use `constraints` without binding
it, and the plan sets `autoImplicit false`. Each needs
`{constraints : List PolyConstraint}`.

**Change to the plan:** add the binder to the two statements. Nothing else.

### 2. none: the filter of item 5 is the term `runPhaseOne` uses

`TwoPhase.lean:302-305` has

```lean
let system := simplifySystem unsimplifiedSystem
let variableConstraints := system.filter (fun constraint => !isConstantConstraint constraint)
```

and item 5 has `(simplifySystem constraints).filter (fun c => !isConstantConstraint c)`.
They are the same term up to the bound variable's name, once the `let` is
reduced. `Filter.lean` tests it with `rw` at the hypothesis
`runPhaseOne fuel reservedVars cs = .ok r`, using an equation whose left-hand
side is the term of item 5:

- after `unfold runPhaseOne` and `dsimp only` (what `Proofs/Fuel.lean:281-282`
  does), `rw` finds it, and afterwards `simplifySystem` no longer occurs in the
  hypothesis;
- after `simp only [runPhaseOne]`, `rw` finds it;
- after `unfold runPhaseOne` alone, `rw` does not find it (the `let`s are not
  reduced yet);
- control: a filter without the `!` is not found.

The two branches of `findFeasibleSolutionReserving` (`TwoPhase.lean:372-374`)
also fit. After `split`, the `[]` branch gives the hypothesis of item 5 as it
is. The `_ :: _` branch gives `heq : contradictingConstantConstraints cs = hd :: tl`,
and `heq ▸ List.cons_ne_nil _ _` is the hypothesis of item 4. Both are checked
at the end of `Prove.lean`.

**Change to the plan:** in item 5, replace "check against `Solver/TwoPhase.lean`
and say so in the report" with: "It is (plan review, point 2): the term occurs
after `unfold runPhaseOne; dsimp only` or `simp only [runPhaseOne]`, not after
`unfold` alone."

---

## Route

### 3. should: a simpler invariant than the one suggested

The suggested route is workable, and the scratch proof follows its outline.
As worded it asks for more than item 1 needs in three places: that the summary
records the *first* relation, that the emitted constraints of a key "say the
same" as its input constraints (which reads as a description of everything
emitted for the key, so of the counts in `seen` and of `repeatsFirstKind`),
and that `firstOccurrence` emits `eq` *exactly* when the conjunction is the
equation.

Item 1 splits into two implications, and each needs one fact only:

- **Input holds, so output holds.** Each emitted constraint is justified where
  it is emitted, whatever `seen` is. `emitted` gives the constraint itself, or
  its `eq` when the summary has `otherKindPresent` or `firstKind = eq`. No
  invariant over `mapAccumL` is involved.
- **Output holds, so input holds.** For each key, one emitted constraint is
  enough: `firstOccurrence` of some constraint that has the key and the
  summary's relation. The only fact about `seen` is that its count for the key
  is 0 until that constraint is reached.

The invariant of `summaries` is about witnesses, not about "the first":

```lean
/-- What the summary `s` stored at key `k` says about the constraints `cs`. -/
structure SummaryOf (cs : List PolyConstraint) (k : ConstraintKey) (s : RelationSummary) :
    Prop where
  first : ∃ c ∈ cs, constraintKey c = k ∧ constraintKind c = s.firstKind
  other : s.otherKindPresent = true →
    ∃ c ∈ cs, constraintKey c = k ∧ constraintKind c ≠ s.firstKind
  all : ∀ c ∈ cs, constraintKey c = k →
    constraintKind c = s.firstKind ∨ s.otherKindPresent = true

def SummariesInv (m : Std.TreeMap ConstraintKey RelationSummary) (cs : List PolyConstraint) : Prop :=
  (∀ k s, m[k]? = some s → SummaryOf cs k s) ∧ (∀ c ∈ cs, constraintKey c ∈ m)

theorem summariesInv_step (m : Std.TreeMap ConstraintKey RelationSummary)
    (pre : List PolyConstraint) (c : PolyConstraint) (h : SummariesInv m pre) :
    SummariesInv
      (insertWith mergeRelationSummary (constraintKey c) (singleRelationSummary (constraintKind c)) m)
      (pre ++ [c])

theorem summariesInv_summaries (cs : List PolyConstraint) :
    SummariesInv (simplifySystem.summaries cs) cs
```

The key lemmas about the emission:

```lean
/-- What `emitted` can emit. -/
theorem of_mem_emitted {s : RelationSummary} {n : Nat} {c e : PolyConstraint}
    (h : e ∈ simplifySystem.emitted s n c) :
    constraintKind c = s.firstKind ∧
      (e = c ∨ (e = .eq c.lhs c.rhs ∧ (s.otherKindPresent = true ∨ s.firstKind = .relationEq)))

/-- From a state that has not counted the key yet, the run emits
`firstOccurrence` of a constraint with the key and the summary's relation. -/
theorem exists_firstOccurrence_mem (summaries : Std.TreeMap ConstraintKey RelationSummary)
    (k : ConstraintKey) (s : RelationSummary) (hs : summaries[k]? = some s)
    (cs : List PolyConstraint) (seen : Std.TreeMap ConstraintKey Nat) (hseen : seen.getD k 0 = 0)
    (hex : ∃ c ∈ cs, constraintKey c = k ∧ constraintKind c = s.firstKind) :
    ∃ c ∈ cs, constraintKey c = k ∧ constraintKind c = s.firstKind ∧
      simplifySystem.firstOccurrence s c
        ∈ (mapAccumL (simplifySystem.emitAtKey summaries) seen cs).2.flatten
```

`exists_firstOccurrence_mem` is an induction on `cs` with `seen` generalised.
If the head has the key and the relation, it is emitted (`emitted s 0 c`).
Otherwise the count of `k` stays 0, because `emitAtKey` only inserts at the
head's key and only when the head has the summary's relation.

The arithmetic is three lemmas about a relation as a function of its kind:

```lean
def RelationKind.Rel : RelationKind → SimplexNum → SimplexNum → Prop
  | .relationLeq, a, b => a ≤ b
  | .relationGeq, a, b => a ≥ b
  | .relationEq, a, b => a = b

theorem holds_iff_rel (c : PolyConstraint) (x : Assignment) :
    c.Holds x ↔ (constraintKind c).Rel (evalLinear c.lhs x) c.rhs
theorem RelationKind.rel_of_eq (k : RelationKind) {a b : SimplexNum} (h : a = b) : k.Rel a b
theorem RelationKind.eq_of_rel_of_rel {k k' : RelationKind} (hne : k ≠ k') {a b : SimplexNum}
    (h : k.Rel a b) (h' : k'.Rel a b) : a = b
```

They use `Rat.le_refl` and `Rat.le_antisymm` and nothing else about `Rat`.

What this route never has to prove:

- anything about `firstKindCount` or `repeatsFirstKind` (the plan already
  hopes to avoid the first);
- any value of `seen` other than "0 before the first emission";
- that `firstKind` is the relation of the *first* constraint of the key: "of
  some constraint" is enough;
- the default of `summaries.getD` in `emitAtKey`: every input key is in the
  map (`SummariesInv`, second part).

In `Prove.lean` the whole of item 1 is 326 lines in loose style: 65 for the
relation and key lemmas, 121 for `summaries`, 109 for the emission, 31 for the
theorem.

**Change to the plan:** replace the "How" paragraph from "Suggested route" to
"occur, which is when the conjunction of the key's constraints is the
equation." with the two implications above and the statements of `SummaryOf`,
`SummariesInv`, `of_mem_emitted` and `exists_firstOccurrence_mem`, pointing to
`scratch/Prove.lean`. Keep the sentence allowing a different route.

### 4. minor: two details of the pieces the plan cites

**(a)** `evalLinear_eq_of_constraintKey_eq` is in `review-scratch/Probe.lean`
(`mem_simplifySystem` is in `review-scratch/Prove.lean`). Its proof there is
`simp [evalLinear, TreeMap.foldl_eq_foldl_toList, ...]`, which unfolds
`evalLinear`. The header of `Proofs/LinearExpr.lean` says a later proof should
not do that and names `evalLinear_eq_sum` for proofs about `toList`. With it
the proof is two lines and unfolds nothing (`Prove.lean`, same name):

```lean
simp only [constraintKey, Prod.mk.injEq] at h
rw [evalLinear_eq_sum, evalLinear_eq_sum, h.1]
```

**(b)** `mem_simplifySystem` rests on `mem_mapAccumL_snd`, which is in
`review-scratch/Prove.lean` but not in `Proofs/MapLemmas.lean` (its `mapAccumL`
section has `mapAccumL_nil`, `mapAccumL_cons`, `length_mapAccumL`,
`mapAccumL_append`). It is the only general lemma I had to add. Everything else
`Prove.lean` uses is in `MapLemmas.lean`, `LinearExpr.lean`, `Std` or core.

```lean
theorem mem_mapAccumL_snd (f : σ → α → σ × β) (s : σ) (xs : List α) (y : β)
    (h : y ∈ (mapAccumL f s xs).2) : ∃ s' x, x ∈ xs ∧ y = (f s' x).2
```

**Change to the plan:** in "How", cite the two scratch files by name, say that
`evalLinear_eq_of_constraintKey_eq` is to be proved from `evalLinear_eq_sum`,
and name `mem_mapAccumL_snd` as the expected addition to `MapLemmas.lean`.

---

## Coverage

### 5. should: the fresh-id argument needs the keys of the survivors

Yes, the variables of the surviving constraints are needed, as keys.

- `runPhaseOne` takes `maxVar` from `collectAllVars [] unsimplifiedSystem`, the
  system as given (`TwoPhase.lean:309`), and allocates slack ids above it.
- `withSlackVar` builds `v.insert slackVar coeff` (`TwoPhase.lean:212`) on the
  left-hand side `v` of a constraint of `variableConstraints`.
- The lemma for that step, `evalLinear_insert_of_not_mem`
  (`LinearExpr.lean:519`, "the case of a fresh slack or artificial variable"),
  asks for `slackVar ∉ v`: key membership. A key with coefficient 0 counts, as
  it does in `Mentions` and in `collectAllVars`.

So phase one needs: every key of a surviving left-hand side is a key of some
input left-hand side. Item 2 gives it, because `c.lhs = c'.lhs` is equality of
maps. A version about coefficients (`coeff c.lhs v = coeff c'.lhs v`) would
lose the keys with coefficient 0, and a version about `toList` would need
extra steps. The plan lets statements be "adjusted in form but not weakened";
the equality of maps is the part that must stay.

The form of use, proved in `Prove.lean` in two lines from item 2:

```lean
theorem mem_lhs_of_mem_variableConstraints {constraints : List PolyConstraint}
    {c : PolyConstraint} {v : Var}
    (h : c ∈ (simplifySystem constraints).filter (fun c => !isConstantConstraint c))
    (hv : v ∈ c.lhs) : ∃ c' ∈ constraints, v ∈ c'.lhs
```

Its conclusion is the second disjunct of `Mentions objs constraints v`, for
any `objs`. The remaining link, `v ∈ collectAllVars objs constraints ↔
Mentions objs constraints v`, is one `simp only` with `mem_unions_append`,
`mem_unions_map` and `mem_keysSet` (`Prove.lean`, `mem_collectAllVars`). It
should not be added here: the planner brief of `proof/transforms`
(`lean-transforms/docs/process/proof-transforms/planner-brief.md:56`) already
assigns it to that branch.

**Change to the plan:** add to item 2: "The equality `c.lhs = c'.lhs` is
equality of maps and must be kept in that form. Corollary, for the fresh-id
argument of phase one:" followed by the statement of
`mem_lhs_of_mem_variableConstraints`. Add under "Out of scope":
"`mem_collectAllVars` (`proof/transforms` proves it)."

### 6. none: what phase one does not need from these functions

I read `runPhaseOne` and `findFeasibleSolutionReserving` for every use of
`system` and `variableConstraints`. This is a reading, not a proof of phase
one.

- **Order and count.** Not needed. The slack ids depend on the order, but
  soundness only needs them fresh and distinct, which is a fact about
  `systemInStandardForm`.
- **Which relation a survivor has.** Not needed: `toStandardEquation` handles
  each of the three relations, whichever arrives. `mem_simplifySystem` (the
  disjunction) need not be cited outside this file; item 2 is the public form.
- **The converse inclusion** (every input key survives). Not needed, and not
  true after the filter: a variable that occurs only in dropped constant
  constraints is in no survivor. `maxVar` is taken from the input for that
  reason (`TwoPhase.lean:306-308`).
- **Needed later, and not here.** That a member of a `TreeSet Var` is at most
  its `max?.getD 0`, and everything about slack and artificial ids. The plan's
  "Out of scope" already says so.

No change to the plan.

---

## Scope and cost

### 7. optional: item 6 has no consumer that I could find

Item 6 says each survivor has a nonzero coefficient. I could not find a step
of phase-one soundness that uses it. `systemInStandardForm`,
`systemWithArtificialVars` and the dictionary conversion treat a row the same
whether or not its left-hand side has a nonzero coefficient, and
`removeArtificialBasics` erases the row of an artificial basic variable that
has no nonzero non-artificial coefficient. The comment at
`TwoPhase.lean:303-304` gives a different reason for dropping constant
constraints (slack variables for rows without a variable), which is about the
shape of the result, not about soundness.

Its proof is three lines (`Prove.lean`,
`exists_coeff_ne_zero_of_mem_variableConstraints`), so keeping it is cheap.

**Change to the plan:** either keep item 6 and add "no known consumer; kept
because its proof is three lines", or cut it. Either is fine.

### 8. minor: one branch, which shares two files with `proof/simplex-pivot`

One branch is right. `Prove.lean` is 497 lines for everything, examples
included. In the plan's style (a doc comment on every theorem, `simp only`) I
expect one file of 500 to 650 lines and one lemma in `MapLemmas.lean`. Item 1
is about two thirds of it; items 2 to 6 are 95 lines together in `Prove.lean`. Nothing
needs cutting apart from the choice in point 7.

The plan says this branch "touches different files" from
`proof/simplex-pivot`. Two files are shared:

- `Linear.lean`. The library root is `Linear.lean` (`lakefile.toml`), so
  `lake build` compiles the new file only if `Linear.lean` imports it. The
  plan does not mention the import. The working tree of `proof/simplex-pivot`
  already adds two import lines at the same place, after
  `import Linear.Simplex.Proofs.Pivot`, so the two branches will conflict
  there. The conflict is trivial.
- `Proofs/MapLemmas.lean`. This branch adds `mem_mapAccumL_snd` to the
  `mapAccumL` section. The working tree of `proof/simplex-pivot` adds a section
  "Order and division on `Rat`" before `signum` and edits the contents list in
  the header. The hunks are apart, unless this branch edits the contents list
  too.

**Change to the plan:** in the first paragraph, replace "touches different
files" with "shares `Linear.lean` (one import line each) and
`Proofs/MapLemmas.lean` (separate sections) with it". Under "Theorems", add:
"Add `import Linear.Simplex.Proofs.SimplifySystem` to `Linear.lean`; without
it `lake build` does not compile the file."
