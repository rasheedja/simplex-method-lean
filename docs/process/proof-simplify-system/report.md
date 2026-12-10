# Report: `proof/simplify-system` implementation

Everything in the plan (with Revision 2) is proved. No statement was weakened,
the verification passes, and the route for item 1 is the review's.

| | |
|---|---|
| New file | `Linear/Simplex/Proofs/SimplifySystem.lean`: 753 lines, 47 theorems, 2 definitions (`RelationKind.Rel`, `SummariesInv`), 1 structure (`SummaryOf`) |
| Edited | `Linear/Simplex/Proofs/MapLemmas.lean`: `mem_mapAccumL_snd` added at the end of the `MapAccumL` section (15 lines); the contents list in the header is untouched |
| Edited | `Linear.lean`: `import Linear.Simplex.Proofs.SimplifySystem` added after the `Pivot` import |
| Not edited | every other tracked file; the reviewer's `scratch/` folder; no git writes |
| Base | `a8aea84` (`proof/simplify-system`) |

Three things to know before reading on:

- **I added three check files under `docs/process/proof-simplify-system/impl-check/`**
  (`Axioms.lean`, `Statements.lean`, `Usage.lean`), as the earlier proof
  branches did. They are outside the three source files the brief names.
  Nothing in the build depends on them, and they can be deleted without
  touching the development. `axioms.out` is the output of the first.
- **`evalLinear_eq_of_constraintKey_eq` is two lemmas in the library**, not
  the one conjunction of `scratch/Prove.lean`. Together they say the same
  (deviation 1).
- **`plan-review-round2.md` appeared while I was working** (verdict: agree).
  I read it after the build. Its note 1, that `mem_mapAccumL_snd` should use
  the section's universe variables and not `Type`, is how the lemma is stated.

## Verification

Run from the worktree root, in this order, after the last edit to any file
under `Linear/`.

| Step | Result |
|---|---|
| `rm -rf .lake/build`, then `nix develop -c lake build` | exit 0, 32 jobs, no errors, no warnings |
| `nix develop -c lake build Test` | exit 0, 18 jobs, no errors, no warnings |
| whole-word grep for `sorry`, `axiom`, `native_decide`, `unsafe`, `partial` in `Linear/` and `Linear.lean` | no hits |
| bare `simp`, `simpa`, `grind`, `omega`, `decide` in the new file and the new lemma | none; the file has two `simp only [...]` calls and no other automation |
| `#print axioms`, `axioms.out` | 51 named declarations (the 50 of the new file and `mem_mapAccumL_snd`): 46 `[propext, Classical.choice, Quot.sound]`, 2 `[propext]`, 3 with no axioms |
| completeness check at the end of `axioms.out` | "SimplifySystem: checked 54 theorems and 9 other declarations", "MapLemmas: checked 111 theorems and 12 other declarations", "all depend on at most propext, Classical.choice, Quot.sound" |
| `impl-check/Statements.lean` | exit 0, no output |
| `impl-check/Usage.lean` | exit 0, no output |

The only `warning` line in either build log is nix's "Git tree is dirty".

To rerun the three checks:

    nix develop -c lake env lean docs/process/proof-simplify-system/impl-check/Axioms.lean \
      > docs/process/proof-simplify-system/axioms.out 2>/dev/null
    nix develop -c lake env lean docs/process/proof-simplify-system/impl-check/Statements.lean
    nix develop -c lake env lean docs/process/proof-simplify-system/impl-check/Usage.lean

`Statements.lean` restates every statement of the plan and of the review as
written there (explicit binders, the conjunction of deviation 1) and closes
each with the library theorem in one step.

## The filter of item 5 is the term `runPhaseOne` uses

Checked against the built library in `impl-check/Usage.lean`, with the tests
of the reviewer's `scratch/Filter.lean`:

- after `unfold runPhaseOne; dsimp only` the term
  `(simplifySystem cs).filter (fun c => !isConstantConstraint c)` occurs in the
  hypothesis; once it is rewritten to a variable `vc`, `simplifySystem` no
  longer occurs there, and `variableConstraints_holds_iff` and
  `mem_lhs_of_mem_variableConstraints` rewrite to statements about `vc`;
- after `simp only [runPhaseOne]` it occurs;
- after `unfold runPhaseOne` alone it does not;
- control: the filter without `!` does not occur.

The doc comment of `variableConstraints_holds_iff` and the section header
above it say this. `Usage.lean` also checks the two branches of
`findFeasibleSolutionReserving`: the `[]` branch gives the hypothesis of
item 5 as it is, and the `_ :: _` branch gives the hypothesis of item 4 as
`heq ▸ List.cons_ne_nil _ _`.

## The theorems, with their final statements

All are in `namespace Linear.Simplex`. `TreeMap` is `Std.TreeMap`.

### The plan's items

**Item 1.**

```lean
theorem simplifySystem_holds_iff (constraints : List PolyConstraint) (x : Assignment) :
    (∀ c ∈ simplifySystem constraints, c.Holds x) ↔ (∀ c ∈ constraints, c.Holds x)
```

Its two implications are theorems of their own:

```lean
theorem holds_of_mem_simplifySystem {constraints : List PolyConstraint} {x : Assignment}
    (h : ∀ c ∈ constraints, c.Holds x) {e : PolyConstraint} (he : e ∈ simplifySystem constraints) :
    e.Holds x

theorem holds_of_simplifySystem_holds {constraints : List PolyConstraint} {x : Assignment}
    (h : ∀ c ∈ simplifySystem constraints, c.Holds x) {d : PolyConstraint} (hd : d ∈ constraints) :
    d.Holds x
```

**Item 2.** The equality of left-hand sides is equality of maps.

```lean
theorem mem_simplifySystem {constraints : List PolyConstraint} {c : PolyConstraint}
    (h : c ∈ simplifySystem constraints) :
    ∃ c' ∈ constraints, c = c' ∨ c = .eq c'.lhs c'.rhs

theorem lhs_rhs_of_mem_simplifySystem {constraints : List PolyConstraint} {c : PolyConstraint}
    (h : c ∈ simplifySystem constraints) :
    ∃ c' ∈ constraints, c.lhs = c'.lhs ∧ c.rhs = c'.rhs

theorem mem_lhs_of_mem_variableConstraints {constraints : List PolyConstraint}
    {c : PolyConstraint} {v : Var}
    (h : c ∈ (simplifySystem constraints).filter (fun c => !isConstantConstraint c))
    (hv : v ∈ c.lhs) : ∃ c' ∈ constraints, v ∈ c'.lhs
```

**Item 3.**

```lean
theorem isConstantConstraint_iff (c : PolyConstraint) :
    isConstantConstraint c = true ↔ ∀ v, coeff c.lhs v = 0

theorem evalLinear_lhs_of_isConstantConstraint {c : PolyConstraint}
    (h : isConstantConstraint c = true) (x : Assignment) : evalLinear c.lhs x = 0

theorem isContradiction_iff_not_holds {c : PolyConstraint} (h : isConstantConstraint c = true)
    (x : Assignment) : isContradiction c = true ↔ ¬c.Holds x
```

**Item 4.**

```lean
theorem not_holds_of_contradictingConstantConstraints_ne_nil {constraints : List PolyConstraint}
    (h : contradictingConstantConstraints constraints ≠ []) (x : Assignment) :
    ¬∀ c ∈ constraints, c.Holds x
```

**Item 5.**

```lean
theorem variableConstraints_holds_iff {constraints : List PolyConstraint}
    (h : contradictingConstantConstraints constraints = []) (x : Assignment) :
    (∀ c ∈ (simplifySystem constraints).filter (fun c => !isConstantConstraint c), c.Holds x)
      ↔ (∀ c ∈ constraints, c.Holds x)
```

**Item 6.** No known consumer; kept because its proof is three lines. The doc
comment says so.

```lean
theorem exists_coeff_ne_zero_of_mem_variableConstraints {constraints : List PolyConstraint}
    {c : PolyConstraint}
    (h : c ∈ (simplifySystem constraints).filter (fun c => !isConstantConstraint c)) :
    ∃ v, coeff c.lhs v ≠ 0
```

### The review's route (Revision 2, point 3)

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

structure SummaryOf (cs : List PolyConstraint) (k : ConstraintKey) (s : RelationSummary) :
    Prop where
  first : ∃ c ∈ cs, constraintKey c = k ∧ constraintKind c = s.firstKind
  other : s.otherKindPresent = true →
    ∃ c ∈ cs, constraintKey c = k ∧ constraintKind c ≠ s.firstKind
  all : ∀ c ∈ cs, constraintKey c = k →
    constraintKind c = s.firstKind ∨ s.otherKindPresent = true

def SummariesInv (m : TreeMap ConstraintKey RelationSummary) (cs : List PolyConstraint) : Prop :=
  (∀ k s, m[k]? = some s → SummaryOf cs k s) ∧ (∀ c ∈ cs, constraintKey c ∈ m)

theorem summariesInv_step {m : TreeMap ConstraintKey RelationSummary} {pre : List PolyConstraint}
    (h : SummariesInv m pre) (c : PolyConstraint) :
    SummariesInv
      (insertWith mergeRelationSummary (constraintKey c)
        (singleRelationSummary (constraintKind c)) m)
      (pre ++ [c])

theorem summariesInv_summaries (cs : List PolyConstraint) :
    SummariesInv (simplifySystem.summaries cs) cs

theorem of_mem_emitted {s : RelationSummary} {n : Nat} {c e : PolyConstraint}
    (h : e ∈ simplifySystem.emitted s n c) :
    constraintKind c = s.firstKind ∧
      (e = c ∨
        (e = .eq c.lhs c.rhs ∧ (s.otherKindPresent = true ∨ s.firstKind = .relationEq)))

theorem exists_firstOccurrence_mem {summaries : TreeMap ConstraintKey RelationSummary}
    {k : ConstraintKey} {s : RelationSummary} (hs : summaries[k]? = some s)
    {cs : List PolyConstraint} {seen : TreeMap ConstraintKey Nat} (hseen : seen.getD k 0 = 0)
    (hex : ∃ c ∈ cs, constraintKey c = k ∧ constraintKind c = s.firstKind) :
    ∃ c ∈ cs, constraintKey c = k ∧ constraintKind c = s.firstKind ∧
      simplifySystem.firstOccurrence s c
        ∈ (mapAccumL (simplifySystem.emitAtKey summaries) seen cs).2.flatten
```

### Supporting lemmas

Keys:

```lean
theorem rhs_eq_of_constraintKey_eq {c c' : PolyConstraint}
    (h : constraintKey c = constraintKey c') : c.rhs = c'.rhs
theorem evalLinear_eq_of_constraintKey_eq {c c' : PolyConstraint}
    (h : constraintKey c = constraintKey c') (x : Assignment) :
    evalLinear c.lhs x = evalLinear c'.lhs x
theorem holds_iff_of_constraintKey_eq_of_constraintKind_eq {c d : PolyConstraint}
    (hkey : constraintKey c = constraintKey d) (hkind : constraintKind c = constraintKind d)
    (x : Assignment) : c.Holds x ↔ d.Holds x
theorem holds_of_constraintKey_eq_of_eq_holds {c d : PolyConstraint}
    (hkey : constraintKey c = constraintKey d) {x : Assignment}
    (h : (PolyConstraint.eq c.lhs c.rhs).Holds x) : d.Holds x
theorem eq_holds_of_constraintKey_eq_of_constraintKind_ne {c d : PolyConstraint}
    (hkey : constraintKey d = constraintKey c) (hkind : constraintKind d ≠ constraintKind c)
    {x : Assignment} (hc : c.Holds x) (hd : d.Holds x) :
    (PolyConstraint.eq c.lhs c.rhs).Holds x
```

Summaries:

```lean
theorem singleRelationSummary_otherKindPresent (kind : RelationKind) :
    (singleRelationSummary kind).otherKindPresent = false
theorem mergeRelationSummary_firstKind (new older : RelationSummary) :
    (mergeRelationSummary new older).firstKind = older.firstKind
theorem mergeRelationSummary_otherKindPresent (new older : RelationSummary) :
    (mergeRelationSummary new older).otherKindPresent = true ↔
      older.otherKindPresent = true ∨ new.firstKind ≠ older.firstKind
theorem SummaryOf.append_of_ne {pre : List PolyConstraint} {k : ConstraintKey}
    {s : RelationSummary} (h : SummaryOf pre k s) {c : PolyConstraint}
    (hc : constraintKey c ≠ k) : SummaryOf (pre ++ [c]) k s
theorem summaryOf_singleRelationSummary {pre : List PolyConstraint} {c : PolyConstraint}
    (hnew : ∀ c' ∈ pre, constraintKey c' ≠ constraintKey c) :
    SummaryOf (pre ++ [c]) (constraintKey c) (singleRelationSummary (constraintKind c))
theorem SummaryOf.append_merge {pre : List PolyConstraint} {c : PolyConstraint}
    {older : RelationSummary} (h : SummaryOf pre (constraintKey c) older) :
    SummaryOf (pre ++ [c]) (constraintKey c)
      (mergeRelationSummary (singleRelationSummary (constraintKind c)) older)
theorem summariesInv_foldl (cs : List PolyConstraint) {m : TreeMap ConstraintKey RelationSummary}
    {pre : List PolyConstraint} (h : SummariesInv m pre) :
    SummariesInv
      (cs.foldl
        (fun acc constraint =>
          insertWith mergeRelationSummary (constraintKey constraint)
            (singleRelationSummary (constraintKind constraint)) acc) m)
      (pre ++ cs)
theorem exists_summaryOf_of_mem {cs : List PolyConstraint} {c : PolyConstraint} (hc : c ∈ cs) :
    ∃ s, (simplifySystem.summaries cs)[constraintKey c]? = some s ∧
      SummaryOf cs (constraintKey c) s
```

Emission:

```lean
theorem firstOccurrence_eq_eq {s : RelationSummary} {c : PolyConstraint}
    (h : s.otherKindPresent = true ∨ s.firstKind = .relationEq) :
    simplifySystem.firstOccurrence s c = .eq c.lhs c.rhs
theorem firstOccurrence_eq_self {s : RelationSummary} {c : PolyConstraint}
    (h : ¬(s.otherKindPresent = true ∨ s.firstKind = .relationEq)) :
    simplifySystem.firstOccurrence s c = c
theorem emitted_zero {s : RelationSummary} {c : PolyConstraint}
    (h : constraintKind c = s.firstKind) :
    simplifySystem.emitted s 0 c = [simplifySystem.firstOccurrence s c]
theorem getD_summaries_of_getElem?_eq_some {summaries : TreeMap ConstraintKey RelationSummary}
    {k : ConstraintKey} {s : RelationSummary} (h : summaries[k]? = some s) (d : RelationSummary) :
    summaries.getD k d = s
theorem emitAtKey_snd (summaries : TreeMap ConstraintKey RelationSummary)
    (seen : TreeMap ConstraintKey Nat) (c : PolyConstraint) :
    (simplifySystem.emitAtKey summaries seen c).2
      = simplifySystem.emitted
          (summaries.getD (constraintKey c) (singleRelationSummary (constraintKind c)))
          (seen.getD (constraintKey c) 0) c
theorem emitAtKey_fst (summaries : TreeMap ConstraintKey RelationSummary)
    (seen : TreeMap ConstraintKey Nat) (c : PolyConstraint) :
    (simplifySystem.emitAtKey summaries seen c).1
      = if constraintKind c
            == (summaries.getD (constraintKey c)
                (singleRelationSummary (constraintKind c))).firstKind
          then seen.insert (constraintKey c) (seen.getD (constraintKey c) 0 + 1)
          else seen
theorem emitAtKey_snd_of_getElem?_eq_some {summaries : TreeMap ConstraintKey RelationSummary}
    {seen : TreeMap ConstraintKey Nat} {c : PolyConstraint} {s : RelationSummary}
    (hs : summaries[constraintKey c]? = some s) :
    (simplifySystem.emitAtKey summaries seen c).2
      = simplifySystem.emitted s (seen.getD (constraintKey c) 0) c
theorem emitAtKey_fst_of_constraintKind_ne {summaries : TreeMap ConstraintKey RelationSummary}
    {seen : TreeMap ConstraintKey Nat} {c : PolyConstraint} {s : RelationSummary}
    (hs : summaries[constraintKey c]? = some s) (hkind : constraintKind c ≠ s.firstKind) :
    (simplifySystem.emitAtKey summaries seen c).1 = seen
theorem getD_emitAtKey_fst_of_ne {summaries : TreeMap ConstraintKey RelationSummary}
    {seen : TreeMap ConstraintKey Nat} {c : PolyConstraint} {k : ConstraintKey}
    (hk : constraintKey c ≠ k) (d : Nat) :
    (simplifySystem.emitAtKey summaries seen c).1.getD k d = seen.getD k d
theorem holds_of_mem_emitAtKey {cs : List PolyConstraint} {x : Assignment}
    (hcs : ∀ c ∈ cs, c.Holds x) {seen : TreeMap ConstraintKey Nat} {c e : PolyConstraint}
    (hc : c ∈ cs) (he : e ∈ (simplifySystem.emitAtKey (simplifySystem.summaries cs) seen c).2) :
    e.Holds x
```

Constants and filters:

```lean
theorem holds_iff_of_isConstantConstraint {c : PolyConstraint}
    (h : isConstantConstraint c = true) (x : Assignment) :
    c.Holds x ↔ (constraintKind c).Rel 0 c.rhs
theorem isContradiction_iff_not_rel (c : PolyConstraint) :
    isContradiction c = true ↔ ¬(constraintKind c).Rel 0 c.rhs
theorem holds_iff_isContradiction_eq_false {c : PolyConstraint}
    (h : isConstantConstraint c = true) (x : Assignment) :
    c.Holds x ↔ isContradiction c = false
theorem mem_contradictingConstantConstraints {constraints : List PolyConstraint}
    {c : PolyConstraint} :
    c ∈ contradictingConstantConstraints constraints ↔
      c ∈ simplifySystem constraints ∧ isConstantConstraint c = true ∧
        isContradiction c = true
theorem mem_variableConstraints {constraints : List PolyConstraint} {c : PolyConstraint} :
    c ∈ (simplifySystem constraints).filter (fun c => !isConstantConstraint c) ↔
      c ∈ simplifySystem constraints ∧ isConstantConstraint c = false
```

## Deviations

None weakens a statement. Each is a change of form, a rename, or an addition.

1. **`evalLinear_eq_of_constraintKey_eq` is split in two.** `scratch/Prove.lean`
   states one conjunction, `evalLinear c.lhs x = evalLinear c'.lhs x ∧ c.rhs = c'.rhs`.
   The library has `evalLinear_eq_of_constraintKey_eq` (the value, with `x`
   after the hypothesis) and `rhs_eq_of_constraintKey_eq` (the right-hand
   side, which has no `x`). Each is then a rewrite rule, and every use in the
   file rewrites with both. `Statements.lean` proves the conjunction from the
   two. The value lemma is proved from `evalLinear_eq_sum`, as Revision 2
   asks; nothing in the file unfolds `evalLinear`.
2. **Implicit arguments.** An argument that a hypothesis determines is
   implicit, as the brief asks. This changes the binders, not the content, of
   `mem_simplifySystem` (`cs`, `c`), `summariesInv_step` (`m`, `pre`; the
   hypothesis now comes before `c`), `exists_firstOccurrence_mem`
   (`summaries`, `k`, `s`, `cs`, `seen`) and `holds_of_mem_emitAtKey`. Two calls
   name an implicit argument: `(seen := ∅)` in `holds_of_simplifySystem_holds`
   and `(pre := [])` in `summariesInv_summaries`.
   `mem_mapAccumL_snd` keeps the review's explicit binders, like its
   neighbours in `MapLemmas.lean`.
3. **Renames from `scratch/Prove.lean`.**

   | Scratch | Here | Why |
   |---|---|---|
   | `holds_iff_of_key_eq_of_kind_eq` | `holds_iff_of_constraintKey_eq_of_constraintKind_eq` | named for the functions in its hypotheses |
   | `holds_of_key_eq_of_eq_holds` | `holds_of_constraintKey_eq_of_eq_holds` | the same |
   | `eq_holds_of_key_eq_of_kind_ne` | `eq_holds_of_constraintKey_eq_of_constraintKind_ne` | the same |
   | `getD_summaries_of_getElem?` | `getD_summaries_of_getElem?_eq_some` | the library's form (`coeff_of_getElem?_eq_some`) |

   Every name the plan or the review's tables give is kept.
4. **`summariesInv_step` is assembled from three lemmas about `SummaryOf`**
   (`SummaryOf.append_of_ne`, `summaryOf_singleRelationSummary`,
   `SummaryOf.append_merge`), one per case of the step, in place of one
   long case analysis. Its statement is the review's.
5. **The fold of `summaries` has its own lemma**, `summariesInv_foldl`, where
   the scratch file has an inner `have`.
6. **`emitAtKey` is unfolded in two `rfl` lemmas only**, `emitAtKey_snd` and
   `emitAtKey_fst`; three more lemmas about it build on those. The scratch
   file unfolds it in three proofs.
7. **`of_mem_emitted` and item 1 go through `firstOccurrence_eq_eq` and
   `firstOccurrence_eq_self`**, so no proof splits on the `if` inside
   `firstOccurrence` or converts its Boolean test by hand.
8. **Item 3b goes through two lemmas with no case split on the assignment**:
   `holds_iff_of_isConstantConstraint` (a constant constraint says its
   relation holds between 0 and its right-hand side, which states "does not
   depend on `x`" directly) and `isContradiction_iff_not_rel` (what
   `isContradiction` tests, for any constraint, with no hypothesis).
9. **Additions**, each because a later proof will want the form or because it
   removed repetition:

   | Lemma | Use |
   |---|---|
   | `holds_of_mem_simplifySystem`, `holds_of_simplifySystem_holds` | the two implications of item 1; the first is what item 4 uses |
   | `exists_summaryOf_of_mem` | both parts of `SummariesInv` at a constraint of the list; after it no proof mentions `SummariesInv` |
   | `holds_iff_isContradiction_eq_false` | a constant constraint that is not a contradiction holds; makes item 5 direct |
   | `mem_contradictingConstantConstraints`, `mem_variableConstraints` | the two filters as membership statements; a caller does not need `List.mem_filter` and `Bool.not_eq_true'` |
   | `mergeRelationSummary_*`, `singleRelationSummary_otherKindPresent` | the fields of the two summary constructors, so that the invariant proofs do not unfold them |

10. **Not carried over from the scratch file**: `mem_collectAllVars` and
    `mem_collectAllVars_of_mem_variableConstraints`. Revision 2 puts
    `mem_collectAllVars` out of scope (`proof/transforms` proves it), and the
    second needs the first. The two `example`s for the call sites are in
    `impl-check/Usage.lean`, not in the library file.

## Lemmas added to the library

One, to `Proofs/MapLemmas.lean`, at the end of the `MapAccumL` section, with
the section's variables `{σ : Type u} {α : Type v} {β : Type w}`:

```lean
theorem mem_mapAccumL_snd (f : σ → α → σ × β) (s : σ) (xs : List α) (y : β)
    (h : y ∈ (mapAccumL f s xs).2) : ∃ s' x, x ∈ xs ∧ y = (f s' x).2
```

The contents list in that file's header is not edited, as agreed. The
orchestrator may want to add "membership of an output" to its `mapAccumL`
line when it merges.

One lemma in the new file is general and could move there later:
`getD_summaries_of_getElem?_eq_some` is `m.getD k d = b` from `m[k]? = some b`
for the summaries map, and holds for any `TreeMap`. I left it in
`SimplifySystem.lean`, stated for the one map it is used on, because
Revision 2 allows one addition to `MapLemmas.lean`.

## The route taken for item 1

The review's (Revision 2, point 3), with no change of substance.

- **Input holds, so output holds** (`holds_of_mem_simplifySystem`). An emitted
  constraint is in `(emitAtKey summaries seen c).2` for some input `c` and
  some state `seen` (`mem_mapAccumL_snd`). By `of_mem_emitted` it is `c`, or
  the equation of `c` when the summary has the flag set or its relation is
  `eq`. In the first of those two cases `SummaryOf.other` gives a constraint
  of the key with another relation, and two different relations are the
  equation (`RelationKind.eq_of_rel_of_rel`). In the second `c` is an equation
  already. No invariant over `mapAccumL` is involved.
- **Output holds, so input holds** (`holds_of_simplifySystem_holds`). For an
  input `d`, its key has a summary `s` (`exists_summaryOf_of_mem`), and the
  run from `∅` emits `firstOccurrence s c₀` for some `c₀` of the key with the
  summary's relation (`exists_firstOccurrence_mem`). If that is an equation,
  it implies `d` (`RelationKind.rel_of_eq`). Otherwise the flag is not set, so
  by `SummaryOf.all` `d` has the relation of `c₀`, and the two say the same.

Never proved, as the review predicted: anything about `firstKindCount` or
`repeatsFirstKind`, any value of `seen` other than "0 before the first
emission", that `firstKind` is the relation of the *first* constraint of the
key, and the default of `getD` in `emitAtKey`.

## What was hard

Little, given the scratch proof. The work was in the form, not the
mathematics.

- **Keeping `simp` out.** The scratch proofs lean on `simp` and `simpa` for
  list membership (`c ∈ pre ++ [c]`), for the Boolean tests in `emitted` and
  `firstOccurrence`, and to unfold `emitAtKey`. Each became a named lemma:
  the `firstOccurrence_*` and `emitAtKey_*` lemmas exist for this reason. The
  two `simp only` calls left rewrite a Boolean `||` and a `filter` predicate.
- **`ite` tests on `Bool`.** The tests of `emitted` are `(a != b) = true` and
  `(n == 0) = true`. A proof term for one, passed inline to `ite_eq_left` or
  `ite_eq_right` inside `rw`, is elaborated before the condition is known, so
  each is a `have` with its type written out.
- **`if_pos` and `if_neg` are deprecated in this toolchain** and warn; the
  file uses `ite_eq_left` and `ite_eq_right`, as `Pivot.lean` does.
- **`cases hs, ...` inside `⟨..., ...⟩`.** A `by` block as the first component
  of an anonymous constructor swallows the comma (`cases` takes several
  targets). The block in `summariesInv_summaries` is in parentheses.

Nothing about the statements turned out false or awkward, and no hypothesis
had to be added anywhere.
