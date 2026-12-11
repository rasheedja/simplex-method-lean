import Linear.Simplex.Proofs.ExceptLemmas
import Linear.Simplex.Proofs.SimplifySystem
import Linear.Simplex.Proofs.PhaseOneDefs
import Linear.Simplex.Proofs.PhaseOneRows

/-!
# Phase one, the first half: the start state

`phaseOneStart reserved cs` is everything `runPhaseOne` computes before it
looks at the artificial variables (`Proofs/PhaseOneDefs.lean`): it simplifies
the constraints and drops the constant ones, turns each of the rest into an
equation with a slack variable, gives each equation a basic variable, adding
an artificial variable where the slack variable will not do, and solves each
row for its basic variable. This file proves that it answers, and that its
answer is a start state in the sense of `IsPhaseOneStart`. It uses no fuel and
makes no pivot.

## The main theorems

```
theorem phaseOneStart_ok (reserved : TreeSet Var) (cs : List PolyConstraint) :
    ∃ start, phaseOneStart reserved cs = .ok start

theorem phaseOneStart_spec {reserved : TreeSet Var} {cs : List PolyConstraint}
    {start : FeasibleSystem} (hcs : contradictingConstantConstraints cs = [])
    (h : phaseOneStart reserved cs = .ok start) : IsPhaseOneStart reserved cs start
```

The first has no hypothesis: none of the three "impossible" errors of
`toTableauRow` is reached, whatever the constraints are. The second needs
that no constant constraint is a contradiction, which is the branch of
`findFeasibleSolutionReserving` in which `runPhaseOne` is called. It is used
for `extend` and `restrict` only: the dropped constant constraints have to
hold.

`Proofs/PhaseOneFinish.lean` takes the second half of `runPhaseOne` from
`IsPhaseOneStart` to the answers, and `Proofs/PhaseOne.lean` puts the two
together.

## How the proofs are organised

What happens to one constraint is in `Proofs/PhaseOneRows.lean`. Here the
three steps are run over the list. Everything is derived from descriptions of
the lists by membership ("every equation comes from a constraint, and every
constraint has its equation"), never from positions.

1. **The equations** (`stdForm_facts`, `stdForm_extend`): the run of
   `toStandardEquation`, by induction on the constraints with the state
   generalised. The second lemma chooses the slack values.
2. **The rows** (`tableauRows_ok`, `tableauRows_facts`,
   `tableauRows_pairwise`): the run of `toTableauRow`, by induction on the
   equations.
3. **Lookups** (`getElem?_tableauOf`,
   `getElem?_tableauInDictionaryForm_tableauOf`): the rows of the start
   dictionary are the dictionary rows of the built rows, one each.
4. **Bounds** (`le_maxVar`, `max?_getD_bounds`): the three ids
   `runPhaseOne` computes with `max?.getD`.
5. **Inversion** (`phaseOneStart_eq_ok`): `phaseOneStart`, as the run of
   `toTableauRow` over the run of `toStandardEquation`. After this step no
   proof mentions `phaseOneStart`, `systemInStandardForm` or
   `systemWithArtificialVars`.
6. **The interface** (`phaseOneStart_ok`, `phaseOneStart_spec`).

**Ids by bounds.** A new id is fresh because it is larger than every id in
use. So freshness is carried as "every key is at most the current state":
each run starts from a state above every key of its input, a new slack or
artificial variable is the state plus one, and the state never goes down. The
lists of slack and artificial variables appear in the final statement only.

**Distinct basic variables.** `RowCompat t t'` says that neither of two built
rows has the other's basic variable as a key. A row has its own basic variable
as a key, so two compatible rows have different basic variables, and
`TreeMap.ofList` drops no row. It is also, word for word, what
`Dict.WellFormed` of the start dictionary asks.

## The definitions, for the proofs only

* `SlackCompat e e'`: neither equation has the other's slack variable as a
  key.
* `RowCompat t t'`: neither built row has the other's basic variable as a
  key.
* `tableauOf built`: the tableau `systemWithArtificialVars` returns, as a
  function of the built rows.

These three are for the proofs of the phase-one files only, as are `IsStd`,
`WellShaped`, `IsRow` and `dictRow` of `Proofs/PhaseOneRows.lean`. No main
theorem mentions them, and a later file should not either.

## Conventions

* No lemma here is `@[simp]`; they are used by name.
* As in `Proofs/PhaseOneRows.lean`: an equation with its slack variable is a
  pair `e`, a built row is a triple `t`, and their parts are written with
  projections.
* A statement about a run names the run in full,
  `(mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2`, so
  that it can be used on the term `phaseOneStart_eq_ok` gives. The proof of
  `phaseOneStart_spec` gives each such term a name with `generalize` once
  it has the facts about it.
-/

namespace Linear.Simplex

set_option autoImplicit false

universe u

open Std

/-! ## The equations: `toStandardEquation` over the constraints -/

section StandardForm

/-- Neither equation has the other's slack variable as a key. Two different
equations of a run are compatible, because a slack variable is new when it is
made. For the proofs of the phase-one files only. -/
def SlackCompat (e e' : Option Var × PolyConstraint) : Prop :=
  (∀ s, e.1 = some s → s ∉ e'.2.lhs) ∧ (∀ s, e'.1 = some s → s ∉ e.2.lhs)

/-- **The run of `toStandardEquation` over a list**, from a state `n` that is
at least every key of the constraints:

* the state does not go down;
* every equation is the standard equation of a constraint of the list, and
  its slack variable is above `n` and at most the final state;
* every constraint of the list has its standard equation in the output, with
  a slack variable above `n`;
* no equation has another equation's slack variable as a key.

The last is proved in the same induction because it needs the bounds of the
tail. -/
theorem stdForm_facts (n : Var) (V : List PolyConstraint)
    (hkeys : ∀ c ∈ V, ∀ w, w ∈ c.lhs → w ≤ n) :
    n ≤ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).1 ∧
    (∀ e ∈ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2,
      (∃ c ∈ V, IsStd c e) ∧ ∀ s, e.1 = some s →
        n < s ∧ s ≤ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).1) ∧
    (∀ c ∈ V, ∃ e ∈ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2,
      IsStd c e ∧ ∀ s, e.1 = some s → n < s) ∧
    (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2.Pairwise SlackCompat := by
  induction V generalizing n with
  | nil => exact ⟨Nat.le_refl n, fun _ h => (nomatch h), fun _ h => (nomatch h), List.Pairwise.nil⟩
  | cons c V ih =>
    rw [mapAccumL_cons]
    obtain ⟨hle, hslack⟩ := toStandardEquation_state n c
    have hkeys' : ∀ c' ∈ V, ∀ w, w ∈ c'.lhs →
        w ≤ (runPhaseOne.systemInStandardForm.toStandardEquation n c).1 :=
      fun c' hc' w hw => Nat.le_trans (hkeys c' (List.mem_cons_of_mem _ hc') w hw) hle
    obtain ⟨hle', hback, hfwd, hpair⟩ := ih _ hkeys'
    have hstd : IsStd c (runPhaseOne.systemInStandardForm.toStandardEquation n c).2 := ⟨n, rfl⟩
    refine ⟨Nat.le_trans hle hle', fun e he => ?_, fun c' hc' => ?_, ?_⟩
    · rcases List.mem_cons.mp he with rfl | he
      · refine ⟨⟨c, List.mem_cons_self, hstd⟩, fun s hs => ?_⟩
        obtain ⟨rfl, h1⟩ := hslack s hs
        exact ⟨Nat.lt_succ_self n, h1 ▸ hle'⟩
      · obtain ⟨⟨c', hc', hstd'⟩, hb⟩ := hback e he
        exact ⟨⟨c', List.mem_cons_of_mem _ hc', hstd'⟩,
          fun s hs => ⟨Nat.lt_of_le_of_lt hle (hb s hs).1, (hb s hs).2⟩⟩
    · rcases List.mem_cons.mp hc' with rfl | hc'
      · exact ⟨_, List.mem_cons_self, hstd, fun s hs => (hslack s hs).1 ▸ Nat.lt_succ_self n⟩
      · obtain ⟨e, he, hstd', hb⟩ := hfwd c' hc'
        exact ⟨e, List.mem_cons_of_mem _ he, hstd', fun s hs => Nat.lt_of_le_of_lt hle (hb s hs)⟩
    · refine List.pairwise_cons.mpr ⟨fun e' he' => ?_, hpair⟩
      obtain ⟨⟨c', hc', hstd'⟩, hb⟩ := hback e' he'
      refine ⟨fun s hs hmem => ?_, fun s' hs' hmem => ?_⟩
      · -- the head's slack variable is the state the tail starts from
        obtain ⟨rfl, h1⟩ := hslack s hs
        rcases hstd'.shape.2.1 _ hmem with h | h
        · exact absurd (hkeys c' (List.mem_cons_of_mem _ hc') _ h) (Nat.not_succ_le_self n)
        · exact absurd (hb _ h).1 (by rw [h1]; exact Nat.lt_irrefl _)
      · -- a slack variable of the tail is above the state the tail starts from
        have hgt := (hb s' hs').1
        rcases hstd.shape.2.1 _ hmem with h | h
        · exact absurd (Nat.le_trans (hkeys c List.mem_cons_self _ h) hle) (Nat.not_le.mpr hgt)
        · obtain ⟨-, h1⟩ := hslack s' h
          rw [h1] at hgt
          exact absurd (hslack s' h).1 (Nat.ne_of_gt hgt)

/-- **From the constraints to the equations.** A solution `y` of the
constraints extends to a solution `x` of the equations: `x` is `y` away from
the slack variables, and is non-negative at every slack variable. The slack
value of the head is set first; the tail does not mention the head's slack
variable, so the changed assignment still satisfies it. -/
theorem stdForm_extend (n : Var) (V : List PolyConstraint)
    (hkeys : ∀ c ∈ V, ∀ w, w ∈ c.lhs → w ≤ n) {y : Assignment} (hy : ∀ c ∈ V, c.Holds y) :
    ∃ x : Assignment,
      (∀ w, (∀ e ∈ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2,
          e.1 ≠ some w) → x w = y w) ∧
      (∀ e ∈ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2,
          ∀ s, e.1 = some s → 0 ≤ x s) ∧
      ∀ e ∈ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2,
        e.2.Holds x := by
  induction V generalizing n y with
  | nil => exact ⟨y, fun _ _ => rfl, fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | cons c V ih =>
    rw [mapAccumL_cons]
    obtain ⟨hle, hslack⟩ := toStandardEquation_state n c
    have hfresh : n + 1 ∉ c.lhs := fun h =>
      absurd (hkeys c List.mem_cons_self _ h) (Nat.not_succ_le_self n)
    obtain ⟨t, ht, hhead⟩ := toStandardEquation_holds n c (hy c List.mem_cons_self) hfresh
    have hkeys' : ∀ c' ∈ V, ∀ w, w ∈ c'.lhs →
        w ≤ (runPhaseOne.systemInStandardForm.toStandardEquation n c).1 :=
      fun c' hc' w hw => Nat.le_trans (hkeys c' (List.mem_cons_of_mem _ hc') w hw) hle
    -- the assignment with the head's slack value still satisfies the tail
    have hy' : ∀ c' ∈ V, c'.Holds
        (fun w => if (runPhaseOne.systemInStandardForm.toStandardEquation n c).2.1 = some w
          then t else y w) := by
      intro c' hc'
      refine SpecSanity.holds_congr c' y _ (fun w hw => ?_) (hy c' (List.mem_cons_of_mem _ hc'))
      have hne : (runPhaseOne.systemInStandardForm.toStandardEquation n c).2.1 ≠ some w := by
        intro h
        obtain ⟨rfl, -⟩ := hslack w h
        exact absurd (hkeys c' (List.mem_cons_of_mem _ hc') _ hw) (Nat.not_succ_le_self n)
      simp only [hne, ↓reduceIte]
    obtain ⟨x, hagree, hnn, hholds⟩ := ih _ hkeys' hy'
    obtain ⟨-, hback, -, -⟩ := stdForm_facts _ V hkeys'
    -- a variable at or below the state the tail starts from is no slack variable of the tail
    have hnot : ∀ w, w ≤ (runPhaseOne.systemInStandardForm.toStandardEquation n c).1 →
        ∀ e ∈ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation
          (runPhaseOne.systemInStandardForm.toStandardEquation n c).1 V).2, e.1 ≠ some w :=
      fun w hw e he h => absurd hw (Nat.not_le.mpr ((hback e he).2 w h).1)
    refine ⟨x, fun w hw => ?_, fun e he s hs => ?_, fun e he => ?_⟩
    · rw [hagree w fun e he => hw e (List.mem_cons_of_mem _ he)]
      simp only [hw _ List.mem_cons_self, ↓reduceIte]
    · rcases List.mem_cons.mp he with rfl | he
      · obtain ⟨rfl, h1⟩ := hslack s hs
        rw [hagree _ (hnot _ (by rw [h1]; exact Nat.le_refl _))]
        simp only [hs, ↓reduceIte]
        exact ht
      · exact hnn e he s hs
    · rcases List.mem_cons.mp he with rfl | he
      · refine SpecSanity.holds_congr _ _ x (fun w hw => ?_) hhead
        refine (hagree w (hnot w ?_)).symm
        have hstd : IsStd c (runPhaseOne.systemInStandardForm.toStandardEquation n c).2 := ⟨n, rfl⟩
        rcases hstd.shape.2.1 w hw with h | h
        · exact Nat.le_trans (hkeys c List.mem_cons_self w h) hle
        · obtain ⟨rfl, h1⟩ := hslack w h
          rw [h1]
          exact Nat.le_refl _
      · exact hholds e he

end StandardForm

/-! ## The rows: `toTableauRow` over the equations -/

section ArtificialVars

/-- Neither built row has the other's basic variable as a key. Two different
rows of a run are compatible: a basic variable is a slack variable, which no
other equation mentions, or a new artificial variable. For the proofs of the
phase-one files only. -/
def RowCompat (t t' : Var × Option Var × TableauRow) : Prop :=
  t.1 ∉ t'.2.2.lhs ∧ t'.1 ∉ t.2.2.lhs

/-- `RowCompat` is symmetric. -/
theorem RowCompat.symm {t t' : Var × Option Var × TableauRow} (h : RowCompat t t') :
    RowCompat t' t :=
  ⟨h.2, h.1⟩

/-- **The run of `toTableauRow` over well-shaped equations answers.** This is
where the three "impossible" errors of `toTableauRow` are excluded. -/
theorem tableauRows_ok (m : Var) (eqs : List (Option Var × PolyConstraint))
    (hshape : ∀ e ∈ eqs, WellShaped e) :
    ∃ m' built, mapAccumLM runPhaseOne.systemWithArtificialVars.toTableauRow m eqs
      = .ok (m', built) := by
  obtain ⟨m', built, h, -⟩ := mapAccumLM_eq_ok_of_forall (fun _ => True) (s := m) trivial
    (fun s e he _ => by
      rcases toTableauRow_cases s (hshape e he) with ⟨b, κ, -, -, -, -, h⟩ | h
      · exact ⟨_, _, h, trivial⟩
      · exact ⟨_, _, h, trivial⟩)
  exact ⟨m', built, h⟩

/-- **The rows a run of `toTableauRow` builds**, from state `m`:

* the state does not go down;
* every built row is the row of an equation of the list, and its artificial
  variable, if it has one, is above `m` and at most the final state;
* every equation of the list has its row in the output. -/
theorem tableauRows_facts {m m' : Var} {eqs : List (Option Var × PolyConstraint)}
    {built : List (Var × Option Var × TableauRow)} (hshape : ∀ e ∈ eqs, WellShaped e)
    (h : mapAccumLM runPhaseOne.systemWithArtificialVars.toTableauRow m eqs = .ok (m', built)) :
    m ≤ m' ∧
    (∀ t ∈ built, (∃ e ∈ eqs, ∃ k k', IsRow k k' e t) ∧
      ∀ a, t.2.1 = some a → m < a ∧ a ≤ m') ∧
    (∀ e ∈ eqs, ∃ t ∈ built, ∃ k k', IsRow k k' e t) := by
  induction eqs generalizing m built with
  | nil =>
    obtain ⟨rfl, rfl⟩ := (mapAccumLM_nil_eq_ok _ _ _ _).mp h
    exact ⟨Nat.le_refl _, fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | cons e eqs ih =>
    obtain ⟨m₁, t, built', ht, hrest, rfl⟩ := (mapAccumLM_cons_eq_ok _ _ _ _ _ _).mp h
    have hrow : IsRow m m₁ e t := ⟨hshape e List.mem_cons_self, ht⟩
    obtain ⟨hle, -, -, -, hart, -, -⟩ := hrow.facts
    obtain ⟨hle', hback, hfwd⟩ := ih (fun e' he' => hshape e' (List.mem_cons_of_mem _ he')) hrest
    refine ⟨Nat.le_trans hle hle', fun t' ht' => ?_, fun e' he' => ?_⟩
    · rcases List.mem_cons.mp ht' with rfl | ht'
      · refine ⟨⟨e, List.mem_cons_self, m, m₁, hrow⟩, fun a ha => ?_⟩
        obtain ⟨-, rfl, h1⟩ := hart a ha
        exact ⟨Nat.lt_succ_self m, h1 ▸ hle'⟩
      · obtain ⟨⟨e', he', hr⟩, hb⟩ := hback t' ht'
        exact ⟨⟨e', List.mem_cons_of_mem _ he', hr⟩,
          fun a ha => ⟨Nat.lt_of_le_of_lt hle (hb a ha).1, (hb a ha).2⟩⟩
    · rcases List.mem_cons.mp he' with rfl | he'
      · exact ⟨t, List.mem_cons_self, m, m₁, hrow⟩
      · obtain ⟨t', ht', hr⟩ := hfwd e' he'
        exact ⟨t', List.mem_cons_of_mem _ ht', hr⟩

/-- **No built row has another row's basic variable as a key**, when the run
starts from a state `m` that is at least every key of the equations and no
equation has another equation's slack variable as a key. There are four
cases, by whether each of the two basic variables is an artificial or a slack
variable; each is a comparison of ids or `SlackCompat`. -/
theorem tableauRows_pairwise {m m' : Var} {eqs : List (Option Var × PolyConstraint)}
    {built : List (Var × Option Var × TableauRow)} (hshape : ∀ e ∈ eqs, WellShaped e)
    (hkeys : ∀ e ∈ eqs, ∀ w, w ∈ e.2.lhs → w ≤ m) (hcompat : eqs.Pairwise SlackCompat)
    (h : mapAccumLM runPhaseOne.systemWithArtificialVars.toTableauRow m eqs = .ok (m', built)) :
    built.Pairwise RowCompat := by
  induction eqs generalizing m built with
  | nil =>
    obtain ⟨-, rfl⟩ := (mapAccumLM_nil_eq_ok _ _ _ _).mp h
    exact List.Pairwise.nil
  | cons e eqs ih =>
    obtain ⟨m₁, t, built', ht, hrest, rfl⟩ := (mapAccumLM_cons_eq_ok _ _ _ _ _ _).mp h
    have hrow : IsRow m m₁ e t := ⟨hshape e List.mem_cons_self, ht⟩
    obtain ⟨hle, -, -, hkeyt, hart, hnone, -⟩ := hrow.facts
    have hshape' : ∀ e' ∈ eqs, WellShaped e' :=
      fun e' he' => hshape e' (List.mem_cons_of_mem _ he')
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hcompat
    obtain ⟨-, hback, -⟩ := tableauRows_facts hshape' hrest
    refine List.pairwise_cons.mpr ⟨fun t' ht' => ?_,
      ih hshape' (fun e' he' w hw => Nat.le_trans (hkeys e' (List.mem_cons_of_mem _ he') w hw) hle)
        htail hrest⟩
    obtain ⟨⟨e', he', k, k', hrow'⟩, hb'⟩ := hback t' ht'
    obtain ⟨-, -, -, hkeyt', hart', hnone', -⟩ := hrow'.facts
    obtain ⟨hc1, hc2⟩ := hhead e' he'
    -- the slack variable of an equation is one of its keys, so it is at most `m`
    have hslack_le : ∀ e₀ ∈ e :: eqs, ∀ s, e₀.1 = some s → s ≤ m := fun e₀ he₀ s hs => by
      obtain ⟨κ, hκ, -⟩ := (hshape e₀ he₀).2 s hs
      exact hkeys e₀ he₀ s (mem_of_getElem?_eq_some hκ)
    refine ⟨fun hmem => ?_, fun hmem => ?_⟩
    · -- the head's basic variable is not a key of a tail row
      cases hma : t.2.1 with
      | some a =>
        obtain ⟨hta, rfl, h1⟩ := hart a hma
        rw [hta] at hmem
        rcases hkeyt' _ hmem with hk | hk
        · exact absurd (hkeys e' (List.mem_cons_of_mem _ he') _ hk) (Nat.not_succ_le_self m)
        · exact absurd (hb' _ hk).1 (by rw [h1]; exact Nat.lt_irrefl _)
      | none =>
        have hs := hnone hma
        rcases hkeyt' _ hmem with hk | hk
        · exact hc1 _ hs hk
        · exact absurd (Nat.lt_of_le_of_lt hle (hb' _ hk).1)
            (Nat.not_lt.mpr (hslack_le e List.mem_cons_self _ hs))
    · -- a tail row's basic variable is not a key of the head row
      cases hma' : t'.2.1 with
      | some a' =>
        obtain ⟨hta', -, -⟩ := hart' a' hma'
        have hgt := (hb' a' hma').1
        rw [hta'] at hmem
        rcases hkeyt _ hmem with hk | hk
        · exact absurd (Nat.le_trans (hkeys e List.mem_cons_self _ hk) hle) (Nat.not_le.mpr hgt)
        · obtain ⟨-, rfl, h1⟩ := hart a' hk
          rw [h1] at hgt
          exact Nat.lt_irrefl _ hgt
      | none =>
        have hs' := hnone' hma'
        rcases hkeyt _ hmem with hk | hk
        · exact hc2 _ hs' hk
        · obtain ⟨-, h2, -⟩ := hart _ hk
          exact absurd (hslack_le e' (List.mem_cons_of_mem _ he') _ hs')
            (by rw [h2]; exact Nat.not_succ_le_self m)

end ArtificialVars

/-! ## Lookups: the tableau and the dictionary of the built rows

`systemWithArtificialVars` puts the built rows into a map with
`TreeMap.ofList`, which keeps the last of two rows with one key. The built
rows have different keys, so every one of them is a row of the tableau, and
then of the dictionary. -/

section Lookup

/-- A symmetric relation that holds pairwise holds between any two different
elements of the list, in either order. `List.Pairwise` alone gives it only
for an element and a later one. -/
theorem pairwise_forall_mem {α : Type u} {R : α → α → Prop} (hsymm : ∀ a b, R a b → R b a)
    {l : List α} (h : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) : a = b ∨ R a b := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with hax | ha'
    · rcases List.mem_cons.mp hb with hbx | hb'
      · exact Or.inl (hax.trans hbx.symm)
      · exact Or.inr (hax ▸ hx b hb')
    · rcases List.mem_cons.mp hb with hbx | hb'
      · exact Or.inr (hsymm _ _ (hbx ▸ hx a ha'))
      · exact ih hxs ha' hb'

/-- The tableau `systemWithArtificialVars` returns, as a function of the
built rows: each row under its basic variable. For the proofs of the
phase-one files only. -/
abbrev tableauOf (built : List (Var × Option Var × TableauRow)) : Tableau :=
  TreeMap.ofList (built.map (fun t => (t.1, t.2.2)))

/-- **The rows of the tableau are the built rows**, when every row has its
basic variable as a key and no row has another row's basic variable as a key.
Without the two hypotheses `TreeMap.ofList` could drop a row whose key
repeats. -/
theorem getElem?_tableauOf {built : List (Var × Option Var × TableauRow)}
    (hself : ∀ t ∈ built, t.1 ∈ t.2.2.lhs) (hpair : built.Pairwise RowCompat) (b : Var)
    (row : TableauRow) :
    (tableauOf built)[b]? = some row ↔ ∃ t ∈ built, t.1 = b ∧ t.2.2 = row := by
  have hdistinct : (built.map (fun t => (t.1, t.2.2))).Pairwise
      (fun p q => ¬ compare p.1 q.1 = .eq) := by
    rw [List.pairwise_map]
    refine hpair.imp_of_mem ?_
    intro t t' _ ht' hc heq
    exact hc.1 ((compare_eq_iff_eq.mp heq) ▸ hself t' ht')
  constructor
  · intro h
    have hmem : b ∈ tableauOf built := mem_of_getElem?_eq_some h
    rw [TreeMap.mem_ofList, List.contains_iff_mem, List.map_map] at hmem
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem
    refine ⟨t, ht, rfl, ?_⟩
    have hlook : (tableauOf built)[t.1]? = some t.2.2 :=
      TreeMap.getElem?_ofList_of_mem (compare_eq_iff_eq.mpr rfl) hdistinct
        (List.mem_map.mpr ⟨t, ht, rfl⟩)
    exact Option.some.inj (hlook.symm.trans h)
  · rintro ⟨t, ht, rfl, rfl⟩
    exact TreeMap.getElem?_ofList_of_mem (compare_eq_iff_eq.mpr rfl) hdistinct
      (List.mem_map.mpr ⟨t, ht, rfl⟩)

/-- **The rows of the start dictionary are the dictionary rows of the built
rows**, one for each, under the same two hypotheses as `getElem?_tableauOf`. -/
theorem getElem?_tableauInDictionaryForm_tableauOf
    {built : List (Var × Option Var × TableauRow)} (hself : ∀ t ∈ built, t.1 ∈ t.2.2.lhs)
    (hpair : built.Pairwise RowCompat) (b : Var) (row : DictValue) :
    (tableauInDictionaryForm (tableauOf built))[b]? = some row ↔
      ∃ t ∈ built, t.1 = b ∧ row = dictRow b t.2.2 := by
  rw [getElem?_tableauInDictionaryForm, Option.map_eq_some_iff]
  constructor
  · rintro ⟨trow, htrow, rfl⟩
    obtain ⟨t, ht, hb, rfl⟩ := (getElem?_tableauOf hself hpair b trow).mp htrow
    exact ⟨t, ht, hb, rfl⟩
  · rintro ⟨t, ht, hb, rfl⟩
    exact ⟨t.2.2, (getElem?_tableauOf hself hpair b t.2.2).mpr ⟨t, ht, hb, rfl⟩, rfl⟩

/-- A basic variable of the start dictionary is the basic variable of a built
row. -/
theorem exists_of_mem_tableauInDictionaryForm_tableauOf
    {built : List (Var × Option Var × TableauRow)} (hself : ∀ t ∈ built, t.1 ∈ t.2.2.lhs)
    (hpair : built.Pairwise RowCompat) {b : Var}
    (hb : b ∈ tableauInDictionaryForm (tableauOf built)) : ∃ t ∈ built, t.1 = b := by
  rw [TreeMap.mem_iff_isSome_getElem?] at hb
  obtain ⟨row, hrow⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨t, ht, htb, -⟩ := (getElem?_tableauInDictionaryForm_tableauOf hself hpair b row).mp hrow
  exact ⟨t, ht, htb⟩

end Lookup

/-! ## Bounds: the ids `runPhaseOne` computes

`runPhaseOne` computes three ids with `max?.getD`: the largest id of the
problem, the largest id after the slack variables, and the largest id after
the artificial variables. The objective variable is the last plus one. -/

section Bounds

/-- Every reserved id and every key of a constraint is at most the id
`runPhaseOne` starts from. The ids are collected from the constraints as
given, so this covers a variable that occurs only in a dropped constant
constraint. -/
theorem le_maxVar {reserved : TreeSet Var} {cs : List PolyConstraint} {v : Var}
    (h : v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) :
    v ≤ (reserved ∪ collectAllVars [] cs).max?.getD 0 := by
  have hmem : v ∈ reserved ∪ collectAllVars [] cs := by
    rw [TreeSet.mem_union_iff]
    rcases h with h | ⟨c, hc, hv⟩
    · exact Or.inl h
    · right
      simp only [collectAllVars, List.map_nil, List.nil_append, mem_unions_map, mem_keysSet]
      exact ⟨c, hc, hv⟩
  cases hmax : (reserved ∪ collectAllVars [] cs).max? with
  | none =>
    rw [TreeSet.max?_eq_none_iff] at hmax
    exact absurd hmem (TreeSet.isEmpty_iff_forall_not_mem.mp hmax v)
  | some km =>
    rw [Option.getD_some]
    exact Nat.isLE_compare.mp ((TreeSet.max?_eq_some_iff_mem_and_forall.mp hmax).2 v hmem)

/-- The id after a list of ids that are all above `k`: at least `k`, and at
least every id of the list. This is how `runPhaseOne` computes its next id
from the slack variables and from the artificial variables. -/
theorem max?_getD_bounds {l : List Var} {k : Var} (h : ∀ a ∈ l, k < a) :
    k ≤ l.max?.getD k ∧ ∀ a ∈ l, a ≤ l.max?.getD k := by
  refine ⟨?_, fun a ha => List.le_max?_getD_of_mem ha⟩
  cases l with
  | nil => exact Nat.le_refl k
  | cons a l =>
    exact Nat.le_trans (Nat.le_of_lt (h a List.mem_cons_self))
      (List.le_max?_getD_of_mem List.mem_cons_self)

end Bounds

/-! ## Inversion: `phaseOneStart`, taken apart -/

section Inversion

/-- `systemInStandardForm`, as the run of `toStandardEquation`: the equations,
and their slack variables in reverse order. -/
theorem systemInStandardForm_eq (V : List PolyConstraint) (n : Var) :
    runPhaseOne.systemInStandardForm V n
      = ((mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2,
         ((mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2.filterMap
            (fun e => e.1)).reverse) :=
  rfl

/-- A successful `systemWithArtificialVars`, as the run of `toTableauRow`: the
tableau of the built rows, and their artificial variables. The solver writes
the two projections as pattern-matching lambdas; they are the projection
forms used here by `rfl`, and nothing after this lemma sees the pattern
form. -/
theorem systemWithArtificialVars_eq_ok {eqs : List (Option Var × PolyConstraint)} {m : Var}
    {r : Tableau × List Var} :
    runPhaseOne.systemWithArtificialVars eqs m = .ok r ↔
      ∃ m' built, mapAccumLM runPhaseOne.systemWithArtificialVars.toTableauRow m eqs
          = .ok (m', built) ∧
        r = (tableauOf built, built.filterMap (fun t => t.2.1)) := by
  unfold runPhaseOne.systemWithArtificialVars
  constructor
  · intro h
    obtain ⟨⟨m', built⟩, hb, hr⟩ := bind_eq_ok.mp h
    exact ⟨m', built, hb, (pure_eq_ok.mp hr).symm⟩
  · rintro ⟨m', built, hb, rfl⟩
    rw [hb]
    rfl

/-- **`phaseOneStart`, taken apart.** It answers exactly when the run of
`toTableauRow` over the standard equations answers, and then the start state
is made of the built rows. The run starts from the id after the slack
variables, and the objective variable is the id after the artificial
variables, plus one. -/
theorem phaseOneStart_eq_ok {reserved : TreeSet Var} {cs : List PolyConstraint}
    {start : FeasibleSystem} :
    phaseOneStart reserved cs = .ok start ↔
      ∃ m' built,
        mapAccumLM runPhaseOne.systemWithArtificialVars.toTableauRow
            (((mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation
                ((reserved ∪ collectAllVars [] cs).max?.getD 0)
                ((simplifySystem cs).filter (fun c => !isConstantConstraint c))).2.filterMap
                  (fun e => e.1)).reverse.max?.getD ((reserved ∪ collectAllVars [] cs).max?.getD 0))
            (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation
              ((reserved ∪ collectAllVars [] cs).max?.getD 0)
              ((simplifySystem cs).filter (fun c => !isConstantConstraint c))).2
          = .ok (m', built) ∧
        start =
          { dict := tableauInDictionaryForm (tableauOf built)
            slackVars :=
              ((mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation
                ((reserved ∪ collectAllVars [] cs).max?.getD 0)
                ((simplifySystem cs).filter (fun c => !isConstantConstraint c))).2.filterMap
                  (fun e => e.1)).reverse
            artificialVars := built.filterMap (fun t => t.2.1)
            objectiveVar :=
              (built.filterMap (fun t => t.2.1)).max?.getD
                (((mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation
                  ((reserved ∪ collectAllVars [] cs).max?.getD 0)
                  ((simplifySystem cs).filter (fun c => !isConstantConstraint c))).2.filterMap
                    (fun e => e.1)).reverse.max?.getD
                  ((reserved ∪ collectAllVars [] cs).max?.getD 0)) + 1 } := by
  unfold phaseOneStart
  simp only [systemInStandardForm_eq]
  constructor
  · intro h
    obtain ⟨⟨tab, arts⟩, hsys, hr⟩ := bind_eq_ok.mp h
    obtain ⟨m', built, hb, hta⟩ := systemWithArtificialVars_eq_ok.mp hsys
    cases hta
    exact ⟨m', built, hb, (pure_eq_ok.mp hr).symm⟩
  · rintro ⟨m', built, hb, rfl⟩
    rw [systemWithArtificialVars_eq_ok.mpr ⟨m', built, hb, rfl⟩]
    rfl

end Inversion

/-! ## The interface holds -/

section Spec

/-- **The first half of `runPhaseOne` answers**, whatever the constraints and
the reserved ids are: every standard equation is well shaped, so
`toTableauRow` does not throw. -/
theorem phaseOneStart_ok (reserved : TreeSet Var) (cs : List PolyConstraint) :
    ∃ start, phaseOneStart reserved cs = .ok start := by
  have hkeysV : ∀ c ∈ (simplifySystem cs).filter (fun c => !isConstantConstraint c),
      ∀ w, w ∈ c.lhs → w ≤ (reserved ∪ collectAllVars [] cs).max?.getD 0 :=
    fun c hc w hw => le_maxVar (Or.inr (mem_lhs_of_mem_variableConstraints hc hw))
  obtain ⟨-, hback, -, -⟩ := stdForm_facts _ _ hkeysV
  obtain ⟨m', built, hb⟩ := tableauRows_ok _ _ fun e he => by
    obtain ⟨⟨c, -, hstd⟩, -⟩ := hback e he
    exact hstd.wellShaped
  exact ⟨_, phaseOneStart_eq_ok.mpr ⟨m', built, hb, rfl⟩⟩

/-- **The first half of `runPhaseOne` establishes the interface.** When no
constant constraint is a contradiction, the state `phaseOneStart` answers
with is a start state of phase one for `cs` and `reserved`.

The proof names the pieces of the run in order, and collects the facts about
each before the next is named: the first id `n₀` and the constraints `V` that
are kept; their equations `eqs` and the id `n₁` after the slack variables;
the built rows `built` and the id `zp` after the artificial variables. Every
key of a built row is at most `zp`, and the objective variable is `zp + 1`.
Then there is one bullet for each field of `IsPhaseOneStart`. -/
theorem phaseOneStart_spec {reserved : TreeSet Var} {cs : List PolyConstraint}
    {start : FeasibleSystem} (hcs : contradictingConstantConstraints cs = [])
    (h : phaseOneStart reserved cs = .ok start) : IsPhaseOneStart reserved cs start := by
  obtain ⟨m', built, hbuilt, rfl⟩ := phaseOneStart_eq_ok.mp h
  -- the first id and the constraints that are kept
  generalize hn₀ : (reserved ∪ collectAllVars [] cs).max?.getD 0 = n₀ at hbuilt ⊢
  generalize hV : (simplifySystem cs).filter (fun c => !isConstantConstraint c) = V at hbuilt ⊢
  have hkeysV : ∀ c ∈ V, ∀ w, w ∈ c.lhs → w ≤ n₀ := fun c hc w hw => by
    rw [← hn₀]
    exact le_maxVar (Or.inr (mem_lhs_of_mem_variableConstraints (hV ▸ hc) hw))
  -- the equations, their slack variables and the id after them
  obtain ⟨-, hback, hfwd, hpairE⟩ := stdForm_facts n₀ V hkeysV
  have hextend := fun (y : Assignment) => stdForm_extend n₀ V hkeysV (y := y)
  generalize heqs : (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n₀ V).2 = eqs
    at hbuilt hback hfwd hpairE hextend ⊢
  have hshape : ∀ e ∈ eqs, WellShaped e := fun e he => by
    obtain ⟨⟨c, -, hstd⟩, -⟩ := hback e he
    exact hstd.wellShaped
  have hslack_mem : ∀ s, s ∈ (eqs.filterMap (fun e => e.1)).reverse ↔ ∃ e ∈ eqs, e.1 = some s :=
    fun s => by rw [List.mem_reverse, List.mem_filterMap]
  have hslack_gt : ∀ s ∈ (eqs.filterMap (fun e => e.1)).reverse, n₀ < s := fun s hs => by
    obtain ⟨e, he, hes⟩ := (hslack_mem s).mp hs
    exact ((hback e he).2 s hes).1
  obtain ⟨hn₀₁, hslack_le⟩ := max?_getD_bounds hslack_gt
  generalize hn₁ : (eqs.filterMap (fun e => e.1)).reverse.max?.getD n₀ = n₁
    at hbuilt hn₀₁ hslack_le ⊢
  generalize hslacks : (eqs.filterMap (fun e => e.1)).reverse = slacks
    at hslack_mem hslack_gt hslack_le ⊢
  have hkeysE : ∀ e ∈ eqs, ∀ w, w ∈ e.2.lhs → w ≤ n₁ := fun e he w hw => by
    obtain ⟨⟨c, hc, hstd⟩, -⟩ := hback e he
    rcases hstd.shape.2.1 w hw with h | h
    · exact Nat.le_trans (hkeysV c hc w h) hn₀₁
    · exact hslack_le w ((hslack_mem w).mpr ⟨e, he, h⟩)
  -- the built rows, their artificial variables and the id after them
  obtain ⟨-, hbackB, hfwdB⟩ := tableauRows_facts hshape hbuilt
  have hpairB := tableauRows_pairwise hshape hkeysE hpairE hbuilt
  have hart_mem : ∀ a, a ∈ built.filterMap (fun t => t.2.1) ↔ ∃ t ∈ built, t.2.1 = some a :=
    fun a => List.mem_filterMap
  have hart_gt : ∀ a ∈ built.filterMap (fun t => t.2.1), n₁ < a := fun a ha => by
    obtain ⟨t, ht, hta⟩ := (hart_mem a).mp ha
    exact ((hbackB t ht).2 a hta).1
  obtain ⟨hn₁z, hart_le⟩ := max?_getD_bounds hart_gt
  generalize hzp : (built.filterMap (fun t => t.2.1)).max?.getD n₁ = zp at hn₁z hart_le ⊢
  generalize harts : built.filterMap (fun t => t.2.1) = arts at hart_mem hart_gt hart_le ⊢
  have hrow : ∀ t ∈ built, ∃ e ∈ eqs, ∃ k k', IsRow k k' e t := fun t ht => (hbackB t ht).1
  have hself : ∀ t ∈ built, t.1 ∈ t.2.2.lhs := fun t ht => by
    obtain ⟨e, -, k, k', hr⟩ := hrow t ht
    obtain ⟨-, -, ⟨β, hβ, -, -⟩, -⟩ := hr.facts
    exact mem_of_getElem?_eq_some hβ
  have hkeysT : ∀ t ∈ built, ∀ w, w ∈ t.2.2.lhs → w ≤ zp := fun t ht w hw => by
    obtain ⟨e, he, k, k', hr⟩ := hrow t ht
    obtain ⟨-, -, -, hkey, -, -, -⟩ := hr.facts
    rcases hkey w hw with h | h
    · exact Nat.le_trans (hkeysE e he w h) hn₁z
    · exact hart_le w ((hart_mem w).mpr ⟨t, ht, h⟩)
  -- the rows of the dictionary
  have hlook := getElem?_tableauInDictionaryForm_tableauOf hself hpairB
  have hmemD : ∀ b, b ∈ tableauInDictionaryForm (tableauOf built) → ∃ t ∈ built, t.1 = b :=
    fun b hb => exists_of_mem_tableauInDictionaryForm_tableauOf hself hpairB hb
  -- at an assignment that is 0 at the artificial variables, a row of the dictionary holds
  -- exactly when its equation does
  have hrow_iff : ∀ t ∈ built, ∀ e ∈ eqs, ∀ k k', IsRow k k' e t → ∀ x : Assignment,
      (∀ a ∈ arts, x a = 0) → (x t.1 = (dictRow t.1 t.2.2).value x ↔ e.2.Holds x) :=
    fun t ht e he k k' hr x hx => by
      obtain ⟨-, -, ⟨β, hβ, hβ0, -⟩, -, -, -, hsem⟩ := hr.facts
      rw [value_dictRow_iff hβ hβ0 x, (hshape e he).holds_iff x,
        hsem x fun a ha => hx a ((hart_mem a).mpr ⟨t, ht, ha⟩)]
  refine
    { feasible := ⟨fun w dr hw b hb => ?_, fun w dr hw _ => ?_⟩
      objective_not_mem := fun hm => ?_
      coeff_objective_eq_zero := fun w dr hw => ?_
      artificial_mem := fun a ha => ?_
      objective_not_artificial := fun ha => ?_
      fresh := fun v hv => ?_
      extend := fun y hy => ?_
      restrict := fun x hs hn hart c hc => ?_ }
  · -- well formed: no row has a basic variable as a key, its own aside
    obtain ⟨t, ht, rfl, rfl⟩ := (hlook w dr).mp hw
    obtain ⟨t', ht', rfl⟩ := hmemD b hb
    rcases pairwise_forall_mem (fun _ _ => RowCompat.symm) hpairB ht' ht with rfl | hc
    · exact coeff_dictRow_eq_zero (Or.inl rfl)
    · exact coeff_dictRow_eq_zero (Or.inr hc.1)
  · -- the constants are non-negative
    obtain ⟨t, ht, rfl, rfl⟩ := (hlook w dr).mp hw
    obtain ⟨e, -, k, k', hr⟩ := hrow t ht
    obtain ⟨-, -, ⟨β, hβ, -, hnn⟩, -⟩ := hr.facts
    show 0 ≤ t.2.2.rhs / (t.2.2.lhs[t.1]?).getD 1
    rw [hβ, Option.getD_some]
    exact hnn
  · -- the objective variable is above every basic variable
    obtain ⟨t, ht, htz⟩ := hmemD _ hm
    have hle := hkeysT t ht t.1 (hself t ht)
    rw [htz] at hle
    exact absurd hle (Nat.not_succ_le_self zp)
  · -- and above every key
    obtain ⟨t, ht, rfl, rfl⟩ := (hlook w dr).mp hw
    exact coeff_dictRow_eq_zero (Or.inr fun hm =>
      absurd (hkeysT t ht _ hm) (Nat.not_succ_le_self zp))
  · -- an artificial variable is the basic variable of its row
    obtain ⟨t, ht, hta⟩ := (hart_mem a).mp ha
    obtain ⟨e, -, k, k', hr⟩ := hrow t ht
    obtain ⟨-, -, -, -, hart, -, -⟩ := hr.facts
    exact mem_of_getElem?_eq_some ((hlook a _).mpr ⟨t, ht, (hart a hta).1, rfl⟩)
  · exact absurd (hart_le _ ha) (Nat.not_succ_le_self zp)
  · -- an id of the problem is at most `n₀`; the new ids are above it
    have hv₀ : v ≤ n₀ := hn₀ ▸ le_maxVar hv
    refine ⟨fun hs => ?_, fun ha => ?_, fun hz => ?_⟩
    · exact absurd hv₀ (Nat.not_le.mpr (hslack_gt v hs))
    · exact absurd (Nat.le_trans hv₀ hn₀₁) (Nat.not_le.mpr (hart_gt v ha))
    · have hle := Nat.le_trans (Nat.le_trans hv₀ hn₀₁) hn₁z
      rw [hz] at hle
      exact absurd hle (Nat.not_succ_le_self zp)
  · -- extend: the slack values of `stdForm_extend`, and 0 at the artificial variables
    have hyV : ∀ c ∈ V, c.Holds y := by
      rw [← hV]
      exact (variableConstraints_holds_iff hcs y).mpr hy.2
    obtain ⟨xA, hagree, hnn, hholds⟩ := hextend y hyV
    have hx0 : ∀ a ∈ arts, (if a ∈ arts then 0 else xA a) = 0 :=
      fun a ha => by simp only [ha, ↓reduceIte]
    have hxA : ∀ v, v ∉ arts → (if v ∈ arts then 0 else xA v) = xA v :=
      fun v hv => by simp only [hv, ↓reduceIte]
    refine ⟨fun v => if v ∈ arts then 0 else xA v, fun w dr hw => ?_, fun v _ => ?_, hx0,
      fun v hvs hva _ => ?_⟩
    · obtain ⟨t, ht, rfl, rfl⟩ := (hlook w dr).mp hw
      obtain ⟨e, he, k, k', hr⟩ := hrow t ht
      refine (hrow_iff t ht e he k k' hr _ hx0).mpr ?_
      refine SpecSanity.holds_congr e.2 xA _ (fun w hw => ?_) (hholds e he)
      exact (hxA w fun hm => absurd (hkeysE e he w hw) (Nat.not_le.mpr (hart_gt w hm))).symm
    · show 0 ≤ if v ∈ arts then 0 else xA v
      by_cases hva : v ∈ arts
      · rw [hx0 v hva]
        exact Rat.le_refl
      · rw [hxA v hva]
        by_cases hsl : ∃ e ∈ eqs, e.1 = some v
        · obtain ⟨e, he, hes⟩ := hsl
          exact hnn e he v hes
        · rw [hagree v fun e he hes => hsl ⟨e, he, hes⟩]
          exact hy.1 v
    · show (if v ∈ arts then 0 else xA v) = y v
      rw [hxA v hva]
      exact hagree v fun e he hes => hvs ((hslack_mem v).mpr ⟨e, he, hes⟩)
  · -- restrict: row to equation, equation to constraint, and the dropped constraints hold
    refine (variableConstraints_holds_iff hcs x).mp (fun c hc => ?_) c hc
    rw [hV] at hc
    obtain ⟨e, he, hstd, hgt⟩ := hfwd c hc
    obtain ⟨t, ht, k, k', hr⟩ := hfwdB e he
    have hrowD := (hlook t.1 _).mpr ⟨t, ht, rfl, rfl⟩
    have heq := (hrow_iff t ht e he k k' hr x hart).mp (hs t.1 _ hrowD)
    refine hstd.holds_of_holds heq fun s hes => ⟨fun hm => ?_, hn s fun hz => ?_⟩
    · exact absurd (hkeysV c hc s hm) (Nat.not_le.mpr (hgt s hes))
    · have hle := Nat.le_trans (hslack_le s ((hslack_mem s).mpr ⟨e, he, hes⟩)) hn₁z
      rw [hz] at hle
      exact absurd hle (Nat.not_succ_le_self zp)

end Spec

end Linear.Simplex
