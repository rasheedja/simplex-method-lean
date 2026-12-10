import Linear

/-!
Stage Y2 check (commit 6, `Proofs/PhaseOneStart.lean`): each statement of A4
and A5 as `scratch/All.lean` has it (`:1354-1947`), with the scratch hypothesis
`S : SimplifyFacts` gone, closed by the library theorem, and the axioms of
every theorem of the file.

    nix develop -c lake env lean docs/process/proof-phase-one/impl-check/StageY2Check.lean

Expected: no errors, and every axioms line within
`[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Linear.Simplex
open Std

-- The definitions, by `rfl` against the scratch bodies.
example (e e' : Option Var × PolyConstraint) :
    SlackCompat e e'
      = ((∀ s, e.1 = some s → s ∉ e'.2.lhs) ∧ (∀ s, e'.1 = some s → s ∉ e.2.lhs)) := rfl
example (t t' : Var × Option Var × TableauRow) :
    RowCompat t t' = (t.1 ∉ t'.2.2.lhs ∧ t'.1 ∉ t.2.2.lhs) := rfl
example (built : List (Var × Option Var × TableauRow)) :
    tableauOf built = TreeMap.ofList (built.map (fun t => (t.1, t.2.2))) := rfl

-- A4
example (n : Var) (V : List PolyConstraint)
    (hkeys : ∀ c ∈ V, ∀ w, w ∈ c.lhs → w ≤ n) :
    n ≤ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).1 ∧
    (∀ e ∈ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2,
      (∃ c ∈ V, IsStd c e) ∧ ∀ s, e.1 = some s →
        n < s ∧ s ≤ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).1) ∧
    (∀ c ∈ V, ∃ e ∈ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2,
      IsStd c e ∧ ∀ s, e.1 = some s → n < s) ∧
    (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2.Pairwise SlackCompat :=
  stdForm_facts n V hkeys
example (n : Var) (V : List PolyConstraint)
    (hkeys : ∀ c ∈ V, ∀ w, w ∈ c.lhs → w ≤ n) {y : Assignment} (hy : ∀ c ∈ V, c.Holds y) :
    ∃ x : Assignment,
      (∀ w, (∀ e ∈ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2,
          e.1 ≠ some w) → x w = y w) ∧
      (∀ e ∈ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2,
          ∀ s, e.1 = some s → 0 ≤ x s) ∧
      ∀ e ∈ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2,
        e.2.Holds x := stdForm_extend n V hkeys hy
example (m : Var) (eqs : List (Option Var × PolyConstraint))
    (hshape : ∀ e ∈ eqs, WellShaped e) :
    ∃ m' built, mapAccumLM runPhaseOne.systemWithArtificialVars.toTableauRow m eqs
      = .ok (m', built) := tableauRows_ok m eqs hshape
example {m m' : Var} {eqs : List (Option Var × PolyConstraint)}
    {built : List (Var × Option Var × TableauRow)} (hshape : ∀ e ∈ eqs, WellShaped e)
    (h : mapAccumLM runPhaseOne.systemWithArtificialVars.toTableauRow m eqs = .ok (m', built)) :
    m ≤ m' ∧
    (∀ t ∈ built, (∃ e ∈ eqs, ∃ k k', IsRow k k' e t) ∧
      ∀ a, t.2.1 = some a → m < a ∧ a ≤ m') ∧
    (∀ e ∈ eqs, ∃ t ∈ built, ∃ k k', IsRow k k' e t) := tableauRows_facts hshape h
example {m m' : Var} {eqs : List (Option Var × PolyConstraint)}
    {built : List (Var × Option Var × TableauRow)} (hshape : ∀ e ∈ eqs, WellShaped e)
    (hkeys : ∀ e ∈ eqs, ∀ w, w ∈ e.2.lhs → w ≤ m) (hcompat : eqs.Pairwise SlackCompat)
    (h : mapAccumLM runPhaseOne.systemWithArtificialVars.toTableauRow m eqs = .ok (m', built)) :
    built.Pairwise RowCompat := tableauRows_pairwise hshape hkeys hcompat h
example {α : Type} {R : α → α → Prop} (hsymm : ∀ a b, R a b → R b a)
    {l : List α} (h : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) : a = b ∨ R a b :=
  pairwise_forall_mem hsymm h ha hb
example {t t' : Var × Option Var × TableauRow} (h : RowCompat t t') : RowCompat t' t := h.symm
example {built : List (Var × Option Var × TableauRow)}
    (hself : ∀ t ∈ built, t.1 ∈ t.2.2.lhs) (hpair : built.Pairwise RowCompat) (b : Var)
    (row : TableauRow) :
    (tableauOf built)[b]? = some row ↔ ∃ t ∈ built, t.1 = b ∧ t.2.2 = row :=
  getElem?_tableauOf hself hpair b row

-- A5
example {reserved : TreeSet Var} {cs : List PolyConstraint} {v : Var}
    (h : v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) :
    v ≤ (reserved ∪ collectAllVars [] cs).max?.getD 0 := le_maxVar h
example {l : List Var} {k : Var} (h : ∀ a ∈ l, k < a) :
    k ≤ l.max?.getD k ∧ ∀ a ∈ l, a ≤ l.max?.getD k := max?_getD_bounds h
example (V : List PolyConstraint) (n : Var) :
    runPhaseOne.systemInStandardForm V n
      = ((mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2,
         ((mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2.filterMap
            (fun e => e.1)).reverse) := systemInStandardForm_eq V n
example {eqs : List (Option Var × PolyConstraint)} {m : Var}
    {r : Tableau × List Var} :
    runPhaseOne.systemWithArtificialVars eqs m = .ok r ↔
      ∃ m' built, mapAccumLM runPhaseOne.systemWithArtificialVars.toTableauRow m eqs
          = .ok (m', built) ∧
        r = (tableauOf built, built.filterMap (fun t => t.2.1)) := systemWithArtificialVars_eq_ok
example {reserved : TreeSet Var} {cs : List PolyConstraint}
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
                  ((reserved ∪ collectAllVars [] cs).max?.getD 0)) + 1 } := phaseOneStart_eq_ok

-- The two theorems implementor X's last stage builds on, with no `SimplifyFacts`.
example (reserved : TreeSet Var) (cs : List PolyConstraint) :
    ∃ start, phaseOneStart reserved cs = .ok start := phaseOneStart_ok reserved cs
example {reserved : TreeSet Var} {cs : List PolyConstraint} {start : FeasibleSystem}
    (hcs : contradictingConstantConstraints cs = [])
    (h : phaseOneStart reserved cs = .ok start) : IsPhaseOneStart reserved cs start :=
  phaseOneStart_spec hcs h

-- Added, not in the plan.
example {built : List (Var × Option Var × TableauRow)} (hself : ∀ t ∈ built, t.1 ∈ t.2.2.lhs)
    (hpair : built.Pairwise RowCompat) (b : Var) (row : DictValue) :
    (tableauInDictionaryForm (tableauOf built))[b]? = some row ↔
      ∃ t ∈ built, t.1 = b ∧ row = dictRow b t.2.2 :=
  getElem?_tableauInDictionaryForm_tableauOf hself hpair b row
example {built : List (Var × Option Var × TableauRow)} (hself : ∀ t ∈ built, t.1 ∈ t.2.2.lhs)
    (hpair : built.Pairwise RowCompat) {b : Var}
    (hb : b ∈ tableauInDictionaryForm (tableauOf built)) : ∃ t ∈ built, t.1 = b :=
  exists_of_mem_tableauInDictionaryForm_tableauOf hself hpair hb

-- The consumer of Part C (`review-scratch/Review.lean.in`, R5) uses the two theorems this way.
example (reserved : TreeSet Var) (cs : List PolyConstraint)
    (hcs : contradictingConstantConstraints cs = []) :
    ∃ start, phaseOneStart reserved cs = .ok start ∧ IsPhaseOneStart reserved cs start := by
  obtain ⟨start, hstart⟩ := phaseOneStart_ok reserved cs
  exact ⟨start, hstart, phaseOneStart_spec hcs hstart⟩

end Linear.Simplex

#check @Linear.Simplex.phaseOneStart_ok
#check @Linear.Simplex.phaseOneStart_spec

#print axioms Linear.Simplex.stdForm_facts
#print axioms Linear.Simplex.stdForm_extend
#print axioms Linear.Simplex.RowCompat.symm
#print axioms Linear.Simplex.tableauRows_ok
#print axioms Linear.Simplex.tableauRows_facts
#print axioms Linear.Simplex.tableauRows_pairwise
#print axioms Linear.Simplex.pairwise_forall_mem
#print axioms Linear.Simplex.getElem?_tableauOf
#print axioms Linear.Simplex.getElem?_tableauInDictionaryForm_tableauOf
#print axioms Linear.Simplex.exists_of_mem_tableauInDictionaryForm_tableauOf
#print axioms Linear.Simplex.le_maxVar
#print axioms Linear.Simplex.max?_getD_bounds
#print axioms Linear.Simplex.systemInStandardForm_eq
#print axioms Linear.Simplex.systemWithArtificialVars_eq_ok
#print axioms Linear.Simplex.phaseOneStart_eq_ok
#print axioms Linear.Simplex.phaseOneStart_ok
#print axioms Linear.Simplex.phaseOneStart_spec
