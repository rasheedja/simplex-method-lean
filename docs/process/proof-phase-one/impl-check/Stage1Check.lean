import Linear

set_option autoImplicit false

namespace Linear.Simplex
open Std

-- Part 0 and Defs, against the plan's statements (Revision 2 applied).
example (d : Dict) (v : Var) (row : DictValue) (x : Assignment) :
    Dict.Sat (d.insert v row) x ↔ x v = row.value x ∧ Dict.Sat (d.erase v) x :=
  Dict.sat_insert_iff d v row x
example (d : Dict) (v : Var) (x : Assignment) :
    Dict.Sat (d.erase v) x ↔ ∀ (w : Var) (r : DictValue), d[w]? = some r → w ≠ v → x w = r.value x :=
  Dict.sat_erase_iff d v x
example {d : Dict} {x : Assignment} (hs : d.Sat x) (v : Var) : Dict.Sat (d.erase v) x := hs.erase v
example {d : Dict} {v : Var} (hv : v ∉ d) (x : Assignment) : Dict.Sat (d.erase v) x ↔ d.Sat x :=
  Dict.sat_erase_of_not_mem hv x
example {d : Dict} (hwf : d.WellFormed) (v : Var) : Dict.WellFormed (d.erase v) := hwf.erase v
example {d : Dict} {v : Var} {row : DictValue} (hwf : d.WellFormed)
    (hrow : ∀ b, b ∈ d → coeff row.varMapSum b = 0) (hself : coeff row.varMapSum v = 0)
    (hold : ∀ (w : Var) (r : DictValue), d[w]? = some r → coeff r.varMapSum v = 0) :
    Dict.WellFormed (d.insert v row) := hwf.insert hrow hself hold
example (row : DictValue) (x : Assignment) (w : Var)
    (a : SimplexNum) (h : coeff row.varMapSum w = 0) :
    row.value (fun v => if v = w then a else x v) = row.value x :=
  row.value_update_of_coeff_eq_zero x w a h
example {d : Dict} {z : Var} {row : DictValue} {x : Assignment}
    (hz : z ∉ d) (hkey : ∀ (v : Var) (r : DictValue), d[v]? = some r → coeff r.varMapSum z = 0)
    (hself : coeff row.varMapSum z = 0) (hs : d.Sat x) :
    Dict.Sat (d.insert z row) (fun v => if v = z then row.value x else x v) :=
  Dict.sat_insert_update hz hkey hself hs
example {d : Dict} {z : Var} (hf : d.Feasible z) (v : Var) : Dict.Feasible z (d.erase v) := hf.erase v
example {d : Dict} {z : Var} {row : DictValue} (hf : d.Feasible z)
    (hrow : ∀ b, b ∈ d → coeff row.varMapSum b = 0) (hself : coeff row.varMapSum z = 0)
    (hold : ∀ (w : Var) (r : DictValue), d[w]? = some r → coeff r.varMapSum z = 0) :
    Dict.Feasible z (d.insert z row) := hf.insert_objective hrow hself hold
universe u v w
example {ε : Type u} {α : Type w} {β : Type v} {f : β → α → Except ε β} (P : β → Prop)
    (Q : α → β → Prop) {xs : List α} {b : β} (h0 : P b)
    (hstep : ∀ b x, x ∈ xs → P b →
      ∃ b', f b x = .ok b' ∧ P b' ∧ Q x b' ∧ ∀ y ∈ xs, Q y b → Q y b') :
    ∃ r, xs.foldlM f b = .ok r ∧ P r ∧ ∀ x ∈ xs, Q x r :=
  foldlM_eq_ok_of_forall_mem P Q h0 hstep
example {l : List Var} {a : Var} : a ∈ (TreeSet.ofList l : TreeSet Var) ↔ a ∈ l := mem_ofList_iff
example (fuel : Nat) (reservedVars : TreeSet Var) (unsimplifiedSystem : List PolyConstraint) :
    runPhaseOne fuel reservedVars unsimplifiedSystem
      = phaseOneStart reservedVars unsimplifiedSystem >>= phaseOneFinish fuel :=
  runPhaseOne_eq fuel reservedVars unsimplifiedSystem
example {fs : FeasibleSystem} {reserved : TreeSet Var} {cs : List PolyConstraint}
    (h : fs.Represents reserved cs) : ∃ y, NonnegSolution cs y := h.exists_nonnegSolution
example {fs : FeasibleSystem} {reserved : TreeSet Var} {cs : List PolyConstraint}
    (h : fs.Represents reserved cs) := h.coeff_objective_eq_zero
example {start : FeasibleSystem} {reserved : TreeSet Var} {cs : List PolyConstraint}
    (h : IsPhaseOneStart reserved cs start) := h.coeff_objective_eq_zero

end Linear.Simplex

open Linear.Simplex in
#print axioms Dict.getElem?_erase_eq_some_iff
open Linear.Simplex in
#print axioms Dict.getElem?_insert_eq_some_iff
open Linear.Simplex in
#print axioms Dict.sat_insert_iff
open Linear.Simplex in
#print axioms Dict.sat_erase_iff
open Linear.Simplex in
#print axioms Dict.Sat.erase
open Linear.Simplex in
#print axioms Dict.sat_erase_of_not_mem
open Linear.Simplex in
#print axioms Dict.WellFormed.erase
open Linear.Simplex in
#print axioms Dict.WellFormed.insert
open Linear.Simplex in
#print axioms DictValue.value_update_of_coeff_eq_zero
open Linear.Simplex in
#print axioms Dict.sat_insert_update
open Linear.Simplex in
#print axioms Dict.Feasible.erase
open Linear.Simplex in
#print axioms Dict.Feasible.insert_objective
#print axioms Linear.Simplex.foldlM_eq_ok_of_forall_mem
#print axioms Linear.Simplex.mem_ofList_iff
#print axioms Linear.Simplex.runPhaseOne_eq
#print axioms Linear.Simplex.FeasibleSystem.Represents.exists_nonnegSolution
