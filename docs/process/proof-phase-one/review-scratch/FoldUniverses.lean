import Linear

/-! Plan review, point 7: `foldlM_eq_ok_of_forall_mem` with the universes of the `FoldlM`
section of `Proofs/ExceptLemmas.lean` (`ε : Type u`, `α : Type w`, `β : Type v`), not `Type`.
The planner's proof, unchanged. Expected: no output but one `#print axioms` line. -/

set_option autoImplicit false

namespace Linear.Simplex

universe u v w

theorem foldlM_eq_ok_of_forall_mem' {ε : Type u} {α : Type w} {β : Type v}
    {f : β → α → Except ε β} (P : β → Prop)
    (Q : α → β → Prop) {xs : List α} {b : β} (h0 : P b)
    (hstep : ∀ b x, x ∈ xs → P b →
      ∃ b', f b x = .ok b' ∧ P b' ∧ Q x b' ∧ ∀ y ∈ xs, Q y b → Q y b') :
    ∃ r, xs.foldlM f b = .ok r ∧ P r ∧ ∀ x ∈ xs, Q x r := by
  suffices H : ∀ (ys : List α) (b : β), (∀ y ∈ ys, y ∈ xs) → P b →
      ∃ r, ys.foldlM f b = .ok r ∧ P r ∧ (∀ x ∈ ys, Q x r) ∧ ∀ y ∈ xs, Q y b → Q y r by
    obtain ⟨r, hr, hP, hQ, -⟩ := H xs b (fun _ h => h) h0
    exact ⟨r, hr, hP, hQ⟩
  intro ys
  induction ys with
  | nil => exact fun b _ hP => ⟨b, rfl, hP, fun _ h => (nomatch h), fun _ _ h => h⟩
  | cons y ys ih =>
    intro b hys hP
    obtain ⟨b₁, hb₁, hP₁, hQ₁, hkeep₁⟩ := hstep b y (hys y List.mem_cons_self) hP
    obtain ⟨r, hr, hPr, hQr, hkeepr⟩ := ih b₁ (fun w hw => hys w (List.mem_cons_of_mem _ hw)) hP₁
    refine ⟨r, foldlM_cons_eq_ok.mpr ⟨b₁, hb₁, hr⟩, hPr, fun x hx => ?_,
      fun w hw hq => hkeepr w hw (hkeep₁ w hw hq)⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hkeepr x (hys x List.mem_cons_self) hQ₁
    · exact hQr x hx

end Linear.Simplex

#print axioms Linear.Simplex.foldlM_eq_ok_of_forall_mem'
