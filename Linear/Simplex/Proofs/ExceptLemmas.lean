/-!
# Lemmas about `Except`

Every solver function that can fail returns `Except SolverError _` and is
written with `do`, `pure`, `throw`, `List.mapM` and `List.foldlM`. Core has no
lemma that takes such a computation in `Except` apart or puts one together: for
the two list traversals it has the defining equations (`List.mapM_nil`,
`List.mapM_cons`, `List.foldlM_nil`, `List.foldlM_cons`), stated for any monad.
This file has the `Except` forms, for any error type, so that no later proof
unfolds `bind`, `pure` or `throw`, or redoes an induction over a list.

Nothing here mentions the solver, and the file imports nothing.
`mapAccumLM`, the third list traversal the solver uses, is a stand-in of
`Util.lean`; its lemmas are in `Proofs/MapLemmas.lean`.

Contents:

* `pure`, `throw` and `>>=`: the reductions, and what it means for a bind to
  be `.ok b` or `.error e`.
* `Except.toOption`, which is how `solve` forgets the error.
* `List.mapM`: a successful run taken apart (by `cons`, by position, by
  membership, as a `map`), the length, and the two forms that go the other
  way: every step answers so the whole does, and an error of the whole is the
  error of some step.
* `List.foldlM`: a successful run taken apart, and an invariant carried
  through the fold in both directions.
* `List.foldlM` with a goal per element (`foldlM_eq_ok_of_forall_mem`): the
  introduction form with an invariant, where each step also reaches a goal for
  its own element and keeps the goals of the others.

Conventions:

* A lemma named `<f>_eq_ok` is an `↔` that takes `<f> .. = .ok _` apart, and
  `<f>_eq_error` the same for an error. They are used in both directions:
  `.mp` on a hypothesis (soundness: the run answered, so each step did), `.mpr`
  to prove that a run answers (termination).
* `<fact>_of_mapM_eq_ok` is a consequence of a successful `mapM`.
  `<f>_eq_ok_of_forall` is an introduction form: from a fact about every
  step, the whole run answers.
* Only the four lemmas that decide `pure _` or `throw _` against `.ok _` or
  `.error _` are `@[simp]`: they have no hypothesis and close or simplify the
  leaf of a `do` block. `pure_eq` and `throw_eq` are not `simp`, because they
  would rewrite the left sides of those four away. The inversion lemmas are not
  `simp`, because they introduce an `∃`; name them.
* The statements are generic in the universes as far as `Except` allows: the
  two types of a bind share a universe, the element type of a list does not
  have to.
-/

namespace Linear.Simplex

set_option autoImplicit false

universe u v w x

/-! ## `pure`, `throw` and `>>=` -/

section Bind

variable {ε : Type u} {α β : Type v}

/-- `pure` in `Except` is `.ok`. For rewriting a `pure` that a `do` block ends
in; not `simp`, see the conventions of this file. -/
theorem pure_eq (a : α) : (pure a : Except ε α) = .ok a := rfl

/-- `throw` in `Except` is `.error`. For rewriting a `throw` of the solver into
the constructor; not `simp`, see the conventions of this file. -/
theorem throw_eq (e : ε) : (throw e : Except ε α) = .error e := rfl

/-- A bind after an answer runs the rest. This is how a proof steps forward
through a `do` block once the first step is known to be `.ok a`. -/
theorem ok_bind (a : α) (f : α → Except ε β) : ((.ok a : Except ε α) >>= f) = f a := rfl

/-- A bind after an error is that error: the rest of a `do` block does not run. -/
theorem error_bind (e : ε) (f : α → Except ε β) :
    ((.error e : Except ε α) >>= f) = .error e := rfl

/-- A bind answers exactly when its first step answers and the rest, run on
that answer, answers. The main tool for a `do` block: `.mp` takes a successful
run apart one step at a time, `.mpr` builds one. -/
theorem bind_eq_ok {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e =>
    rw [error_bind]
    constructor
    · intro h; cases h
    · rintro ⟨_, h, _⟩; cases h
  | ok a =>
    rw [ok_bind]
    constructor
    · intro h; exact ⟨a, rfl, h⟩
    · rintro ⟨a', h, hf⟩; cases h; exact hf

/-- A bind fails with `e` exactly when its first step fails with `e`, or the
first step answers and the rest fails with `e`. For a proof about which error a
`do` block can report. -/
theorem bind_eq_error {x : Except ε α} {f : α → Except ε β} {e : ε} :
    (x >>= f) = .error e ↔ x = .error e ∨ ∃ a, x = .ok a ∧ f a = .error e := by
  cases x with
  | error e' =>
    rw [error_bind]
    constructor
    -- The two equations are between errors of different result types.
    · intro h; cases h; exact Or.inl rfl
    · rintro (h | ⟨_, h, _⟩)
      · cases h; rfl
      · cases h
  | ok a =>
    rw [ok_bind]
    constructor
    · intro h; exact Or.inr ⟨a, rfl, h⟩
    · rintro (h | ⟨a', h, hf⟩)
      · cases h
      · cases h; exact hf

/-- A `do` block that ends in `pure a` and is known to be `.ok b`: then `a` is
`b`. The last step of taking a successful run apart. -/
@[simp] theorem pure_eq_ok {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  rw [pure_eq, Except.ok.injEq]

/-- A branch that throws did not answer. Closes the branches of a successful
run that end in `throw`. -/
@[simp] theorem throw_ne_ok {e : ε} {b : α} : (throw e : Except ε α) ≠ .ok b := by
  rw [throw_eq]
  intro h
  cases h

/-- A branch that ends in `pure` did not fail. Closes the branches of a failed
run that end in `pure`. -/
@[simp] theorem pure_ne_error {a : α} {e : ε} : (pure a : Except ε α) ≠ .error e := by
  rw [pure_eq]
  intro h
  cases h

/-- A branch that throws `e` and is known to be `.error e'`: then `e` is `e'`.
For reading off which error a `throw` of the solver reports. -/
@[simp] theorem throw_eq_error {e e' : ε} : (throw e : Except ε α) = .error e' ↔ e = e' := by
  rw [throw_eq, Except.error.injEq]

/-- Every outcome is an answer or an error. The case split a proof makes when
it has to show that a run answers and can rule the errors out. -/
theorem eq_ok_or_eq_error (x : Except ε α) : (∃ a, x = .ok a) ∨ ∃ e, x = .error e := by
  cases x with
  | error e => exact Or.inr ⟨e, rfl⟩
  | ok a => exact Or.inl ⟨a, rfl⟩

end Bind

/-! ## `Except.toOption`

`solve` is `twoPhaseSimplex` followed by `toOption`, so these two lemmas are
the bridge between the specification, which talks about `some result` and
`none`, and the solver, which talks about `.ok result` and `.error e`. -/

section ToOption

variable {ε : Type u} {α : Type v}

/-- `toOption` gives `some b` exactly for the answer `.ok b`. -/
theorem toOption_eq_some {x : Except ε α} {b : α} : x.toOption = some b ↔ x = .ok b := by
  cases x with
  | error e =>
    constructor
    · intro h; cases h
    · intro h; cases h
  | ok a =>
    constructor
    · intro h; cases h; rfl
    · intro h; cases h; rfl

/-- `toOption` gives `none` exactly for an error, whichever it is. -/
theorem toOption_eq_none {x : Except ε α} : x.toOption = none ↔ ∃ e, x = .error e := by
  cases x with
  | error e => exact ⟨fun _ => ⟨e, rfl⟩, fun _ => rfl⟩
  | ok a =>
    constructor
    · intro h; cases h
    · rintro ⟨_, h⟩; cases h

end ToOption

/-! ## `List.mapM`

`optimizeAllObjectives` is a `mapM` over the objectives. The step function is
`f`, the inputs `xs`, the outputs of a successful run `ys`. -/

section MapM

variable {ε : Type u} {α : Type w} {β : Type v}

/-- A successful `mapM` over no inputs gave no outputs. The base case of an
induction over a successful run. -/
theorem mapM_nil_eq_ok {f : α → Except ε β} {ys : List β} :
    ([] : List α).mapM f = .ok ys ↔ ys = [] := by
  rw [List.mapM_nil, pure_eq_ok]
  exact eq_comm

/-- A successful `mapM` over `x :: xs`, taken apart: the step on `x` answered,
the run on `xs` answered, and the outputs are the one followed by the others.
The inductive case of an induction over a successful run, and the fallback when
none of the lemmas below fits. -/
theorem mapM_cons_eq_ok {f : α → Except ε β} {x : α} {xs : List α} {ys : List β} :
    (x :: xs).mapM f = .ok ys ↔
      ∃ y ys', f x = .ok y ∧ xs.mapM f = .ok ys' ∧ ys = y :: ys' := by
  rw [List.mapM_cons]
  constructor
  · intro h
    obtain ⟨y, hy, h⟩ := bind_eq_ok.mp h
    obtain ⟨ys', hys, h⟩ := bind_eq_ok.mp h
    exact ⟨y, ys', hy, hys, (pure_eq_ok.mp h).symm⟩
  · rintro ⟨y, ys', hy, hys, rfl⟩
    rw [hy, ok_bind, hys, ok_bind, pure_eq]

/-- A successful `mapM` gave one output per input. -/
theorem length_of_mapM_eq_ok {f : α → Except ε β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    obtain rfl := mapM_nil_eq_ok.mp h
    rfl
  | cons x xs ih =>
    obtain ⟨y, ys', -, hys, rfl⟩ := mapM_cons_eq_ok.mp h
    rw [List.length_cons, List.length_cons, ih hys]

/-- A successful `mapM`, by position: the output at `i` is the step's answer on
the input at `i`. With `length_of_mapM_eq_ok` this says everything a successful
run says. -/
theorem getElem_of_mapM_eq_ok {f : α → Except ε β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) (i : Nat) (hx : i < xs.length) (hy : i < ys.length) :
    f xs[i] = .ok ys[i] := by
  induction xs generalizing ys i with
  | nil => cases hx
  | cons x xs ih =>
    obtain ⟨y, ys', hy', hys, rfl⟩ := mapM_cons_eq_ok.mp h
    cases i with
    | zero => exact hy'
    | succ i => exact ih hys i (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

/-- Every output of a successful `mapM` is the step's answer on some input.
The specification quantifies over the results (`∀ r ∈ result.objectiveResults`);
this turns such an `r` into the objective it was computed from. -/
theorem exists_of_mem_of_mapM_eq_ok {f : α → Except ε β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) {y : β} (hy : y ∈ ys) : ∃ x ∈ xs, f x = .ok y := by
  induction xs generalizing ys with
  | nil =>
    rw [mapM_nil_eq_ok.mp h] at hy
    cases hy
  | cons x xs ih =>
    obtain ⟨y', ys', hy', hys, rfl⟩ := mapM_cons_eq_ok.mp h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x, List.mem_cons_self, hy'⟩
    · obtain ⟨x', hx', hfx'⟩ := ih hys hy
      exact ⟨x', List.mem_cons_of_mem _ hx', hfx'⟩

/-- If each answer of the step carries something computable from the input
(`g y = g' x`), then the outputs of a successful `mapM` carry it for the whole
list. With `g` the objective a result records, this is "the results are for the
objectives that were asked, in order". -/
theorem map_of_mapM_eq_ok {δ : Type x} {f : α → Except ε β} {g : β → δ} {g' : α → δ}
    (hfg : ∀ x y, f x = .ok y → g y = g' x) {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) : ys.map g = xs.map g' := by
  induction xs generalizing ys with
  | nil =>
    rw [mapM_nil_eq_ok.mp h]
    rfl
  | cons x xs ih =>
    obtain ⟨y, ys', hy, hys, rfl⟩ := mapM_cons_eq_ok.mp h
    rw [List.map_cons, List.map_cons, hfg x y hy, ih hys]

/-- Introduction: if the step answers on every input, the `mapM` answers. A
proof that `optimizeAllObjectives` answers is this, once every objective is
known to answer with the same fuel. -/
theorem mapM_eq_ok_of_forall {f : α → Except ε β} {xs : List α}
    (h : ∀ x ∈ xs, ∃ y, f x = .ok y) : ∃ ys, xs.mapM f = .ok ys := by
  induction xs with
  | nil => exact ⟨[], mapM_nil_eq_ok.mpr rfl⟩
  | cons x xs ih =>
    obtain ⟨y, hy⟩ := h x List.mem_cons_self
    obtain ⟨ys, hys⟩ := ih (fun x' hx' => h x' (List.mem_cons_of_mem _ hx'))
    exact ⟨y :: ys, mapM_cons_eq_ok.mpr ⟨y, ys, hy, hys, rfl⟩⟩

/-- An error of a `mapM` is the error of the step on some input. For a proof
about which errors a run over a list can report. -/
theorem exists_of_mapM_eq_error {f : α → Except ε β} {xs : List α} {e : ε}
    (h : xs.mapM f = .error e) : ∃ x ∈ xs, f x = .error e := by
  induction xs with
  | nil =>
    rw [List.mapM_nil] at h
    exact absurd h pure_ne_error
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    rcases bind_eq_error.mp h with hx | ⟨y, -, h⟩
    · exact ⟨x, List.mem_cons_self, hx⟩
    · rcases bind_eq_error.mp h with hxs | ⟨ys, -, h⟩
      · obtain ⟨x', hx', hfx'⟩ := ih hxs
        exact ⟨x', List.mem_cons_of_mem _ hx', hfx'⟩
      · exact absurd h pure_ne_error

end MapM

/-! ## `List.foldlM`

`runPhaseOne.removeArtificialBasics` is a `foldlM` over the artificial
variables. The step function is `f`, the state before a step `b`, the final
state of a successful run `r`. -/

section FoldlM

variable {ε : Type u} {α : Type w} {β : Type v}

/-- A successful `foldlM` over no inputs returned the starting state. The base
case of an induction over a successful run. -/
theorem foldlM_nil_eq_ok {f : β → α → Except ε β} {b r : β} :
    ([] : List α).foldlM f b = .ok r ↔ b = r := by
  rw [List.foldlM_nil]
  exact pure_eq_ok

/-- A successful `foldlM` over `x :: xs`, taken apart: the step on `x` answered
with a state `b'`, and the run on `xs` from `b'` answered. The inductive case
of an induction over a successful run; use it when the invariant depends on how
far the fold has got, which the two lemmas below do not allow. -/
theorem foldlM_cons_eq_ok {f : β → α → Except ε β} {b r : β} {x : α} {xs : List α} :
    (x :: xs).foldlM f b = .ok r ↔ ∃ b', f b x = .ok b' ∧ xs.foldlM f b' = .ok r := by
  rw [List.foldlM_cons]
  exact bind_eq_ok

/-- An invariant through a successful `foldlM`: what holds of the starting
state and is kept by every successful step holds of the result. For a property
that `removeArtificialBasics` must keep, such as the solutions of the
dictionary. -/
theorem foldlM_eq_ok_induction {f : β → α → Except ε β} (P : β → Prop) {xs : List α} {b r : β}
    (h : xs.foldlM f b = .ok r) (h0 : P b)
    (hstep : ∀ b x b', x ∈ xs → P b → f b x = .ok b' → P b') : P r := by
  induction xs generalizing b with
  | nil =>
    rw [← foldlM_nil_eq_ok.mp h]
    exact h0
  | cons x xs ih =>
    obtain ⟨b', hb', h⟩ := foldlM_cons_eq_ok.mp h
    exact ih h (hstep b x b' List.mem_cons_self h0 hb')
      (fun b x' b'' hx' => hstep b x' b'' (List.mem_cons_of_mem _ hx'))

/-- Introduction: if from every state that satisfies `P` every step answers and
keeps `P`, the `foldlM` answers, and its result satisfies `P`. The invariant is
part of the statement because a step may answer only from good states: the step
of `removeArtificialBasics` throws on some rows. -/
theorem foldlM_eq_ok_of_forall {f : β → α → Except ε β} (P : β → Prop) {xs : List α} {b : β}
    (h0 : P b) (hstep : ∀ b x, x ∈ xs → P b → ∃ b', f b x = .ok b' ∧ P b') :
    ∃ r, xs.foldlM f b = .ok r ∧ P r := by
  induction xs generalizing b with
  | nil => exact ⟨b, foldlM_nil_eq_ok.mpr rfl, h0⟩
  | cons x xs ih =>
    obtain ⟨b', hb', hP⟩ := hstep b x List.mem_cons_self h0
    obtain ⟨r, hr, hPr⟩ := ih hP (fun b x' hx' => hstep b x' (List.mem_cons_of_mem _ hx'))
    exact ⟨r, foldlM_cons_eq_ok.mpr ⟨b', hb', hr⟩, hPr⟩

/-- Introduction with an invariant and a goal per element: if from every state
that satisfies `P` the step on `x` answers, keeps `P`, reaches `Q x`, and
keeps `Q y` for every `y`, then the fold answers, its result satisfies `P`,
and `Q x` holds of it for every `x` of the list. The step of
`removeArtificialBasics` needs the invariant both to remove its own variable
from the basis and to leave the others out of it. -/
theorem foldlM_eq_ok_of_forall_mem {f : β → α → Except ε β} (P : β → Prop) (Q : α → β → Prop)
    {xs : List α} {b : β} (h0 : P b)
    (hstep : ∀ b x, x ∈ xs → P b →
      ∃ b', f b x = .ok b' ∧ P b' ∧ Q x b' ∧ ∀ y ∈ xs, Q y b → Q y b') :
    ∃ r, xs.foldlM f b = .ok r ∧ P r ∧ ∀ x ∈ xs, Q x r := by
  -- Generalised to a part `ys` of the list: the goals reached so far are those
  -- of `ys`, and every goal that held of the starting state still holds.
  suffices H : ∀ (ys : List α) (b : β), (∀ y ∈ ys, y ∈ xs) → P b →
      ∃ r, ys.foldlM f b = .ok r ∧ P r ∧ (∀ x ∈ ys, Q x r) ∧ ∀ y ∈ xs, Q y b → Q y r by
    obtain ⟨r, hr, hP, hQ, -⟩ := H xs b (fun _ h => h) h0
    exact ⟨r, hr, hP, hQ⟩
  intro ys
  induction ys with
  | nil =>
    exact fun b _ hP => ⟨b, foldlM_nil_eq_ok.mpr rfl, hP, fun _ h => (nomatch h), fun _ _ h => h⟩
  | cons y ys ih =>
    intro b hys hP
    obtain ⟨b₁, hb₁, hP₁, hQ₁, hkeep₁⟩ := hstep b y (hys y List.mem_cons_self) hP
    obtain ⟨r, hr, hPr, hQr, hkeepr⟩ :=
      ih b₁ (fun w hw => hys w (List.mem_cons_of_mem _ hw)) hP₁
    refine ⟨r, foldlM_cons_eq_ok.mpr ⟨b₁, hb₁, hr⟩, hPr, fun x hx => ?_,
      fun w hw hq => hkeepr w hw (hkeep₁ w hw hq)⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hkeepr x (hys x List.mem_cons_self) hQ₁
    · exact hQr x hx

end FoldlM

end Linear.Simplex
