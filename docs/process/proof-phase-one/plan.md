# Plan: phase one gives true answers

Branch `proof/phase-one`, on `proof/simplex-pivot`. It also needs three
theorems of `proof/simplify-system` (named under "What is assumed"), so that
branch has to be underneath before Parts A and C can be finished.

Every statement in this plan is proved in
`docs/process/proof-phase-one/scratch/All.lean` (about 2100 lines, scratch style,
no `sorry`, standard axioms only), with the three simplify-system theorems as
hypotheses. Line numbers below are in that file.

## Intention

`findFeasibleSolutionReserving fuel reserved cs` answers `none`
("infeasible"), `some fs` ("feasible, and here is a dictionary to optimise
over"), or an error. Prove that for a constraint list `cs` over non-negative
variables:

- `none` is true: no non-negative assignment satisfies `cs`;
- `some fs` is true, and `fs` is a faithful dictionary form of `cs`, in the
  form phase two needs to carry "optimal" and "unbounded" back to `cs`;
- the only error is running out of fuel.

No algorithm, spec or test file is edited.

## The shape of the work

`runPhaseOne` has two halves that meet in one value. The first half builds a
start state: a dictionary with no objective row, the slack and artificial
variables, and the id of the objective variable. It uses no fuel and looks at
no solution. The second half inserts the phase-one objective row, runs
`simplexPivot`, reads the verdict, and removes the artificial variables. The
value that passes between them is a `FeasibleSystem`: when there are no
artificial variables the second half returns it unchanged.

The plan follows that split:

| Part | What | New file | Scratch lines |
|---|---|---|---|
| 0 | library additions: `Sat`, `WellFormed`, `Feasible` under `insert` and `erase`; one `foldlM` lemma; small list and set lemmas | existing files | 220 |
| Defs | the predicates and the two halves as functions, with `runPhaseOne = start >>= finish` | `Proofs/PhaseOneDefs.lean` | 155 |
| A | the first half establishes `IsPhaseOneStart` | `Proofs/PhaseOneStart.lean` | 890 |
| B | from `IsPhaseOneStart`, the second half is sound | `Proofs/PhaseOneFinish.lean` | 610 |
| C | the theorems about `runPhaseOne`, `findFeasibleSolutionReserving`, `findFeasibleSolution` | `Proofs/PhaseOne.lean` | 110 |

**Parts A and B do not depend on each other.** Each needs Part 0 and Defs
only. A is list manipulation and fresh ids; B is dictionaries and
`simplexPivot`. They can be two branches, or two implementors on one branch
after Part 0 and Defs are in, or one implementor in the order 0, Defs, B, A,
C. The interface between them is the structure `IsPhaseOneStart`, fixed below.

## What is assumed

From `proof/simplify-system` (`Proofs/SimplifySystem.lean`; statements as in
that plan's Revision 2). Do not reprove them.

```lean
theorem not_holds_of_contradictingConstantConstraints_ne_nil {constraints : List PolyConstraint}
    (h : contradictingConstantConstraints constraints ≠ []) (x : Assignment) :
    ¬ ∀ c ∈ constraints, c.Holds x

theorem variableConstraints_holds_iff {constraints : List PolyConstraint}
    (h : contradictingConstantConstraints constraints = []) (x : Assignment) :
    (∀ c ∈ (simplifySystem constraints).filter (fun c => !isConstantConstraint c), c.Holds x)
      ↔ (∀ c ∈ constraints, c.Holds x)

theorem mem_lhs_of_mem_variableConstraints {constraints : List PolyConstraint}
    {c : PolyConstraint} {v : Var}
    (h : c ∈ (simplifySystem constraints).filter (fun c => !isConstantConstraint c))
    (hv : v ∈ c.lhs) : ∃ c' ∈ constraints, v ∈ c'.lhs
```

They are used in three places only: `phaseOneStart_ok` and
`phaseOneStart_spec` (the end of Part A) and
`findFeasibleSolutionReserving_none` (Part C). Everything else can be written
before `proof/simplify-system` is underneath. In the scratch file the three
are the fields of a hypothesis `SimplifyFacts` (`:986`).

From `proof/simplex-pivot`: `simplexPivot_optimal`, `simplexPivot_unbounded`,
`simplexPivot_error`, `pivot_feasible_of_constant_eq_zero`, and
`Proofs/Feasible.lean`.

## Definitions

### On the reading path of later theorems: fixed by this plan

`Proofs/PhaseOneDefs.lean`. Use exactly these, or stop and say why not.

```lean
/-- `y` is non-negative at every variable and satisfies every constraint: a
solution of the problem phase one is given. -/
def NonnegSolution (cs : List PolyConstraint) (y : Assignment) : Prop :=
  (∀ v, 0 ≤ y v) ∧ ∀ c ∈ cs, c.Holds y

/-- What phase one promises about the `FeasibleSystem` it returns for the
constraints `cs` and the reserved ids `reserved`. -/
structure FeasibleSystem.Represents (fs : FeasibleSystem) (reserved : TreeSet Var)
    (cs : List PolyConstraint) : Prop where
  feasible : Dict.Feasible fs.objectiveVar fs.dict
  objective_not_key : ∀ (v : Var) (row : DictValue), fs.dict[v]? = some row →
    coeff row.varMapSum fs.objectiveVar = 0
  fresh : ∀ v, (v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) →
    v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar
  artificial_not_mem : ∀ a ∈ fs.artificialVars, a ∉ fs.dict
  artificial_not_key : ∀ (v : Var) (row : DictValue), fs.dict[v]? = some row →
    ∀ a ∈ fs.artificialVars, a ∉ row.varMapSum
  extend : ∀ y, NonnegSolution cs y →
    ∃ x, Dict.FeasiblePoint fs.objectiveVar (fs.dict.erase fs.objectiveVar) x ∧
      ∀ v, v ∉ fs.slackVars → v ∉ fs.artificialVars → v ≠ fs.objectiveVar → x v = y v
  restrict : ∀ x, Dict.FeasiblePoint fs.objectiveVar (fs.dict.erase fs.objectiveVar) x →
    ∀ c ∈ cs, c.Holds x
```

`fs.Represents reserved cs` is what phase two and the assembly cite. Field by
field:

- `feasible`: `simplexPivot` may be started on the dictionary once an
  objective row is inserted.
- `objective_not_key`: no row reads the objective variable. With `feasible`
  this is what `Dict.Feasible.insert_objective` (Part 0) asks of the old rows.
- `fresh`: no id of `cs` or of `reserved` is a slack variable, an artificial
  variable or the objective variable. An objective whose keys are ids of `cs`
  or of `reserved` therefore mentions none of them.
- `artificial_not_mem`, `artificial_not_key`: the artificial variables are
  gone from the dictionary, as basic variables and as keys.
- `extend`: every solution of the problem is, on the ids that are not fresh, a
  feasible point of the dictionary without its objective row.
- `restrict`: every feasible point of the dictionary without its objective row
  satisfies the constraints.

### The interface between Part A and Part B: fixed by this plan

```lean
/-- Everything `runPhaseOne` computes before it looks at the artificial
variables: the start dictionary without an objective row, the slack and
artificial variables, and the id of the objective variable. -/
def phaseOneStart (reservedVars : TreeSet Var) (unsimplifiedSystem : List PolyConstraint) :
    Except SolverError FeasibleSystem := do
  let system := simplifySystem unsimplifiedSystem
  let variableConstraints := system.filter (fun constraint => !isConstantConstraint constraint)
  let maxVar := (reservedVars ∪ collectAllVars [] unsimplifiedSystem).max?.getD 0
  let (systemWithSlackVars, slackVars) :=
    runPhaseOne.systemInStandardForm variableConstraints maxVar
  let maxVarWithSlackVars := slackVars.max?.getD maxVar
  let (systemWithBasicVars, artificialVars) ←
    runPhaseOne.systemWithArtificialVars systemWithSlackVars maxVarWithSlackVars
  let finalMaxVar := artificialVars.max?.getD maxVarWithSlackVars
  pure
    { dict := tableauInDictionaryForm systemWithBasicVars
      slackVars := slackVars
      artificialVars := artificialVars
      objectiveVar := finalMaxVar + 1 }

/-- The rest of `runPhaseOne`, from the start state. -/
def phaseOneFinish (fuel : Nat) (start : FeasibleSystem) :
    Except SolverError (Option FeasibleSystem) :=
  if start.artificialVars.isEmpty then pure (some start)
  else do
    let artificialVarSet := Std.TreeSet.ofList start.artificialVars
    let phase1System :=
      start.dict.insert start.objectiveVar
        (runPhaseOne.createArtificialObjectiveRow start.dict start.artificialVars)
    let mPhase1Dict ← simplexPivot fuel start.objectiveVar phase1System
    match mPhase1Dict with
    | some phase1Dict =>
      let eliminateArtificialVarsFromPhase1Tableau :=
        phase1Dict.map
          (fun _ row => { row with varMapSum := withoutKeys row.varMapSum artificialVarSet })
      match eliminateArtificialVarsFromPhase1Tableau[start.objectiveVar]? with
      | none => throw (.impossible "findFeasibleSolution: objective row missing after phase one")
      | some row =>
        if row.constant = 0 then
          let dict ←
            runPhaseOne.removeArtificialBasics start.artificialVars artificialVarSet phase1Dict
          pure
            (some
              { dict := dict
                slackVars := start.slackVars
                artificialVars := start.artificialVars
                objectiveVar := start.objectiveVar })
        else if row.constant < 0 then
          pure none
        else
          throw
            (.impossible
              "findFeasibleSolution: Objective RHS is positive after pivoting. This should be impossible. System without artificial vars (in Dict form)")
    | none => pure none

/-- What the first half of `runPhaseOne` establishes about its start state. -/
structure IsPhaseOneStart (reserved : TreeSet Var) (cs : List PolyConstraint)
    (start : FeasibleSystem) : Prop where
  feasible : Dict.Feasible start.objectiveVar start.dict
  objective_not_mem : start.objectiveVar ∉ start.dict
  objective_not_key : ∀ (v : Var) (row : DictValue), start.dict[v]? = some row →
    coeff row.varMapSum start.objectiveVar = 0
  artificial_mem : ∀ a ∈ start.artificialVars, a ∈ start.dict
  objective_not_artificial : start.objectiveVar ∉ start.artificialVars
  fresh : ∀ v, (v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) →
    v ∉ start.slackVars ∧ v ∉ start.artificialVars ∧ v ≠ start.objectiveVar
  extend : ∀ y, NonnegSolution cs y →
    ∃ x, start.dict.Sat x ∧ (∀ v, v ≠ start.objectiveVar → 0 ≤ x v) ∧
      (∀ a ∈ start.artificialVars, x a = 0) ∧
      ∀ v, v ∉ start.slackVars → v ∉ start.artificialVars → v ≠ start.objectiveVar → x v = y v
  restrict : ∀ x, start.dict.Sat x → (∀ v, v ≠ start.objectiveVar → 0 ≤ x v) →
    (∀ a ∈ start.artificialVars, x a = 0) → ∀ c ∈ cs, c.Holds x
```

`phaseOneStart` and `phaseOneFinish` are the text of `runPhaseOne`
(`Solver/TwoPhase.lean:300-359`) cut at the `if`; `runPhaseOne_eq` below is
the proof that nothing was changed. They are definitions in a proof file, not
edits to the solver.

`IsPhaseOneStart` differs from `Represents` in three ways, each because the
artificial variables are still there: they are basic (`artificial_mem`); a
point must have them at 0 for `restrict`, and `extend` gives such a point; and
the dictionary has no objective row at all (`objective_not_mem`), so it is
used as it is, not with the row erased.

### Helper definitions

Named in the statements below. The implementor may change their form or
names, and says so in the report.

```lean
-- Part B
def stripRows (ks : TreeSet Var) (d : Dict) : Dict :=
  d.map (fun _ row => { row with varMapSum := withoutKeys row.varMapSum ks })

abbrev phase1System (start : FeasibleSystem) : Dict :=
  start.dict.insert start.objectiveVar
    (runPhaseOne.createArtificialObjectiveRow start.dict start.artificialVars)

structure RemoveInv (z : Var) (arts : List Var) (d₀ d : Dict) : Prop where
  feasible : d.Feasible z
  objective_mem : z ∈ d
  sat_iff : ∀ x, (∀ a ∈ arts, x a = 0) → (d.Sat x ↔ d₀.Sat x)
  constant_eq_zero : ∀ a ∈ arts, ∀ row, d[a]? = some row → row.constant = 0

-- Part A
def IsStd (c : PolyConstraint) (e : Option Var × PolyConstraint) : Prop :=
  ∃ k, e = (runPhaseOne.systemInStandardForm.toStandardEquation k c).2

def WellShaped (e : Option Var × PolyConstraint) : Prop :=
  e.2 = .eq e.2.lhs e.2.rhs ∧ ∀ s, e.1 = some s → ∃ κ, e.2.lhs[s]? = some κ ∧ κ ≠ 0

abbrev artCoeff (r : SimplexNum) : SimplexNum := if r ≥ 0 then 1 else -1

def IsRow (m m' : Var) (e : Option Var × PolyConstraint) (t : Var × Option Var × TableauRow) :
    Prop :=
  WellShaped e ∧ runPhaseOne.systemWithArtificialVars.toTableauRow m e = .ok (m', t)

abbrev dictRow (b : Var) (row : TableauRow) : DictValue :=
  { varMapSum := (row.lhs.erase b).map (fun _ c => (-c) / ((row.lhs[b]?).getD 1))
    constant := row.rhs / ((row.lhs[b]?).getD 1) }

def SlackCompat (e e' : Option Var × PolyConstraint) : Prop :=
  (∀ s, e.1 = some s → s ∉ e'.2.lhs) ∧ (∀ s, e'.1 = some s → s ∉ e.2.lhs)

def RowCompat (t t' : Var × Option Var × TableauRow) : Prop :=
  t.1 ∉ t'.2.2.lhs ∧ t'.1 ∉ t.2.2.lhs

abbrev tableauOf (built : List (Var × Option Var × TableauRow)) : Tableau :=
  TreeMap.ofList (built.map (fun t => (t.1, t.2.2)))
```

### Design decisions, all deliberate

- **Non-negative everywhere.** `NonnegSolution` asks `0 ≤ y v` at every
  variable. The transforms branch states its results with `FeasibleNonneg`,
  which asks it only at the mentioned variables. The two meet through three
  lemmas that the transforms plan already assigns to its `Proofs/Nonneg.lean`
  (`feasibleNonneg_of_nonneg`, `FeasibleNonneg.exists_nonneg`,
  `exists_feasibleNonneg_iff`): a `NonnegSolution` is a `FeasibleNonneg` point
  for any objectives, and a `FeasibleNonneg` point becomes a `NonnegSolution`
  by setting the unmentioned variables to 0. `NonnegSolution cs y'` unfolds to
  the first two conjuncts of `FeasibleNonneg.exists_nonneg`. So "no
  `NonnegSolution`" is "no `FeasibleNonneg` point", and this branch does not
  import `Nonneg.lean`.
- **The correspondence is about the dictionary without its objective row.**
  With artificial variables the returned dictionary still holds the phase-one
  objective row under `fs.objectiveVar`; without them it has no such row
  (`findFeasibleSolutionReserving_objective_mem_iff`). Phase two inserts its
  own row over it either way. `extend` and `restrict` therefore speak of
  `fs.dict.erase fs.objectiveVar`, and
  `Dict.sat_insert_iff` (Part 0) turns a solution of
  `fs.dict.insert fs.objectiveVar row` into one of it.
- **`restrict` gives the constraints, not a `NonnegSolution`.** A feasible
  point of a dictionary may be negative at the objective variable. The
  constraints do not mention it (`fresh`), so the caller can change it there.
- **Agreement off the fresh ids.** `extend` says `x v = y v` for every `v`
  that is not a slack variable, an artificial variable or the objective
  variable. With `fresh`, an objective over ids of `cs` and `reserved` has the
  same value at `x` and at `y`.
- **Ids by bounds.** Inside Part A freshness is carried as "every key is at
  most the current state"; the lists of slack and artificial variables appear
  only in the final statement.

## Theorems

Section variables used below, all implicit: `fuel : Nat`,
`reserved : TreeSet Var`, `cs : List PolyConstraint`,
`start fs : FeasibleSystem`, `d : Dict`, `z v : Var`, `row : DictValue`,
`x : Assignment`, `arts : List Var`.

### Part 0. Library additions

`Proofs/LinearExpr.lean`. The transforms plan adds the same lemma, in a new
last section "Constraints, objectives and feasibility". Use its statement and
that section; whichever branch is linearised second drops its copy.

```lean
theorem holds_congr (c : PolyConstraint) (x y : Assignment)
    (h : ∀ var, var ∈ c.lhs → x var = y var) : c.Holds x ↔ c.Holds y
```

`Proofs/Dict.lean`, a new section "`Sat` and `WellFormed` under `insert` and
`erase`", and two lemmas in the `DictValue.value` and `extend` sections:

```lean
theorem Dict.sat_insert_iff (d : Dict) (v : Var) (row : DictValue) (x : Assignment) :
    Dict.Sat (d.insert v row) x ↔ x v = row.value x ∧ Dict.Sat (d.erase v) x

theorem Dict.sat_erase_iff (d : Dict) (v : Var) (x : Assignment) :
    Dict.Sat (d.erase v) x ↔ ∀ (w : Var) (r : DictValue), d[w]? = some r → w ≠ v → x w = r.value x

theorem Dict.Sat.erase (hs : d.Sat x) (v : Var) : Dict.Sat (d.erase v) x

theorem Dict.sat_erase_of_not_mem (hv : v ∉ d) (x : Assignment) :
    Dict.Sat (d.erase v) x ↔ d.Sat x

theorem Dict.WellFormed.erase (hwf : d.WellFormed) (v : Var) : Dict.WellFormed (d.erase v)

/-- The new row must not mention a basic variable or its own variable, and no
old row may mention the new variable. -/
theorem Dict.WellFormed.insert (hwf : d.WellFormed)
    (hrow : ∀ b, b ∈ d → coeff row.varMapSum b = 0) (hself : coeff row.varMapSum v = 0)
    (hold : ∀ (w : Var) (r : DictValue), d[w]? = some r → coeff r.varMapSum v = 0) :
    Dict.WellFormed (d.insert v row)

theorem DictValue.value_update_of_coeff_eq_zero (row : DictValue) (x : Assignment) (w : Var)
    (a : SimplexNum) (h : coeff row.varMapSum w = 0) :
    row.value (fun v => if v = w then a else x v) = row.value x

/-- Setting a variable that the dictionary neither has nor reads to the value
of a row: a solution of the dictionary with that row inserted. -/
theorem Dict.sat_insert_update {d : Dict} {z : Var} {row : DictValue} {x : Assignment}
    (hz : z ∉ d) (hkey : ∀ (v : Var) (r : DictValue), d[v]? = some r → coeff r.varMapSum z = 0)
    (hself : coeff row.varMapSum z = 0) (hs : d.Sat x) :
    Dict.Sat (d.insert z row) (fun v => if v = z then row.value x else x v)
```

`Proofs/Feasible.lean`:

```lean
theorem Dict.Feasible.erase (hf : d.Feasible z) (v : Var) : Dict.Feasible z (d.erase v)

/-- The objective row has no sign condition. -/
theorem Dict.Feasible.insert_objective (hf : d.Feasible z)
    (hrow : ∀ b, b ∈ d → coeff row.varMapSum b = 0) (hself : coeff row.varMapSum z = 0)
    (hold : ∀ (w : Var) (r : DictValue), d[w]? = some r → coeff r.varMapSum z = 0) :
    Dict.Feasible z (d.insert z row)
```

`Proofs/ExceptLemmas.lean`, section `FoldlM`, after `foldlM_eq_ok_of_forall`:

```lean
/-- Introduction with an invariant and a goal per element: if from every state
that satisfies `P` the step on `x` answers, keeps `P`, reaches `Q x`, and
keeps `Q y` for every `y`, then the fold answers, its result satisfies `P`,
and `Q x` holds of it for every `x` of the list. -/
theorem foldlM_eq_ok_of_forall_mem {ε α β : Type} {f : β → α → Except ε β} (P : β → Prop)
    (Q : α → β → Prop) {xs : List α} {b : β} (h0 : P b)
    (hstep : ∀ b x, x ∈ xs → P b →
      ∃ b', f b x = .ok b' ∧ P b' ∧ Q x b' ∧ ∀ y ∈ xs, Q y b → Q y b') :
    ∃ r, xs.foldlM f b = .ok r ∧ P r ∧ ∀ x ∈ xs, Q x r
```

This replaces `foldlM_eq_ok_forall_mem`, the lemma the fuel review deferred to
this branch. That lemma has no invariant, and the fold of `removeBasic` needs
the invariant to reach its per-element goal, so it does not fit. It is proved
in scratch for the record (`:543`) and is not a
deliverable.

`Proofs/MapLemmas.lean`:

```lean
/-- A symmetric relation that holds pairwise holds between any two different
elements of the list. -/
theorem pairwise_forall_mem {α : Type} {R : α → α → Prop} (hsymm : ∀ a b, R a b → R b a)
    {l : List α} (h : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) : a = b ∨ R a b

/-- Membership in a set built from a list. -/
theorem mem_ofList_iff {a : Var} : a ∈ (TreeSet.ofList arts : TreeSet Var) ↔ a ∈ arts

/-- The id after a list of ids that are all above `k`: at least `k`, and at
least every id of the list. This is how `runPhaseOne` computes its next id. -/
theorem max?_getD_bounds {l : List Var} {k : Var} (h : ∀ a ∈ l, k < a) :
    k ≤ l.max?.getD k ∧ ∀ a ∈ l, a ≤ l.max?.getD k
```

### Defs. `Proofs/PhaseOneDefs.lean`

```lean
/-- `runPhaseOne` is its two halves. -/
theorem runPhaseOne_eq (fuel : Nat) (reservedVars : TreeSet Var)
    (unsimplifiedSystem : List PolyConstraint) :
    runPhaseOne fuel reservedVars unsimplifiedSystem
      = phaseOneStart reservedVars unsimplifiedSystem >>= phaseOneFinish fuel

/-- A represented system has a solution: the basic solution of the dictionary
without its objective row. This is `Sound.feasible`. -/
theorem FeasibleSystem.Represents.exists_nonnegSolution {fs : FeasibleSystem}
    {reserved : TreeSet Var} {cs : List PolyConstraint} (h : fs.Represents reserved cs) :
    ∃ y, NonnegSolution cs y
```

### Part A. The first half establishes the interface (`Proofs/PhaseOneStart.lean`)

**A1. One constraint to one equation** (`toStandardEquation`).

```lean
theorem toStandardEquation_cases (k : Var) (c : PolyConstraint) :
    (∃ v r, c = .eq v r ∧
      runPhaseOne.systemInStandardForm.toStandardEquation k c = (k, (none, .eq v r))) ∨
    (∃ v r, c = .leq v r ∧
      runPhaseOne.systemInStandardForm.toStandardEquation k c
        = (k + 1, (some (k + 1), .eq (v.insert (k + 1) 1) r))) ∨
    (∃ v r, c = .geq v r ∧
      runPhaseOne.systemInStandardForm.toStandardEquation k c
        = (k + 1, (some (k + 1), .eq (v.insert (k + 1) (-1)) r)))

theorem toStandardEquation_state (k : Var) (c : PolyConstraint) :
    k ≤ (runPhaseOne.systemInStandardForm.toStandardEquation k c).1 ∧
      ∀ s, (runPhaseOne.systemInStandardForm.toStandardEquation k c).2.1 = some s →
        s = k + 1 ∧ (runPhaseOne.systemInStandardForm.toStandardEquation k c).1 = k + 1

theorem IsStd.shape {c : PolyConstraint} {e : Option Var × PolyConstraint} (h : IsStd c e) :
    e.2 = .eq e.2.lhs e.2.rhs ∧ (∀ w, w ∈ e.2.lhs → w ∈ c.lhs ∨ e.1 = some w) ∧
      ∀ s, e.1 = some s → ∃ κ, e.2.lhs[s]? = some κ ∧ κ ≠ 0

/-- From the equation back to the constraint. -/
theorem IsStd.holds_of_holds {c : PolyConstraint} {e : Option Var × PolyConstraint}
    (h : IsStd c e) {x : Assignment} (he : e.2.Holds x)
    (hs : ∀ s, e.1 = some s → s ∉ c.lhs ∧ 0 ≤ x s) : c.Holds x

/-- From the constraint to the equation: a non-negative slack value. -/
theorem toStandardEquation_holds (k : Var) (c : PolyConstraint) {y : Assignment}
    (hc : c.Holds y) (hfresh : k + 1 ∉ c.lhs) :
    ∃ t, 0 ≤ t ∧
      (runPhaseOne.systemInStandardForm.toStandardEquation k c).2.2.Holds
        (fun w => if (runPhaseOne.systemInStandardForm.toStandardEquation k c).2.1 = some w
          then t else y w)
```

**A2. One equation to one tableau row** (`toTableauRow`).

```lean
theorem IsStd.wellShaped {c : PolyConstraint} {e : Option Var × PolyConstraint} (h : IsStd c e) :
    WellShaped e

theorem WellShaped.holds_iff {e : Option Var × PolyConstraint} (h : WellShaped e)
    (x : Assignment) : e.2.Holds x ↔ evalLinear e.2.lhs x = e.2.rhs

/-- The two outcomes on a well-shaped equation. In particular `toTableauRow`
does not throw on one: its three `.impossible` sites are not reached. -/
theorem toTableauRow_cases (m : Var) {e : Option Var × PolyConstraint} (he : WellShaped e) :
    (∃ b κ, e.1 = some b ∧ e.2.lhs[b]? = some κ ∧ κ ≠ 0 ∧
        ¬(e.2.rhs ≠ 0 ∧ signum κ ≠ signum e.2.rhs) ∧
        runPhaseOne.systemWithArtificialVars.toTableauRow m e
          = .ok (m, (b, none, { lhs := e.2.lhs, rhs := e.2.rhs }))) ∨
      runPhaseOne.systemWithArtificialVars.toTableauRow m e
        = .ok (m + 1, (m + 1, some (m + 1),
            { lhs := e.2.lhs.insert (m + 1) (artCoeff e.2.rhs), rhs := e.2.rhs }))

theorem IsRow.facts {m m' : Var} {e : Option Var × PolyConstraint}
    {t : Var × Option Var × TableauRow} (h : IsRow m m' e t) :
    m ≤ m' ∧ t.2.2.rhs = e.2.rhs ∧
      -- the basic variable has a nonzero coefficient, and the dictionary constant is ≥ 0
      (∃ β, t.2.2.lhs[t.1]? = some β ∧ β ≠ 0 ∧ 0 ≤ t.2.2.rhs / β) ∧
      -- keys
      (∀ w, w ∈ t.2.2.lhs → w ∈ e.2.lhs ∨ t.2.1 = some w) ∧
      -- the artificial variable, if any, is the basic variable and the next id
      (∀ a, t.2.1 = some a → t.1 = a ∧ a = m + 1 ∧ m' = m + 1) ∧
      -- without one, the basic variable is the slack variable
      (t.2.1 = none → e.1 = some t.1) ∧
      -- the row is the equation, where the artificial variable is 0
      (∀ x : Assignment, (∀ a, t.2.1 = some a → x a = 0) →
        (evalLinear t.2.2.lhs x = t.2.2.rhs ↔ evalLinear e.2.lhs x = e.2.rhs))
```

**A3. One tableau row to one dictionary row** (`tableauInDictionaryForm`).

```lean
theorem getElem?_tableauInDictionaryForm (t : Tableau) (b : Var) :
    (tableauInDictionaryForm t)[b]? = t[b]?.map (dictRow b)

theorem value_dictRow_iff {b : Var} {row : TableauRow} {β : SimplexNum}
    (hβ : row.lhs[b]? = some β) (hβ0 : β ≠ 0) (x : Assignment) :
    x b = (dictRow b row).value x ↔ evalLinear row.lhs x = row.rhs

theorem coeff_dictRow_eq_zero {b w : Var} {row : TableauRow} (h : w = b ∨ w ∉ row.lhs) :
    coeff (dictRow b row).varMapSum w = 0
```

**A4. The lists.** Three inductions on the list with the state generalised
for `mapAccumL`, three for `mapAccumLM`.

```lean
theorem stdForm_facts (n : Var) (V : List PolyConstraint)
    (hkeys : ∀ c ∈ V, ∀ w, w ∈ c.lhs → w ≤ n) :
    n ≤ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).1 ∧
    (∀ e ∈ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2,
      (∃ c ∈ V, IsStd c e) ∧ ∀ s, e.1 = some s →
        n < s ∧ s ≤ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).1) ∧
    (∀ c ∈ V, ∃ e ∈ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2,
      IsStd c e ∧ ∀ s, e.1 = some s → n < s) ∧
    (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2.Pairwise SlackCompat

theorem stdForm_extend (n : Var) (V : List PolyConstraint)
    (hkeys : ∀ c ∈ V, ∀ w, w ∈ c.lhs → w ≤ n) {y : Assignment} (hy : ∀ c ∈ V, c.Holds y) :
    ∃ x : Assignment,
      (∀ w, (∀ e ∈ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2,
          e.1 ≠ some w) → x w = y w) ∧
      (∀ e ∈ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2,
          ∀ s, e.1 = some s → 0 ≤ x s) ∧
      ∀ e ∈ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2,
        e.2.Holds x

theorem tableauRows_ok (m : Var) (eqs : List (Option Var × PolyConstraint))
    (hshape : ∀ e ∈ eqs, WellShaped e) :
    ∃ m' built, mapAccumLM runPhaseOne.systemWithArtificialVars.toTableauRow m eqs
      = .ok (m', built)

theorem tableauRows_facts {m m' : Var} {eqs : List (Option Var × PolyConstraint)}
    {built : List (Var × Option Var × TableauRow)} (hshape : ∀ e ∈ eqs, WellShaped e)
    (h : mapAccumLM runPhaseOne.systemWithArtificialVars.toTableauRow m eqs = .ok (m', built)) :
    m ≤ m' ∧
    (∀ t ∈ built, (∃ e ∈ eqs, ∃ k k', IsRow k k' e t) ∧
      ∀ a, t.2.1 = some a → m < a ∧ a ≤ m') ∧
    (∀ e ∈ eqs, ∃ t ∈ built, ∃ k k', IsRow k k' e t)

theorem tableauRows_pairwise {m m' : Var} {eqs : List (Option Var × PolyConstraint)}
    {built : List (Var × Option Var × TableauRow)} (hshape : ∀ e ∈ eqs, WellShaped e)
    (hkeys : ∀ e ∈ eqs, ∀ w, w ∈ e.2.lhs → w ≤ m) (hcompat : eqs.Pairwise SlackCompat)
    (h : mapAccumLM runPhaseOne.systemWithArtificialVars.toTableauRow m eqs = .ok (m', built)) :
    built.Pairwise RowCompat

theorem RowCompat.symm {t t' : Var × Option Var × TableauRow} (h : RowCompat t t') :
    RowCompat t' t := ⟨h.2, h.1⟩
/-- The tableau `systemWithArtificialVars` returns, as a function of the built rows. -/
abbrev tableauOf (built : List (Var × Option Var × TableauRow)) : Tableau

/-- The rows of the tableau are the built rows. Without the two hypotheses
`TreeMap.ofList` could drop a row whose key repeats. -/
theorem getElem?_tableauOf {built : List (Var × Option Var × TableauRow)}
    (hself : ∀ t ∈ built, t.1 ∈ t.2.2.lhs) (hpair : built.Pairwise RowCompat) (b : Var)
    (row : TableauRow) :
    (tableauOf built)[b]? = some row ↔ ∃ t ∈ built, t.1 = b ∧ t.2.2 = row
```

**A5. The start state.**

```lean
theorem le_maxVar {reserved : TreeSet Var} {cs : List PolyConstraint} {v : Var}
    (h : v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) :
    v ≤ (reserved ∪ collectAllVars [] cs).max?.getD 0

theorem systemInStandardForm_eq (V : List PolyConstraint) (n : Var) :
    runPhaseOne.systemInStandardForm V n
      = ((mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2,
         ((mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2.filterMap
            (fun e => e.1)).reverse)

theorem systemWithArtificialVars_eq_ok {eqs : List (Option Var × PolyConstraint)} {m : Var}
    {r : Tableau × List Var} :
    runPhaseOne.systemWithArtificialVars eqs m = .ok r ↔
      ∃ m' built, mapAccumLM runPhaseOne.systemWithArtificialVars.toTableauRow m eqs
          = .ok (m', built) ∧
        r = (tableauOf built, built.filterMap (fun t => t.2.1))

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
            slackVars

/-- The first half of `runPhaseOne` answers. -/
theorem phaseOneStart_ok (reserved : TreeSet Var) (cs : List PolyConstraint) :
    ∃ start, phaseOneStart reserved cs = .ok start

/-- **The first half of `runPhaseOne` establishes the interface.** -/
theorem phaseOneStart_spec {start : FeasibleSystem}
    (hcs : contradictingConstantConstraints cs = [])
    (h : phaseOneStart reserved cs = .ok start) : IsPhaseOneStart reserved cs start
```

In scratch these two take `(S : SimplifyFacts)` as a first argument
(`:1771`, `:1783`).

### Part B. The second half, from the interface (`Proofs/PhaseOneFinish.lean`)

**B1. The key-stripping map.** `stripRows ks d` is by `rfl` the map
`runPhaseOne` and `removeArtificialBasics` apply
(`Solver/TwoPhase.lean:204-205`, `:337-338`).

```lean
theorem getElem?_stripRows (ks : TreeSet Var) (d : Dict) (v : Var) :
    (stripRows ks d)[v]?
      = d[v]?.map (fun row => { row with varMapSum := withoutKeys row.varMapSum ks })

theorem mem_stripRows (ks : TreeSet Var) (d : Dict) (v : Var) : v ∈ stripRows ks d ↔ v ∈ d

theorem Dict.WellFormed.stripRows (hwf : d.WellFormed) (ks : TreeSet Var) :
    (Linear.Simplex.stripRows ks d).WellFormed

theorem Dict.Feasible.stripRows (hf : d.Feasible z) (ks : TreeSet Var) :
    (Linear.Simplex.stripRows ks d).Feasible z

/-- At an assignment that is 0 on the removed keys, stripping changes no
equation. -/
theorem sat_stripRows_iff (ks : TreeSet Var) (d : Dict) (x : Assignment)
    (hx : ∀ v ∈ ks, x v = 0) : (stripRows ks d).Sat x ↔ d.Sat x
```

**B2. The phase-one objective row.**

```lean
theorem mem_toList_restrictKeys_ofList {p : Var × DictValue} :
    p ∈ (restrictKeys d (TreeSet.ofList arts)).toList ↔ d[p.1]? = some p.2 ∧ p.1 ∈ arts

/-- **At every solution, the objective row is minus the sum of the artificial
variables.** It needs every artificial variable to be basic, so that no row
mentions one. -/
theorem value_createArtificialObjectiveRow (hwf : d.WellFormed) (hmem : ∀ a ∈ arts, a ∈ d)
    {x : Assignment} (hs : d.Sat x) :
    (runPhaseOne.createArtificialObjectiveRow d arts).value x
      = -((restrictKeys d (TreeSet.ofList arts)).toList.map (fun p => x p.1)).sum

theorem coeff_createArtificialObjectiveRow_eq_zero {v : Var}
    (h : ∀ (w : Var) (r : DictValue), d[w]? = some r → coeff r.varMapSum v = 0) :
    coeff (runPhaseOne.createArtificialObjectiveRow d arts).varMapSum v = 0
```

**B3. The start dictionary with its objective row.**

```lean
theorem IsPhaseOneStart.feasible_phase1System (h : IsPhaseOneStart reserved cs start) :
    (phase1System start).Feasible start.objectiveVar

theorem IsPhaseOneStart.sat_phase1System_iff (h : IsPhaseOneStart reserved cs start) (x : Assignment) :
    (phase1System start).Sat x ↔
      x start.objectiveVar
          = (runPhaseOne.createArtificialObjectiveRow start.dict start.artificialVars).value x ∧
        start.dict.Sat x

theorem IsPhaseOneStart.objective_eq (h : IsPhaseOneStart reserved cs start) {x : Assignment}
    (hs : (phase1System start).Sat x) :
    x start.objectiveVar
      = -((restrictKeys start.dict (TreeSet.ofList start.artificialVars)).toList.map
          (fun p => x p.1)).sum

theorem IsPhaseOneStart.objective_nonpos (h : IsPhaseOneStart reserved cs start) {x : Assignment}
    (hx : (phase1System start).FeasiblePoint start.objectiveVar x) : x start.objectiveVar ≤ 0

theorem IsPhaseOneStart.artificial_eq_zero (h : IsPhaseOneStart reserved cs start) {x : Assignment}
    (hx : (phase1System start).FeasiblePoint start.objectiveVar x)
    (hzero : x start.objectiveVar = 0) : ∀ a ∈ start.artificialVars, x a = 0

theorem IsPhaseOneStart.objective_eq_zero (h : IsPhaseOneStart reserved cs start) {x : Assignment}
    (hs : (phase1System start).Sat x) (hart : ∀ a ∈ start.artificialVars, x a = 0) :
    x start.objectiveVar = 0

theorem IsPhaseOneStart.exists_feasiblePoint (h : IsPhaseOneStart reserved cs start) {y : Assignment}
    (hy : NonnegSolution cs y) :
    ∃ x, (phase1System start).FeasiblePoint start.objectiveVar x ∧
      (∀ a ∈ start.artificialVars, x a = 0) ∧
      ∀ v, v ∉ start.slackVars → v ∉ start.artificialVars → v ≠ start.objectiveVar →
        x v = y v
```

**B4. The verdict.**

```lean
/-- Read off the constant of the objective row of the dictionary `simplexPivot`
returned: it is at most 0; if negative there is no solution; if 0 the fold of
`removeBasic` may start. -/
theorem IsPhaseOneStart.verdict (h : IsPhaseOneStart reserved cs start) {d₂ : Dict}
    (hrun : simplexPivot fuel start.objectiveVar (phase1System start) = .ok (some d₂)) :
    ∃ rowz, d₂[start.objectiveVar]? = some rowz ∧
      (∀ x, d₂.Sat x ↔ (phase1System start).Sat x) ∧ rowz.constant ≤ 0 ∧
      (rowz.constant < 0 → ∀ y, ¬ NonnegSolution cs y) ∧
      (rowz.constant = 0 → RemoveInv start.objectiveVar start.artificialVars d₂ d₂)

/-- Phase one cannot be unbounded. -/
theorem IsPhaseOneStart.not_unbounded (h : IsPhaseOneStart reserved cs start)
    (hrun : simplexPivot fuel start.objectiveVar (phase1System start) = .ok none) : False
```

**B5. `removeBasic` and its fold.**

```lean
theorem removeBasic_select_some {row : VarLitMapSum} {S : TreeSet Var} {e : Var}
    (h : ((withoutKeys row S).filter (fun _ coeff => coeff != 0)).minKey? = some e) :
    e ∉ S ∧ ∃ c, row[e]? = some c ∧ c ≠ 0

theorem removeBasic_select_none {row : VarLitMapSum} {S : TreeSet Var} {x : Assignment}
    (h : ((withoutKeys row S).filter (fun _ coeff => coeff != 0)).minKey? = none)
    (hx : ∀ v ∈ S, x v = 0) : evalLinear row x = 0

/-- **One step.** From a state that satisfies the invariant, `removeBasic` on
an artificial variable does not throw, keeps the invariant, leaves that
variable non-basic, and makes no artificial variable basic. -/
theorem removeBasic_step {d₀ d : Dict} {a : Var} (hz : z ∉ arts) (ha : a ∈ arts)
    (hinv : RemoveInv z arts d₀ d) :
    ∃ d', runPhaseOne.removeArtificialBasics.removeBasic (TreeSet.ofList arts) d a = .ok d' ∧
      RemoveInv z arts d₀ d' ∧ a ∉ d' ∧ ∀ b ∈ arts, b ∉ d → b ∉ d'

theorem foldlM_removeBasic {d₀ d : Dict} (hz : z ∉ arts) (hinv : RemoveInv z arts d₀ d) :
    ∃ d', arts.foldlM (runPhaseOne.removeArtificialBasics.removeBasic (TreeSet.ofList arts)) d
        = .ok d' ∧ RemoveInv z arts d₀ d' ∧ ∀ a ∈ arts, a ∉ d'
```

**B6. The returned system.**

```lean
theorem IsPhaseOneStart.represents_of_isEmpty (h : IsPhaseOneStart reserved cs start)
    (he : start.artificialVars.isEmpty = true) : start.Represents reserved cs

theorem IsPhaseOneStart.represents_of_removeInv (h : IsPhaseOneStart reserved cs start) {d₂ d₃ : Dict}
    (hsat₂ : ∀ x, d₂.Sat x ↔ (phase1System start).Sat x)
    (hinv : RemoveInv start.objectiveVar start.artificialVars d₂ d₃)
    (hnot : ∀ a ∈ start.artificialVars, a ∉ d₃) :
    FeasibleSystem.Represents
      { dict := stripRows (TreeSet.ofList start.artificialVars) d₃
        slackVars := start.slackVars
        artificialVars := start.artificialVars
        objectiveVar := start.objectiveVar } reserved cs
```

**B7. `phaseOneFinish`.**

```lean
theorem removeArtificialBasics_eq (arts : List Var) (S : TreeSet Var) (d : Dict) :
    runPhaseOne.removeArtificialBasics arts S d
      = arts.foldlM (runPhaseOne.removeArtificialBasics.removeBasic S) d >>=
          fun w => pure (stripRows S w)

theorem phaseOneFinish_of_some (hne : start.artificialVars.isEmpty = false) {d₂ : Dict}
    {rowz : DictValue}
    (hrun : simplexPivot fuel start.objectiveVar (phase1System start) = .ok (some d₂))
    (hz : d₂[start.objectiveVar]? = some rowz) :
    phaseOneFinish fuel start
      = if rowz.constant = 0 then
          runPhaseOne.removeArtificialBasics start.artificialVars
              (TreeSet.ofList start.artificialVars) d₂ >>= fun dict =>
            pure (some { dict := dict, slackVars := start.slackVars,
                         artificialVars := start.artificialVars,
                         objectiveVar := start.objectiveVar })
        else if rowz.constant < 0 then pure none
        else throw (.impossible
          "findFeasibleSolution: Objective RHS is positive after pivoting. This should be impossible. System without artificial vars (in Dict form)")

theorem phaseOneFinish_eq_some (h : IsPhaseOneStart reserved cs start) {fs : FeasibleSystem}
    (hrun : phaseOneFinish fuel start = .ok (some fs)) :
    (start.artificialVars = [] ∧ fs = start) ∨
      (start.artificialVars ≠ [] ∧ ∃ d₂ d₃,
        (∀ x, d₂.Sat x ↔ (phase1System start).Sat x) ∧
        RemoveInv start.objectiveVar start.artificialVars d₂ d₃ ∧
        (∀ a ∈ start.artificialVars, a ∉ d₃) ∧
        fs = { dict := stripRows (TreeSet.ofList start.artificialVars) d₃
               slackVars := start.slackVars
               artificialVars := start.artificialVars
               objectiveVar := start.objectiveVar })

theorem phaseOneFinish_some (h : IsPhaseOneStart reserved cs start) {fs : FeasibleSystem}
    (hrun : phaseOneFinish fuel start = .ok (some fs)) : fs.Represents reserved cs

theorem phaseOneFinish_objective_mem_iff (h : IsPhaseOneStart reserved cs start)
    {fs : FeasibleSystem} (hrun : phaseOneFinish fuel start = .ok (some fs)) :
    fs.objectiveVar ∈ fs.dict ↔ fs.artificialVars ≠ []

theorem phaseOneFinish_none (h : IsPhaseOneStart reserved cs start)
    (hrun : phaseOneFinish fuel start = .ok none) (y : Assignment) : ¬ NonnegSolution cs y

theorem phaseOneFinish_error (h : IsPhaseOneStart reserved cs start) {err : SolverError}
    (hrun : phaseOneFinish fuel start = .error err) : err = .outOfFuel
```

### Part C. The whole of phase one (`Proofs/PhaseOne.lean`)

In scratch these take the hypotheses `(S : SimplifyFacts)` and
`(A : StartFacts)`, or are named `main_*` (`:1012` to
`:1077`, `:1955`). The
deliverables have neither:

```lean
theorem runPhaseOne_some (hcs : contradictingConstantConstraints cs = []) {fs : FeasibleSystem}
    (h : runPhaseOne fuel reserved cs = .ok (some fs)) : fs.Represents reserved cs

theorem runPhaseOne_none (hcs : contradictingConstantConstraints cs = [])
    (h : runPhaseOne fuel reserved cs = .ok none) (y : Assignment) : ¬ NonnegSolution cs y

theorem runPhaseOne_error (hcs : contradictingConstantConstraints cs = []) {err : SolverError}
    (h : runPhaseOne fuel reserved cs = .error err) : err = .outOfFuel

theorem findFeasibleSolutionReserving_eq_of_nil (hcs : contradictingConstantConstraints cs = []) :
    findFeasibleSolutionReserving fuel reserved cs = runPhaseOne fuel reserved cs

theorem findFeasibleSolutionReserving_eq_of_ne_nil
    (hcs : contradictingConstantConstraints cs ≠ []) :
    findFeasibleSolutionReserving fuel reserved cs = .ok none

/-- **"Infeasible" is true.** -/
theorem findFeasibleSolutionReserving_none
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok none) (y : Assignment) :
    ¬ NonnegSolution cs y

/-- **"Feasible" comes with a represented system.** -/
theorem findFeasibleSolutionReserving_some {fs : FeasibleSystem}
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok (some fs)) :
    fs.Represents reserved cs

/-- The returned dictionary has a row for the objective variable exactly when
there are artificial variables. -/
theorem findFeasibleSolutionReserving_objective_mem_iff {fs : FeasibleSystem}
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok (some fs)) :
    fs.objectiveVar ∈ fs.dict ↔ fs.artificialVars ≠ []

/-- **The only error of phase one is running out of fuel.** -/
theorem findFeasibleSolutionReserving_error {err : SolverError}
    (h : findFeasibleSolutionReserving fuel reserved cs = .error err) : err = .outOfFuel
```

and the same four for `findFeasibleSolution fuel cs`, with `reserved := ∅`
(`findFeasibleSolution fuel = findFeasibleSolutionReserving fuel ∅` by `rfl`).

`findFeasibleSolutionReserving_error` covers every `.impossible` site on phase
one's paths, which is all nine of the table in
`docs/process/termination-spec/review-round1.md`: the three of
`toTableauRow`; "objective row missing after phase one"; "objective RHS is
positive"; `removeBasic`'s "artificial basic variable is nonzero"; the two of
`pivot`, as called by `removeBasic`; and, through `simplexPivot_error`, the
two of `pivot` and the one of `simplexPivot` inside the phase-one run. The
sites of `pivot` and `simplexPivot` are shared with phase two, which has to
exclude them on its own path with `simplexPivot_error`.

## The route

How each part goes in scratch. A different route is allowed if cleaner; say so
in the report.

**Part A.** Everything is derived from two membership-level descriptions of
the lists, never from positions.

- `stdForm_facts`: by induction on the constraints with the start state `n`
  generalised, using `mapAccumL_cons`. The hypothesis "every key is at most
  `n`" is what makes a new slack id fresh. The fourth conjunct,
  `Pairwise SlackCompat`, is proved in the same induction because it needs the
  bounds of the tail.
- `stdForm_extend`: the same induction with the assignment generalised too.
  The head's slack value is set first; the induction hypothesis is applied to
  the updated assignment, which still satisfies the tail because the tail does
  not mention the head's slack variable.
- `tableauRows_facts`, `tableauRows_pairwise`: by induction on the equations
  with `mapAccumLM_cons_eq_ok`. `RowCompat` is the fact that carries
  everything about distinct ids: a row has its own basic variable as a key, so
  `RowCompat t t'` gives `t.1 ≠ t'.1` (the keys of `TreeMap.ofList` are
  distinct, so no row is dropped), and it is literally what `WellFormed` of
  the start dictionary asks.
- `phaseOneStart_spec`: `phaseOneStart_eq_ok`, then name the pieces with
  `generalize` (`n₀`, `V`, `eqs`, `n₁`, `zp`) before using them. Without the
  `generalize` the terms are too large to read and `rw` is slow. Then one
  short bullet per field of `IsPhaseOneStart` (`:1783`).

**Part B.**

- The objective row: unfold `createArtificialObjectiveRow` once, in
  `value_createArtificialObjectiveRow` and
  `coeff_createArtificialObjectiveRow_eq_zero`, and go through
  `evalLinear_foldVarLitMap`, `sum_map_add`, `sum_map_neg`. The sum is over
  `(restrictKeys d (TreeSet.ofList arts)).toList`, as the solver computes it;
  no permutation argument is needed, because the verdict only asks whether a
  sum of non-negative terms is 0 (`sum_map_eq_zero_iff_of_nonneg`).
- The verdict is `simplexPivot_optimal` and the lemmas of B3
  (`docs/process/proof-simplex-pivot/review-scratch/Consumers.lean` is the
  same argument with the identity as a hypothesis).
- `removeBasic_step`: `unfold` once and follow its three branches. The
  nonzero-constant branch is excluded by the invariant. The erased row holds
  at every point with the artificial variables at 0, by
  `removeBasic_select_none`; that is why erasing loses no solution and gains
  none. The pivot is `pivot_feasible_of_constant_eq_zero` and
  `pivot_sat_iff_of_wellFormed`.
- `represents_of_removeInv`, field `restrict`, is the one long proof (60
  lines): from a feasible point `x` of the stripped dictionary build `x₁` by
  setting the artificial variables to 0 and the objective variable to the
  value of its unstripped row, show `x₁` solves the fold's last state, go back
  through the fold, `simplexPivot` and the insert to the start dictionary,
  apply `IsPhaseOneStart.restrict`, and return to `x` with `holds_congr` and
  `fresh`.
- `phaseOneFinish_of_some` evaluates `phaseOneFinish` once; the four theorems
  of B7 then do not unfold it in the artificial case.

**Things the scratch work ran into.**

- `runPhaseOne_eq` is `unfold runPhaseOne phaseOneStart`, `dsimp only`, then
  `cases` on the result of `systemWithArtificialVars`; each case is `rfl`.
- A lookup `(d.insert …)[v]?` with `simp` and a membership hypothesis in
  context hits core's `getElem?_pos` (the lemma-library review, finding 1).
  Use `rw [TreeMap.getElem?_insert]` and `simp only`.
- `nomatch h` inside an anonymous constructor swallows the following comma;
  write `(nomatch h)`.
- After `rw [hd, ok_bind]` on `removeArtificialBasics_eq` the next step is a
  `pure`, not an `.ok`: `rw [pure_eq, ok_bind]`.
- `decide` does not prove `(-1 : Rat)⁻¹ = -1`; use
  `Rat.inv_eq_of_mul_eq_one`.
- The pattern-matching lambdas of `systemWithArtificialVars`
  (`fun (rowVar, _, row) => (rowVar, row)`) are equal to the projection forms
  used here (`fun t => (t.1, t.2.2)`) by `rfl`; `systemWithArtificialVars_eq_ok`
  is where that is used, and nothing after it sees the pattern form.

## Rules

As on the other proof branches: Lean 4.36.0, core and `Std` only (no Mathlib
without the orchestrator's decision); no `sorry`, `axiom`, `native_decide`,
`unsafe`, `partial`; `#print axioms` of every theorem shows at most `propext`,
`Classical.choice`, `Quot.sound`; no warnings; `set_option autoImplicit false`
in every new file; a module doc per file in the style of `Proofs/Dict.lean`
and a doc comment on every definition and theorem saying what it is for;
`simp only [...]` and named lemmas, no bare `simp`; `Rat` arithmetic by
`grind` or a named `Rat.*` lemma; no unfolding of `evalLinear`, `Dict.Sat`,
`Dict.Feasible` or a `Util` stand-in outside the lemmas that are about them.
A missing general lemma goes into the library file where it belongs and is
listed in the report.

Statements may be adjusted in form but not weakened; every adjustment and its
reason goes in the report. The scratch file is in scratch style (bare `simp`,
`grind` on non-arithmetic goals, `classical`); turning it into library style
is the work.

Two uses of classical logic are expected and fine: `phaseOneStart_spec`
(field `extend`) splits on whether a variable is a slack variable, and the
standard axioms already include `Classical.choice`.

## Out of scope

Phase two (`optimizeFeasibleSystem`, `phase2ObjectiveRow`, `displayResults`);
the transforms; the assembly into `Sound`; termination. The bridge between
`NonnegSolution` and `FeasibleNonneg` (it is in the transforms plan).
`foldlM_eq_ok_forall_mem`.

Part 6 of the scratch file (`:2000` onwards) is a consumer
check, not a deliverable: from `fs.Represents reserved cs` and three facts
about a phase-two objective row taken as hypotheses, it derives that the
phase-two start dictionary is `Feasible`, that "optimal" gives a point that
satisfies `cs` and is at least as good as every `NonnegSolution`, and that
"unbounded" gives points that satisfy `cs` with arbitrarily large objective
value. The phase-two plan can start from it.

## Verification and report

Clean-directory `nix develop -c lake build` and `lake build Test`, no errors
or warnings; whole-word grep for the banned words in `Linear/`;
`#print axioms` for every new theorem in
`docs/process/proof-phase-one/axioms.out`; a statements check in the manner of
`docs/process/proof-simplex-pivot/impl-check/Statements.lean`.

Report (`docs/process/proof-phase-one/report.md`): every definition and
theorem with its final statement; deviations; lemmas added to the library;
what was hard; build results. No git writes.

## What is proved in scratch

Everything above. `scratch/All.lean` is assembled from `Part0.lean` and
`Part1.lean.in` to `Part6.lean.in` by `scratch/assemble.py` (scratch files
cannot import one another):

    python3 docs/process/proof-phase-one/scratch/assemble.py
    nix develop -c lake env lean docs/process/proof-phase-one/scratch/All.lean

It compiles in about two seconds with no errors and no warnings, and prints
five `#print axioms` lines, all `[propext, Classical.choice, Quot.sound]`:
`main_none`, `main_some`, `main_error` (the three main theorems from
`SimplifyFacts` alone), `FeasibleSystem.Represents.exists_nonnegSolution` and
`runPhaseOne_eq`.

Not proved in scratch: the four corollaries for `findFeasibleSolution` (each
is its `Reserving` theorem at `∅`), and `holds_congr` in the transforms plan's
form (the scratch has it with implicit arguments as
`PolyConstraint.holds_congr`).

---

# Revision 2: changes agreed in plan review round 1

Every point of `plan-review-round1.md` is accepted as proposed; its exact
statements are deliverables. **Where this section and the text above differ,
this section wins.**

1. **Base (review points 1, 6.3).** The branch is on `proof/simplify-system`.
   "What is assumed" is "what is used from `Proofs/SimplifySystem.lean`": the
   three theorems match the assumed forms exactly, and the scratch hypothesis
   `S : SimplifyFacts` is `simplifyFacts` of `review-scratch/Review.lean.in`.
   No main theorem keeps a `SimplifyFacts` or `StartFacts` hypothesis.
2. **Definitions (point 2).** The field `objective_not_key` is renamed
   `coeff_objective_eq_zero` in `FeasibleSystem.Represents` and in
   `IsPhaseOneStart`. The module doc of `PhaseOneDefs.lean` says
   `phaseOneStart`, `phaseOneFinish`, `IsPhaseOneStart` and the helper
   definitions are for the proofs of the phase-one files only; each of their
   doc comments ends "For the proofs of the phase-one files only."
3. **The error theorem (point 3c, must).** `phaseOneFinish_error` also
   concludes `simplexPivot fuel start.objectiveVar (phase1System start) = .error .outOfFuel`.
   Part C adds `exists_dict_findFeasibleSolutionReserving_ok` as stated in the
   review; the paragraph on the nine sites names it as the form the
   termination branch uses.
4. **Staging (point 4).** Seven commits, as the review's table: (1) Part 0;
   (2) `PhaseOneDefs.lean`; (3) B first half; (4) B second half, both in
   `PhaseOneFinish.lean`; (5) A one element, in a new `PhaseOneRows.lean`;
   (6) A lists and start state, in `PhaseOneStart.lean`; (7) C and the checks,
   in `PhaseOne.lean`. Commits 3 and 4 run beside 5 and 6 after 2. The
   `objective_mem_iff` theorems are kept (cheap, on record).
5. **Shared files (point 5).** This branch does not edit `LinearExpr.lean`:
   no `holds_congr` here; use `SpecSanity.holds_congr c x y h`. In
   `MapLemmas.lean` it adds only `mem_ofList_iff`, in the section "`keysSet`
   and `unions`" directly before `mem_keysSet`, with no new "Contents" bullet.
   `max?_getD_bounds` and `pairwise_forall_mem` go in `PhaseOneStart.lean`.
   `le_maxVar` stays in `PhaseOneStart.lean`. `Linear.lean` gets five import
   lines. `Dict.lean`, `Feasible.lean`, `ExceptLemmas.lean`: one "Contents"
   bullet per new section or lemma group.
6. **Plan text (point 6).** `phaseOneStart_eq_ok` is cut off in the plan: the
   full statement is `scratch/All.lean:1722-1749`. `RowCompat.symm` has no
   proof term in a statement; `tableauOf` is defined once. The helpers
   `IsPhaseOneStart.artRow_coeff_objective` and `IsPhaseOneStart.sum_nonneg`
   belong to B3.
7. **`foldlM_eq_ok_of_forall_mem` (point 7)** uses the section's universe
   variables, not `{ε α β : Type}`.
8. **Phase two and the assembly (points 3a, 3b)** are not this branch, but
   their proofs exist in `review-scratch/Review.lean.in` (R2 to R4): the
   phase-two plan starts from there.

In every case of doubt about a statement, `scratch/All.lean` is the source,
not the plan text (which was generated from it and has the one truncation
noted above).
