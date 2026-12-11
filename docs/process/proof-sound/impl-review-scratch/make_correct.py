"""Implementation review, point 5. Writes impl-review-scratch/Correct.lean: the `proof/bland`
scratch `Bland.lean`, verbatim except for its import line (`import Linear`, the whole library at
the reviewed commit, in place of `import Linear.Simplex.Proofs.SimplexPivot`), followed by the
composition with the library's `solve_correct_of_simplexPivot`. Run from the lean-sound
worktree root. The reviewer does not vouch for `Bland.lean`; another reviewer is checking it."""
import hashlib
SRC = ("/Users/junaid/Documents/personal/git/simplex-worktrees/lean-bland/"
       "docs/process/proof-bland/scratch/Bland.lean")
s = open(SRC).read()
digest = hashlib.sha256(s.encode()).hexdigest()
old = "import Linear.Simplex.Proofs.SimplexPivot\n"
assert s.startswith(old)
s = "import Lean\nimport Linear\n" + s[len(old):]
tail = '''

/-! # The composition (reviewer, proof/sound implementation review, point 5) -/

namespace Linear.Simplex

/-- The solver answers every problem with some fuel. -/
theorem solve_terminates : Terminates solve :=
  terminates_of_simplexPivot simplexPivot_terminates

/-- **Total correctness**: every answer is true, every problem gets an answer with some fuel,
and more fuel never changes an answer. -/
theorem solve_correct : Correct solve :=
  solve_correct_of_simplexPivot simplexPivot_terminates

/-- The end result `SpecTermination.lean` names: `Sound` of a total solver, here the one that
tries fuel 1, 2, 4, ... -/
theorem sound_totalSolver :
    Sound (SpecTerminationSanity.totalByDoubling solve solve_correct.terminates
      solve_correct.monotone).toSolver :=
  SpecTerminationSanity.sound_totalByDoubling solve_correct

end Linear.Simplex

#check (Linear.Simplex.solve_correct : Linear.Simplex.Correct Linear.Simplex.solve)
#print axioms Linear.Simplex.solve_terminates
#print axioms Linear.Simplex.solve_correct
#print axioms Linear.Simplex.sound_totalSolver

open Lean Elab Command in
/-- Every constant of `Linear`, or of this file, that the statement of `c` is written with and
that is not from the spec files, the types, the solver or `Util`. -/
elab "#review_statement_extras " id:ident : command => do
  let env ← getEnv
  let root ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let some rci := env.find? root | throwError "unknown"
  let mut visited : NameSet := {}
  let mut stack := rci.type.getUsedConstants
  let mut extras : Array String := #[]
  let trusted := [`Linear.Simplex.Spec, `Linear.Simplex.SpecTermination, `Linear.Simplex.Types,
    `Linear.Simplex.Solver.TwoPhase, `Linear.Simplex.Util]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some ci := env.find? n | continue
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `«this file»
    if (m.getRoot == `Linear || m == `«this file») && !trusted.contains m then
      extras := extras.push s!"{m}: {n}"
    let v := match ci with
      | .defnInfo d => d.value.getUsedConstants
      | .opaqueInfo d => d.value.getUsedConstants
      | .inductInfo d => d.ctors.toArray
      | _ => #[]
    for u in ci.type.getUsedConstants ++ v do
      stack := stack.push u
  logInfo s!"statement of {root}: constants outside the spec, types, solver and Util: {extras}"

#review_statement_extras Linear.Simplex.solve_correct
#review_statement_extras Linear.Simplex.solve_terminates
'''
open("docs/process/proof-sound/impl-review-scratch/Correct.lean", "w").write(s + tail)
print("Bland.lean sha256:", digest[:16], "lines:", s.count("\n"))
