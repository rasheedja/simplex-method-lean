# Stage notes: implementing the termination branch

One paragraph per stage of the plan ("commit" in the plan). The implementer
makes no git writes, so each stage is a state of the working tree, not a
commit. `impl-stages/` holds what is needed to cut the four commits apart
afterwards: a patch for stage 1, and a copy of the new files and of
`Linear.lean` as they stood at the end of stages 2 and 3. The working tree is
stage 4.

## Stage 1: the four general lemmas

`Proofs/MapLemmas.lean` gains the section `RatMulSign` under a new heading
"Signs of a product on `Rat`", between `end RatOrder` and the `signum`
heading, with `not_mul_pos_of_pos_of_neg` (the one-line proof from
`Rat.mul_pos_iff_of_pos_left`, Revision 2 item 6) and
`neg_of_mul_pos_of_nonpos`. `Proofs/LinearExpr.lean` gains the section
`PositiveTerm` directly after `evalLinear_nonpos`, with
`exists_mul_pos_of_evalLinear_pos`, and the section `LeastKey` directly after
`minKey?_filter_eq_none`, with `le_of_minKey?_filter_eq_some`. The four
statements are the plan's, unchanged. The two sections of `LinearExpr.lean`
have no heading of their own: they sit inside the existing headed parts ("The
coefficientwise lemmas", "Folds and tests over the entries of an expression"),
which already describe them. The contents lists in the two file headers are
not edited, as the plan says. `nix develop -c lake build` (58 jobs) and
`nix develop -c lake build Test` (18 jobs) succeed with no warning. As the
plan expects, `scratch/Bland.lean` no longer compiles against the library
from here on; it is not edited.

## Stage 2: `Proofs/Bland.lean`, first half

New file `Linear/Simplex/Proofs/Bland.lean` (336 lines), importing
`Linear.Simplex.Proofs.SimplexPivot` only, with the sections "The direction of
a ray, and Bland's identity" (`Dict.direction` and its five lemmas, ending
with `Dict.coeff_eq_evalLinear_direction` and
`Dict.exists_mul_direction_pos`) and "One pivoting iteration of the loop"
(`le_of_coeff_pos_of_minKey?_filter_eq_some` at the top, then `PivotStep` and
its twelve lemmas). Definitions and statements are the scratch's, unchanged;
the proofs are the scratch's. `Dict.direction` is marked "For the proofs of
this file only.", `PivotStep` "For the proofs of `Proofs/Bland.lean` and
`Proofs/SimplexPivotTermination.lean` only.", and the module doc has both
bullets. The module doc at this stage describes the first half only; stage 3
rewrites it for the whole file. `Linear.lean` gains
`import Linear.Simplex.Proofs.Bland` after its last import. Both builds
succeed with no warning (60 and 18 jobs). A copy of the two files as they
stand is in `impl-stages/stage2/`.

## Stage 3: `Proofs/Bland.lean`, second half

`Proofs/Bland.lean` gains the sections "Runs" (`IsRun`, the three invariants
along a run, the two "stays until" lemmas, `IsRun.shift`, `exists_max_lt`) and
"No basis occurs twice in a run" (`IsRun.basis_ne`, `IsRun.basis_ne_of_lt`),
and its module doc is rewritten for the whole file: title "Bland's rule: the
pivoting loop visits no basis twice", the two results quoted, the definitions
with their marks, the argument in five steps in this solver's conventions,
three points about this solver, how the proofs are organised, what is not
here, conventions. `IsRun` is marked "For the proofs of `Proofs/Bland.lean`
and `Proofs/SimplexPivotTermination.lean` only." Definitions, statements and
proofs are the scratch's; `IsRun.basis_ne` keeps its comments, which are the
steps of the argument. The file is 721 lines, more than the plan's estimate
of 580: about 210 of them are the module doc. `Linear.lean` is unchanged from
stage 2. Both builds succeed with no warning (60 and 18 jobs). A copy of the
two files is in `impl-stages/stage3/`.

## Stage 4: `Proofs/SimplexPivotTermination.lean`

New file `Linear/Simplex/Proofs/SimplexPivotTermination.lean` (370 lines),
importing `Linear.Simplex.Proofs.Bland` only, with the sections "The bases of
a run are subsets of a fixed finite set" (`Dict.VarsBelow`, `basisCode`, the
counting lemmas, ending with `IsRun.length_lt`) and "`simplexPivot`
terminates" (`seqCons`, `pivot_ne_outOfFuel`, `exists_isRun_of_outOfFuel`,
`simplexPivot_terminates_of_varsBelow`, `simplexPivot_terminates`).
Definitions, statements and proofs are the scratch's. `basisCode` has the
corrected doc comment of Revision 2 item 2; `basisCode` and `seqCons` are
marked "For the proofs of this file only."; `Dict.VarsBelow` is listed in the
module doc under "The definitions a reader has to trust"; the doc comment of
`simplexPivot_terminates_of_varsBelow` says `2 ^ N` is a bound for the proof
and not a cost. `Linear.lean` gains
`import Linear.Simplex.Proofs.SimplexPivotTermination` after the line of
stage 2. Both builds succeed with no warning (62 and 18 jobs). The working
tree is this stage.

## After stage 4: two sentences of the module docs, and the final checks

Two sentences were tightened after the stage 4 build, with no change to any
declaration: in the module doc of `Proofs/Bland.lean`, "`PivotStep.mem_iff`
and its four consequences" became "`PivotStep.mem_iff`, and four lemmas that
say on which side of it `e` and `l` are basic" (two of the four do not follow
from `mem_iff`); the same sentence was changed in the copies under
`impl-stages/`. In `Proofs/SimplexPivotTermination.lean`, "It is, word for
word, the hypothesis" became "It is the hypothesis" (the statement has
binders where the hypothesis has arrows). The final checks were run after
these edits, from a clean build directory; `report.md` has the results.
