# Evidence for the termination spec review, round 1

| File | About | Needs |
| --- | --- | --- |
| `Facts.lean` | `Correct`, `Terminates`, `FuelMonotone` as definitions: what they imply and what they reject | this worktree |
| `Port.lean` | the real port: it satisfies `FuelMonotone`; "never an impossible state" follows from `Terminates`; evaluations | the port |
| `Compose.lean` | the two together: what is left to prove for a sound total solver | both, as modules |
| `PortFuzz.lean` | random problems through the port, counting answers, `outOfFuel` and `impossible` | the port |
| `portfuzz-results.txt` | output of `PortFuzz.lean` | |

Every Lean file compiles with no errors, no warnings, no `sorry`, and its
theorems use only the standard axioms.

## Building

`Facts.lean`, from the root of the `lean-spec-review` worktree:

```sh
nix develop -c lake env lean docs/process/termination-spec/scratch/Facts.lean
```

`Port.lean` and `PortFuzz.lean` import the port, which is on `port/two-phase`
(I used commit cb16cfc). From the root of a worktree of that branch, after
`nix develop -c lake build`:

```sh
nix develop -c lake env lean <path>/Port.lean
nix develop -c lake env lean --run <path>/PortFuzz.lean <seed> <count> <fuel> [<maxVars> <maxConstraints>]
```

`Port.lean` carries its own copies of `Terminates` and `FuelMonotone`, because
`SpecTermination.lean` is not on that branch yet. I checked the copies against
the real definitions with `rfl`.

`Compose.lean` needs a project that has the port and `SpecTermination.lean`,
with `Facts.lean` and `Port.lean` built as modules `Scratch.Facts` and
`Scratch.Port`:

```sh
mkdir Scratch && cp <path>/Facts.lean <path>/Port.lean Scratch/
printf '\n[[lean_lib]]\nname = "Scratch"\n' >> lakefile.toml
nix develop -c lake build Scratch.Facts Scratch.Port
nix develop -c lake env lean <path>/Compose.lean
```

I did not build anything inside the `lean-two-phase` worktree. I copied its
`Linear/` directory at cb16cfc, together with this worktree's
`SpecTermination.lean`, into a throwaway project and built there.
