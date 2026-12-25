# The bare-metal claim (M8)

What a build for a chip promises of its image, as `link/specs/Loading.antt` and `refinement/linux/specs/Executable.antt` do for x86-64 Linux. This library is **trusted**: it is the statement, and it is kept small enough to review by reading.

| Module | Says |
|---|---|
| `Chip` | `Chip`, a chip at the level of its instructions as WS3's model gives it: its states, those out of reset with a given flash, one step of the core with the reads and writes of devices that it made, and the program counter. `RunsTo`: from reset to a state, with these accesses, never past the safe-state hook |
| `Claim` | `IsCompiledForChip chip program main claim file hook`: the ELF file's loaded segments read (as [`../loading`](../loading/README.md) reads them) and are apart, and with flash holding them, every point of every run from reset is a point of a run of the program's MIR with the same device accesses in the same order (`IsExplained`), and MIR has returned from `main` or panicked if the core is at the hook. `keeps` says the same of `main`'s claim (`KeepsClaim`): the accesses are those of a trace that it allows, and of one that it allows to end once the core is at the hook |
| `Handlers` | The same for a program with interrupt handlers: `IsCompiledForCore` and `IsExplainedOnCore`, over runs of MIR's core with handlers (`RattleInterrupts.Core`) in place of its machine's. [`../interrupted`](../interrupted/README.md) proves its `explained`, from premises about the program and its image |

What it doesn't say yet: that a run of the chip that never gets to the hook is an endless run of MIR, and so that a program that MIR proves to terminate gets to the hook. That needs the composition's termination argument, and comes with it.

There is no overflow status: the image has no `overflow` routine, so the proof can't end a run for lack of stack. It gets the room from the stack bound, which the build checks with `RattleBaremetalStack.Frames.fits` against the chip map's stack region.

```
antt check src
```
