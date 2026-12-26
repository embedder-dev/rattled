# The chip's runs explained by MIR's, on the STM32H563

Every state of every run of the chip from reset, up to the hook, is a point of a run of the program's MIR with the same device accesses in the same order, and MIR has ended if the core is at the hook. That is the `explained` field of the bare-metal claim's `IsCompiledForChip` ([`claim/`](../claim/README.md)), for `chip rev` of [`model/source/chip/thumb`](../../model/source/chip/thumb/README.md) and a flash that holds the image. It is an AnTT library, `RattleBaremetalChip`.

| Theorem | Says |
|---|---|
| `Chip.chip-explained` | Every run of the chip that `RunsTo` a state `now` with accesses `made` is explained: `∥ IsExplained program main made (eqb pc hook) ∥₁`, given the whole-thread simulation of `main` from each of its entries (`wholeOf`) |
| `Chip.explained-in-room` | The same, with the simulation built from the core's functions implemented within their frames (`ImplementsWithin`, as `thumb/src/Core.antt` gives it) and room for `main`'s need below the start code's stack top |

Both rest only on `Prim.Axiom.lem`:

```sh
export ANTT_CACHE_DIR=$(mktemp -d)
antt check src
antt-core --allow-native-ext nat,char,string --show RattleBaremetalChip.Chip.explained-in-room $ANTT_CACHE_DIR
```

## How a run is followed

A run of the chip can go on forever, so the proof is an invariant of the run so far, kept by each step (`Run`: `Kept`, `runs-keep`, by induction on `RunsTo`). The invariant (`Follow.Inv`) says which of four phases the run is in, and each phase explains the state:

| Phase | Where | What holds |
|---|---|---|
| `Booting` | `Boot` | the start code is under way out of a reset state `s0`, with no access so far and the core in the code; every run from here gets to `main`'s entry (h5's `boot`, lifted by `InCode.lift-code`) |
| `Code` | `Follow` | MIR's run so far (`Track`) beside a point of the simulation whose core is the chip's, from which the simulation `Reaches` its next point (`GoalFrom`) |
| `InRoutine` | `Routine` | the core is in `device_read` or `device_write`, MIR is at the call, and every run gets back to the link with the one access that MIR's two steps (`calls_platform`, then `performs`) make |
| `Ending` | `End`, `Boot` | MIR has returned or panicked and halted, and every run gets to the hook with no access |

The step from one phase to the next:

- **Reset.** The core starts at the start code's first op (h5's `reset-pc`) with the code in the chip's bytes (`reset-agrees`). At `main`'s entry (`Entered`), MIR's first step calls `main` (`calls-main`), and the simulation starts at `start c` (`is-entry`, `is-valid`): `enter-main`. Each run of `main` has its own start, so the simulation is indexed by the entry (`Entry`: the reset state and the core at `main`).
- **Code.** At a point of the simulation, MIR settles (`Settle.settle`): it makes its own steps, which the chip's state doesn't see, until it is at an instruction, a routine's call, `main`'s end or a panic. At an instruction, each step of the chip is the processor's (`CodeStep.code-step`, from the chip's `as_processor`), and the simulation moves on. At an atomic access it is the processor's too, with rights to the access's own bytes only (`CodeStep.atomic-step`), and MIR's machine makes the same operation in that step (`Mirror.mirror-atomic`): the one thread has seen every message, and the latest message at each location is what memory holds (`IsAlone`), so a load reads memory, by the optimizer's one-thread theorem (`passes/atomics/theory`). A fault is ruled out by the program's verdict (`never_faults`).
- **Routines.** At a routine's call (`IsCall`), the routine is `device_read` or `device_write` (`only_devices`). The chip runs it (h5's `read-runs`, `write-runs` through `Convention`), and MIR's two steps make the same access with the answer that the device gave, which the device model allows (`ChipThumb.Model.allowed`, from the run so far). Back at the link, `IsReturn` holds, so the simulation goes on from the call's continuation.
- **End.** At `main`'s exit (`IsExit`), MIR's thread returns and halts (`mir-returns`); the core is at the start code's `at 19` with `sp` back at the stack's top (`HasReturned`, the link that `Entered` put on the stack), and the start code calls `mask_interrupts` and then the hook (h5's `returns`). At a panic, MIR aborts (`mir-panics`), and the panic routine at `at 25` gets to the same call of the hook (`panicked`).
- **The hook.** The chip-level claim follows a run until the core first gets to the hook. The processor fetches nothing from outside the image's code, so in the start code and in the program's code the core is in the code (`InCode`, `Follow.may-in-code`), and the hook is outside it (`hook_off_code`). In a routine the core is in that routine's code. So only `Ending` gets to the hook, and there MIR has ended.

## The premises

| Premise | What | From |
|---|---|---|
| `Bare`, `Layout`, `Laid`, `Placed`, `Fits`, `Grants`, `InMemory`, `CodeInFlash`, `Flashed` | the image's layout: a little-endian target, no cache of tables and no instances; each static of MIR's first memory where the image has it, with the bytes that the start code leaves there; the stack, `.data` and `.bss` in SRAM; the image's bytes and code, with the three bytes after each byte of code, in flash and flashed; the reset vector at the start code; the start code's settings | the linker step |
| `Finish` | the panic routine at the start code's `at 25`, the link to `at 19` a word and even, the start code's hook the claim's, and `mask_interrupts` where the start code calls it, with room for the call from the stack's top | the linker step |
| `Rules` | MIR's program is the image's, with no instances (`plain_program`, from h5's `program-plain`); MIR's run starts (`mir-starts`); MIR never faults; the hook is outside the code and no routine's entry; no `overflow` routine, and no run of MIR asks for a pointer by its address (`no_finding`) | the linker step, h5's `Start`, and the program's verdict (`never_faults`) |
| `Devices` | the program's `device_read` and `device_write` rows are the chip model's (`chip_calls`); the image has no routines but those two, with their code (`read_insts`, `write_insts`) in the image's code apart from the stack; each call's arguments are integers that fit a word, with an address that isn't memory and a size of 1, 2 or 4 | the linker step and the program's verdict |
| `PanicRoom` | whenever a run of the chip gets to the panic routine, the 8 bytes below `sp` are the stack's, for that routine's call of `mask_interrupts` | the stack check, not derived here |
| `each`, `room` | every function implemented within its frame, and `stack.start + need main ≤ stack_top` | the shared core over the Thumb processor (`thumb/src/Core.antt`), and the stack check (`stack/src/Bound.antt`) |

Not covered: an interrupt handler, which would be a second thread of MIR's machine (`IsAlone` says there is one; [`interrupted`](../interrupted/README.md) has the theorem with handlers), `mask_interrupts`, `restore_interrupts` and `report` in the image (`only_devices` rules them out; the first two are proved on the chip in h5's `Interrupts`), programs with generic instances (`Laid`), and that a program without the statics that its code never reaches runs as the whole program does.

| Module | Has |
|---|---|
| `Alone`, `Atomics`, `Mirror`, `Devices`, `Keeps`, `Valid`, `Frame`, `InChip` | MIR's machine beside the simulation (`Mirrors`): MIR's memory steps and atomic operations as the core's, the device rows as the model's, and the memory facts that the simulation keeps |
| `Settle` | MIR's own steps from a point of the simulation, to where it stops by itself (`Stop`) |
| `CodeStep` | one instruction of the program's code on the chip, an atomic access's included |
| `Run` | the invariant of every run (`Kept`, `runs-keep`) |
| `Follow` | the `Code` phase, `Phases`, and `explained` from them |
| `InCode` | `lift-code`: h5's `lift`, with the core in the code at every point before the goal |
| `Routine` | the `InRoutine` phase: `device_read` and `device_write` beside MIR |
| `End` | MIR's end (`mir-returns`, `mir-panics`) and the `Ending` phase |
| `Boot` | the `Booting` phase, `main`'s entry, and the start code's end on the chip (`end-done`, `end-panic`) |
| `Chip` | the phases put together |

The chip model has to be staged first, as [`model/source/chip/README.md`](../../model/source/chip/README.md) says.
