# The bare-metal claim and the stack bound

What a build for the STM32H5 promises of its image, how the stack is bounded, and what each part of the backend owes the proof. Paths are relative to `rattle/compiler/backend/refinement/baremetal/`.

## The statement (trusted)

`claim/` states `IsCompiledForChip chip program main claim file hook`, for a `Chip` as the chip model gives it:

- the chip's states, those it may be in out of reset with a given flash (`Resets`), and one step of the core with the reads and writes of devices that it made (`Step`);
- the ELF file, read as `loading/` reads it: its `PT_LOAD` segments read and are apart, and flash holds each one's file bytes at its physical address;
- the safe-state hook's address, where the start code goes once `main` returns or panics.

It says that every point of every run of the chip from reset, up to the hook, is a point of a run of the program's MIR with the same device accesses in the same order (`device_view` of MIR's trace, as the semantics' rows define it), and that MIR has returned or panicked when the core gets to the hook. `keeps` says the same of `main`'s claim. Every run counts, not only fair ones: there is one core, no interrupts, and a device always answers. `claim/src/Handlers.antt` states the same for a program with interrupt handlers, over the chip with exceptions and MIR's core with handlers.

Compared with x86-64 Linux (`refinement/linux/specs/Executable.antt`), there is no kernel, no ledger of memory and threads, no signals and no overflow status: the image has no `overflow` routine, and the stack is bounded statically (below). What happens after the hook is outside the claim, as [the semantics' design note](../../rattle/logic/baremetal/DESIGN.md) says.

Not stated yet: that a run that never gets to the hook is an endless run of MIR, so that a program that MIR proves to terminate gets to the hook. It comes with the composition's termination argument.

## The stack bound (proved)

`stack/` has the interface that the shared core and the claim agreed on:

- The core reports `Frames`: for each function, `frame`, the most bytes its own code uses below the `frame_top` it was entered with, over its whole body and whichever way it was entered (a thunk's bytes count in the callee's), and `calls`, every function it may call directly, plus every function whose address the program takes if it calls through a function pointer. Routines are not in it: their stubs use no stack below their `frame_top`. Bare metal has no deferred storage, so each `frame` is a constant.
- The core proves `CoreImplements (cm p listing abi) setting frames`: for any `need` that covers the frames (`frame f + need g ≤ need f` for each callee `g`), every function is `ImplementsWithin need`. That is `Implements` with `HasRoom` on entry, `stack.start + need f ≤ frame_top`, and with every call going to a listed callee with room for it. The stack grows down on both Thumb and x86-64.
- `need`, computed along a rank that puts each callee first, covers the frames and is the least amount that does, so every such rank gives the same amounts. The compiler runs `fits`: the rank is one (no recursion) and `need main` fits in the chip map's stack region. That number is the stack bound that the verdict states and the linker reserves.

The stack-bound theorem joins these (`stack/src/Bound.antt`, and `thumb/src/Bound.antt` on the Cortex-M33). `thumb-stack-bound-region` takes what the generator gives for the program (`IsCore`), the plug-in `thumb`, and `fits frames rank functions main setting.stack.size ≡ true` with every caller listed. Then a call of `main` entered at the top of the stack region, as the start code enters it, runs on the Thumb processor as a whole thread (`WholeSimulation`, until `main` returns), and each point of it lies inside a call that was entered with room for what its callee needs (`SimulationInRoom`), so the callee's own frame lies above the stack's start (`room-for-frame`).

### Calls through function pointers

A function pointer is the address of the function's code, with the Thumb bit clear. The plug-in's `call_register` sets that bit. In the image, a function has two ways in, at the same address: way 0 is a direct call, and way 1 is a call through a pointer. An image has way 1 only for the functions that some listing makes a pointer to (`pointed_in`), so a pointer that a call goes through always holds one of those. The driver puts all of them in the `calls` of each function that calls through a pointer, and the refinement asks for exactly that (`ListsPointers`).

This is safe but coarse, since it ignores the pointer's type. A function whose address is taken, and which reaches a call through a pointer itself, counts as recursive, and the stack check refuses the program. These are refused too: a pointer to a generic function, a static that holds a function's address, and a call of a `dyn` method.

## What is proved so far

| Step | Where | State |
|---|---|---|
| `need` covers the frames, and is the least that does; `fits` is sound | `stack/src/Frames.antt` | proved, with tests |
| Functions within their frames compose into a whole-thread simulation | `stack/src/Compose.antt` | proved |
| The stack-bound theorem: `fits` passed, so `main`'s whole thread runs within the stack region | `stack/src/Bound.antt` | proved |
| The core's proof over the Core Machine holds over the instruction set's processor (from `Isa.simulates`) | `compose/src/Lift.antt` | proved |
| Both on the Cortex-M33: `CoreImplements` and the stack bound over the Thumb processor, from `IsCore` | `thumb/src/Core.antt`, `thumb/src/Bound.antt` | proved |
| The chip (`Chip`): the STM32H5 with the Thumb core, the processor's view of it both ways (`as_processor`, `progress`), and that it is plain out of reset and stays so until a write to RCC, PWR or FLASH | `../model/source/chip/thumb/` | proved, with a step computed out of reset |
| The chip model's premise: the devices answer only as the device model `drifting (h5 rev)` allows, and refuse only what it faults on (`tracked`, `allowed`, `refused`) | `../model/source/chip/thumb/src/Model.antt` | proved |
| `main`'s entry as MIR's start: from the start code's `Entered` on the chip, the simulation's state at `main`'s first instruction meets `IsEntry` for MIR's call of `main` and `IsValid`, MIR's run `Starts` with one thread whose first step is that call, and the plain rights there cover only flash and SRAM (`InMemory`), so `progress` applies. MIR's memory there is its first one, with each static's bytes as the start code left them. For a program with no generic instances, given the layout as `Laid` | `h5/src/Start.antt` | proved; `Laid` is for the linker step to give |
| The start code on the chip: out of reset, every chip run gets to `main`'s entry with no device access (`boots`), and from `main`'s return or the panic routine to the hook (`returns`, `panicked`); the `-plain` versions keep the chip plain, so it has each of the processor's steps | `h5/src/Boot.antt`, `Lift.antt` | proved
| The runtime's routines on the chip: from its call, every chip run of `device_read` or `device_write` makes exactly its call's one access, and of `mask_interrupts` or `restore_interrupts` none, writes only its answer's word and gets back to the link (`read-runs`, `write-runs`, `mask-runs-chip`, `restore-runs-chip`); each call's `IsStart` gives the frame that its run asks for, and its return is the core convention's `HasReturned` with an `i32` answer and `MayBecome` (`read-call`, `read-goal` and the others) | `h5/src/Device.antt`, `Interrupts.antt`, `Convention.antt` | proved |
| The chip with exceptions (`xchip`): entry and return on the Cortex-M33 and the NVIC's registers, that a run with neither is a run of `chip`, and that the device model `xmodel` (the H5's joined with the semantics' NVIC machine) allows its accesses | `../model/source/chip/thumb/src/Exceptions.antt`, `Nvic.antt` | proved, with an entry and return and NVIC writes computed; PRIMASK masks lines |
| The compiler's stack check: when it passes, `fits … ≡ true` for the frames and calls it was given, with every callee listed | `codegen/core/program` (`stack_bound`) | proved, with tests; not yet run by `rattle build` |
| The driver: each function compiled, with the stack check run over the frames and calls that `IsCompiled` reports, and generic functions and functions whose result is neither `()` nor has a home refused | `codegen/core/program` (`compile_program`) | proved; run by `rattle_baremetal_binary` |
| `IsCore` for a whole program (`is_core`), from the driver's results and where the image puts each listing (`Lays`) | `codegen/core/program/proofs/Core.antt` | proved; `Lays` is for the layout step to give |
| Laying the listings out as Thumb-2, one function after another: each op's expansion at its address (`ProgramLands`), with its labels, callees and routines at theirs | `codegen/core/program/thumb` (`emit_program`, `lay_program`) | proved, with tests |
| `Lays` for the laid-out program, from `ProgramLands` and what the image holds (`IsLoaded`, `EntersOnly`) | `codegen/core/program/thumb/proofs/Image.antt` (`lays`) | proved; the image that meets `IsLoaded` is for the linker step to build |
| `.text`: the start code first, then the functions from where it ends (`lay_text`) | `codegen/core/program/thumb` (`text`) | proved, with tests; not yet run by `rattle build` |
| The whole build, MIR to ELF and HEX: the driver and stack check, `.text` laid out until the start code's addresses settle, the vector table, the chip's layout, and symbols and DWARF for each function | `link/baremetal/program` (`build`), and `rattle_baremetal_binary`, which runs it on a proved program's verdict MIR and writes the stack bound in `NAME.verdict.chip` | tested, joining the proved parts, with an example built from its verdict; generics once the specializer gives them instances, and structs and enums with each function's layouts |
| The whole thread on the chip, from reset: every chip run, up to the hook, is explained by a MIR run with the same device accesses, and MIR has ended at the hook (`IsCompiledForChip`'s `explained`) | `chip/` (`explained-in-room`) | proved, from the premises below |
| The same with interrupt handlers, on `xchip`: every run, whichever lines the devices raise and whenever their handlers start, is explained by a run of MIR's core with handlers (`IsExplainedOnCore`) | `interrupted/` (`explained`) | proved, from premises about the program and its image (`Facts`), which nothing gives for a real image yet |
| `keeps`: `main`'s claim holds of the accesses | `chip/`, from the program's verdict | next |
| The verdict and the image in one theorem: a program's own claim for the STM32H5 (`VerifiedOnTheH5`), which its verdict checks for the MIR that it writes, holds of every HEX file that is an image of that MIR (`IsImageFor`) | `flashed/`, `--chip-theorem` | proved; the program proves what its claim has to say of the chip |
| `NAME.hex` is such an image, about the bytes of the verdict's files and of the HEX file | `link/baremetal/image` (`Exits`), a tool with its own verdict | proved; that the build ran it on the files that the verdict wrote is trusted |
| Termination: a run that MIR ends gets to the hook | `compose/`, then `claim/` | after that |

## The composition (`chip/`)

`chip/` follows every run of the chip from reset with an invariant that each step keeps: the start code under way, the program's code beside the whole-thread simulation, a device routine beside MIR's two steps for it, or MIR ended and the start code on its way to the hook. [`chip/README.md`](../../rattle/compiler/backend/refinement/baremetal/chip/README.md) has the phases. `explained-in-room` takes these as its premises:

| From | What |
|---|---|
| The shared core and the plug-in | every function `ImplementsWithin` its frame over the Thumb processor (`thumb/src/Core.antt`, from `IsCore`) |
| The stack bound | room for `need main` below the start code's stack top (from `fits` and the layout) |
| The Thumb processor | used inside: each step of the chip at an instruction with plain rights over memory is the processor's |
| The start code and routines | used inside: h5's `boot`, `main-returns`, `panics`, `read-runs`, `write-runs` and `Convention`, and `main`'s entry from h5's `Start` |
| The chip model | used inside: `allowed`, the device model allows each read's answer |
| The program's verdict | MIR never faults (`Rules.never_faults`); each device call's arguments are words, with an address that isn't memory (`Devices.read_args`, `write_args`) |
| The linker | the layout (`Bare`, `Layout`, `Laid`, `Placed`, `Fits`, `Grants`, `CodeInFlash`, `Flashed`, `Finish`); the hook outside the code and no routine's entry; no `overflow` routine; the device rows the chip model's, and no routines in the image but `device_read` and `device_write` |

Not covered by `chip/`: images with `mask_interrupts` or `restore_interrupts`, which `interrupted/` covers. Not covered yet: images with `report`, and programs with generic instances. A program's statics are covered where the image has all of them: the build leaves out the ones that the code never reaches, so the claim is about the program without those. `IsCompiledForChip`'s `segments`, `reads` and `apart` come from the ELF that the linker writes, and its flash is `placed segments`.

## Checking it

```sh
cd rattle/compiler/backend/refinement/baremetal
(cd stack && antt check src && cd tests && antt check src)
(cd compose && antt check src)
(cd thumb && antt check src)
(cd h5 && antt check src)
(cd chip && antt check src)
(cd handlers && antt check src)
(cd exception && antt check src)
(cd preempted && antt check src)
(cd interrupted && antt check src)
(cd claim && antt check src)
```

Bazel: `bazel build //compiler/backend/refinement/baremetal/...` from `rattle/`.
