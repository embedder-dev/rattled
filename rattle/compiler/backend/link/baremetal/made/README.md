# The checked image of a program

`rattle build` makes the image of a program whose code is in flash here. `assemble` gets the settings and the statics' places that the build settled on. It compiles the items with the core's driver and lays out `.text` with those settings. Then it adds a veneer for each interrupt handler, the hook and the vector table, places the parts with `lay_out`, and checks the settings against the image. Its contract (`Assembles`) is proved, and from it the chip theorem's premises for the image that it makes (`made_of`).

[`verified/`](../verified/README.md) calls it for the build in [`program/`](../program/README.md), which ships `assemble`'s image, and stops if it differs from its own.

| Item | Does |
|---|---|
| `assemble` | The image, or `None` in these cases: the driver or the stack check refuses the program, a call names a function that isn't listed, the code makes a pointer to one that isn't or that starts where no call can go, a static's place is past 2^32, or the start code's ops don't ascend. Also when two handlers have one line, a line is past the vector table, or a veneer can't reach its handler. Also when an op has no expansion where it goes, the parts don't fit, or the settings aren't the image's. The stack gets what `main` needs and 8 bytes more, for the start code's call of `mask_interrupts` after a panic. For each handler it gets what the handler needs and 68 bytes more: 36 that the exception entry stacks, the veneer's 24 and 8 |
| `src/veneer.rt` | A handler's veneer, 32 bytes, as `RattleBaremetalMade`'s `veneer_bytes`. The core's calls aren't the AAPCS: a caller stores the return address at `[sp]`, and r4 and r5 are scratch. So the veneer saves r4 to r6 and `lr`, calls the handler as the core does, and pops `pc`, which `EXC_RETURN` makes the exception's return |
| `src/lines.rt` | Where each handler's veneer goes, and the vector table: a line's entry is its veneer, and every other one the panic routine. `specs/Lines.antt` says so (`AreLines`) |
| `specs/Assembles.antt` | `Assembles`: what `assemble` proves of its image. It covers the driver's results (`Driven`) and the stack check, `.text` as `lay_text` laid it, the veneers after the code and the hook after them. It also covers the vector table, the image as `lay_out` placed it, and the settings as the image's |
| `specs/Made.antt` | `made_of`: the image as `RattleBaremetalMade`'s `Made`, with MIR's program, `main` and first memory given. Flash holds `lay_out`'s bytes, and the code runs from the start code to the hook. The image enters a function where the driver listed it, both for a direct call and, if some listing makes a pointer to the function, for a call through one. It also enters the panic routine in the start code, and the four system calls' routines after the start code |
| `specs/Code.antt` | `code_given`: `CodeGiven` for `made_of`, from `Assembles`, with MIR's side given (`MirGiven`), and flash below RAM. It gives a host on any stack (`cm_program_thumb`'s `hosts`), the stack check's needs, the routines the image enters, and the four routines' bytes |
| `specs/Linked.antt` | `linked`: `RattleBaremetalMade`'s `Linked` for `made_of`, from `Assembles` and the chip's regions (`ChipFits`: the H563's flash and SRAM, with room for `main`'s result above the stack, and a vector table of at most 146 entries after the first word), with where MIR's statics are given (`StaticsGiven`) |
| `specs/Table.antt` | `table`: the image's vector table and veneers as the chip theorem's `Table`, for any handlers |
| `specs/Theorem.antt` | The chip theorem (`RattleBaremetalBuilt`'s `built_explained`) for `made_of` on the STM32H5, from MIR's premises (`MirGiven`, `StaticsGiven`, `StaticsLinked`, the verdict) and `ChipFits`. `assembled_explained` is for no handlers, from a verdict on MIR's machine. `handled_explained` is for any handlers, from one on a core that takes interrupts, in which each handler returns unmasked |

## What is proved, tested and open

- **Proved** (`link_baremetal_made_test`): `assemble`'s contract, `code_given`, `linked`, `assembled_explained` and `handled_explained`. The crate's logic has the chip theorem's libraries, so it allows their axioms: `Prim.Axiom.lem`, `Prim.Axiom.ac` and the STM32H5 model's `Stm32h5Lean.Base.Choice.eps`.
- **Tested** (`program/tests`): every build test of a program with its code in flash gets `assemble`'s image, with handlers or without, and each fails if the check is inverted.
- **Proved elsewhere:** MIR's side. [`statics/`](../statics/README.md) has the statics' places and first values, and [`verified/`](../verified/README.md) has the build's items as a specialized program's, and starts from the verdict.

## Checking it

```
bazel run //compiler/backend/link/baremetal/made:link_baremetal_made.dev
bazel test //compiler/backend/link/baremetal/made:link_baremetal_made_test //compiler/backend/link/baremetal/program/tests:baremetal_program_tests_run
```
