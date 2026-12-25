# The statics of a bare-metal image

The chip theorem is about a program whose first memory is MIR's: a block for each static that the crates declare, with its first value. `check` looks at an image that the build made, and its contract gives that memory. The build may place the statics as it likes, and nothing about how it does so has to be proved.

`check` compiles each static again with `x64_backend`'s `compile_static`, for the Thumb target. It asks that:

- the static's place is above 0, aligned, below 2^32 and apart from the others'
- the bytes there are the compiled ones, with the address of the static it names (4 bytes) for each pointer
- a static that is never written is in `.rodata`, one that starts as all zeros in `.bss`, and any other in `.data`

A static that holds the address of a function or of a table fails, since the Thumb image has no tables yet. So does a program that declares one and never uses it.

| File | Has |
|---|---|
| `specs/Placed.antt` | `ArePlaced`: what `check` finds |
| `lemmas/Values.antt`, `Scalars.antt`, `Shapes.antt`, `Writing.antt` | A static's bytes encode the value that MIR gives its constant: the baseline generator's proof for x86-64, for ARMv8-M |
| `lemmas/Memory.antt` | MIR's `initial_memory` succeeds for such places, unless the program is at fault, and has a block for each static |
| `lemmas/Flash.antt` | What the start code leaves at each static's address |
| `lemmas/Given.antt` | `statics_are_there`: `StaticsGiven` and `StaticsLinked`, which the chip theorem takes |

The addresses of functions and tables, and the bits of a NaN, are for the machine to choose, and the verdict holds for every choice. The proof chooses the NaNs' bits that the image has.

## Checking it

```
bazel run //compiler/backend/link/baremetal/statics:link_baremetal_statics.dev
bazel test //compiler/backend/link/baremetal/statics:link_baremetal_statics_test
```
