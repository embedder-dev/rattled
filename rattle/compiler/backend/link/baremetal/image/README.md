# From a chip's verdict to its HEX file

`rattle verdict --mir` writes two files for a chip's program: its MIR, and its interrupt handlers by line. This tool reads both and writes the Intel HEX file to flash. It has a verdict of its own, so what it claims is about the bytes that it reads and writes:

    baremetal_image < MIR 3< MIR.handlers 4< PLAN > HEX

With exit status 0, it read the first two files to their ends, and the HEX file is an image of the program in them (`IsImageOf` in [`specs/Lib.antt`](specs/Lib.antt), with [`IsImageFor`](../../../refinement/baremetal/flashed/README.md)). It may panic, for example when out of memory, and then the status isn't 0.

`PLAN` has the chip, the functions to compile and where everything goes. `rattle_baremetal` ([`program/tool`](../program/README.md)) works that out and writes it with [`plan`](../plan/src/lib.rt). Nothing in it is trusted. `link_baremetal_verified`'s [`image`](../verified/README.md) checks what it needs, and this tool that the chip's memory is in the STM32H563's.

`on_the_board` in [`proofs/Guarantee.antt`](proofs/Guarantee.antt) puts the two verdicts together: if AnTT has a program's chip theorem for the MIR in the first file, an STM32H5 flashed with this HEX file does only what that MIR may do, and keeps the program's claim.

`rattle_baremetal_binary` makes `NAME.hex` with this tool, and fails unless `rattle_baremetal`, whose ELF file debuggers read, made the same image. It runs `baremetal_image.unproved` by default, which is the same code without the verdict. For the one that its verdict built, which takes much longer:

```
bazel build --//bazel:baremetal_image=//compiler/backend/link/baremetal/image:baremetal_image TARGET
```

From another workspace, both labels start with `@rattle`. `--config=proved-image` is short for this, in every workspace of this repository.

## What is trusted

- The run. The verdict is about every run of the tool's machine code. That the build ran that executable, with those files as its input and output, is what Bazel and Linux say.
- That the two files are the ones which the verdict wrote. `rattle` proves which bytes it hands over to be written (`HoldsAVerdict`), but not the write.
- That AnTT is right about what it accepts.

A program with its code in SRAM, or for a chip whose flash and SRAM aren't in the STM32H563's, has no theorem. So `rattle_baremetal` writes its HEX file, and the rule takes no `chip_theorem` for it.

## Checking it

```
bazel run //compiler/backend/link/baremetal/image:baremetal_image.dev
bazel test //compiler/backend/link/baremetal/image:baremetal_image_verdict_test
```
