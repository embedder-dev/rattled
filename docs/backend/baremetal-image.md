# The bare-metal image

What `rattle_baremetal_binary` writes, and what the bare-metal claim assumes about how it gets onto the chip. This note fixes the layout that the semantics (the `.vector_table` static and `Placement`), the chip map, flashing on the bench and the showcase share.

## Where things go

The linker takes its regions from the chip map and nothing else. For the STM32H563 (RM0481 2.3.3 and 7.3), with TrustZone off and the core in Non-secure state:

| Region | Address | Holds |
|---|---|---|
| Flash | `0x0800_0000`, 2 MiB | the vector table first, then code, read-only data, and the initial values of `.data` |
| SRAM1 | `0x2000_0000`, 256 KiB | `.data`, `.bss`, `.noinit`, then the stack at the top |
| SRAM2, SRAM3 | after SRAM1 | unused by default: SRAM2 has ECC, and a read of a word that was never written can raise an ECC error, so using it needs start code that writes it first |

The vector table is at the start of flash, where the boot address points with TZEN = 0 and the default option bytes (RM0481 2.3.5). Its first word is the initial stack pointer, the top of the stack region, which the linker supplies. The rest is the `#[link_section = ".vector_table"]` static that the semantics' design puts in source: the reset handler and then the exception and interrupt handlers, each a Thumb address with bit 0 set. The linker places that static right after the first word and checks that its size is what the chip map's vector count needs.

The stack region's size is the static bound that the verdict states. The linker refuses to link if `.data`, `.bss`, `.noinit` and that bound don't fit in the region. A stack that would grow past the bound is the proof's problem, not the hardware's: there is no guard region.

## Start code

The reset handler is the runtime's start routine, proved like the rest of the runtime. It does three things, and nothing else, before calling `main`:

1. Copy `.data` from its flash address to its RAM address.
2. Zero `.bss`.
3. Call `main`. If `main` returns, or panics, the safe-state hook runs and the core then waits forever with `wfi` in a loop.

It is written as Core Machine ops in [`runtime/baremetal`](../../rattle/compiler/backend/runtime/baremetal/README.md), which proves that it gets to `main`'s entry with `.data` and `.bss` set up and the rest of memory as it was, for any plug-in, and boots it on QEMU. Its final loop is the Core Machine's `wfi` op, `WFI.W` on Thumb.

`.noinit` is left alone. Clocks, the FPU and caches are the program's (through the HAL), not the start code's: the claim starts from the chip model's reset state.

## The ELF file

ELF32, little-endian, `ET_EXEC`, `EM_ARM` (40), `e_flags` `0x05000200` (EABI version 5, soft-float), entry the reset handler's address with bit 0 set. One `PT_LOAD` segment per region that has file contents:

- flash: the vector table, `.text` and `.rodata`, `p_vaddr = p_paddr` in flash, read and execute;
- `.data`: `p_vaddr` in SRAM, `p_paddr` in flash right after the read-only part, read and write, `p_filesz = p_memsz`;
- `.bss` and the stack have no file contents and no `PT_LOAD` of their own (`.bss` is not in any segment's `p_filesz`).

Section headers are there for tools. Symbols and DWARF (`.debug_line`, `.debug_frame` and what a debugger needs to find them) come from [`link/baremetal/debug`](../../rattle/compiler/backend/link/baremetal/debug/README.md), which appends them after the file's end and leaves the program headers and loaded bytes as they were. The claim doesn't read any of them, and they are tested, not proved.

## The HEX file

Intel HEX, made from the same `PT_LOAD` segments: for each, its `p_filesz` bytes at `p_paddr`, as data records of at most 16 bytes, with an extended linear address record (type 04) whenever the upper 16 bits change. Then a start linear address record (type 05) with the entry point, and the end-of-file record (type 01).

## What is proved, tested and trusted

- **Trusted:** that flashing the ELF or the HEX writes, for every `PT_LOAD` segment, its `p_filesz` bytes at `p_paddr`, and that nothing else in flash matters to the program. This takes the place of `execve` in `link/specs/Loading.antt`. It is stated in AnTT as a reading of the file's bytes (`link/baremetal`), small enough to review by eye.
- **Proved** (`link_baremetal_test`): `write_elf`'s file, read by `runs_of_elf`, is exactly two runs: the read-only part of flash (the initial stack pointer, the vector table, `.text` and `.rodata`, each at the offset the layout gives it, padded with zeros) at `flash`, and `.data`'s initial values at `load`. `write_hex`'s file is read by `runs_of_hex` without error and places the same byte at every address as those two runs. The lemmas behind this are in `refinement/baremetal/loading/lemmas`, apart from the trusted reading. They use no axioms, and the crate declares none.
- **Tested:** `llvm-readelf` and `llvm-objcopy -O ihex` read the files as the AnTT reading does; QEMU `mps2-an505` boots an image laid out the same way at its own addresses (`codegen/plugins/armv8m/tests/qemu.py` already boots one). On the bench, the HEX is flashed and flash is read back.

## Order of work

1. The AnTT reading of an ELF32 file and of a HEX file, with a Python reference writer tested against LLVM's tools.
2. Done: the layout and the ELF32 and HEX writers, as a new `link/baremetal` crate ([its README](../../rattle/compiler/backend/link/baremetal/README.md)). The x86 writer in `link/src/elf` stays as it is: it writes a static PIE with dynamic tables and x86 relocations, which shares little with a bare-metal file, so making it generic would cost more than a second, small writer.
3. Done: the proofs of step 2's writer against step 1's reading.
4. Done: the start routine and the panic routine, as Core Machine ops with their proofs, in [`runtime/baremetal`](../../rattle/compiler/backend/runtime/baremetal/README.md). `wfi` is in the final loop. `link/baremetal/program` puts them in the image, with the device and masking routines from [`runtime/baremetal/routines`](../../rattle/compiler/backend/runtime/baremetal/routines/README.md).
