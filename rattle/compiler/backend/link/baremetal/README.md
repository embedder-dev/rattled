# The bare-metal image

Lays out a program for a Cortex-M chip from the chip map, and writes it as an ELF32 file and an Intel HEX file. [`docs/backend/baremetal-image.md`](../../../../../docs/backend/baremetal-image.md) has the layout and what the claim assumes about flashing.

| Module | Does |
|---|---|
| `layout` | `lay_out`: the vector table at the start of flash, then `.text`, `.rodata` and the initial values of `.data`; `.data`, `.bss` and the stack in RAM, the stack at its top. It refuses a vector table of the wrong size (`Misfit::Vectors`), a program that doesn't fit in flash (`Flash`) or in RAM with its stack bound (`Ram`). `Image`'s invariant says where each part ends. |
| `elf` | `write_elf`: `ET_EXEC`, `EM_ARM`, two `PT_LOAD` segments (the read-only part of flash, and `.data` with its physical address in flash and its virtual address in RAM), and section headers for tools. No symbols yet. |
| `hex` | `write_hex`: the same two runs as data records of at most 16 bytes that stop at each multiple of 16, an extended linear address record at the start of each run and at each 64 KiB boundary, then the start address and the end record. Lines end in CR LF. |

The x86 writer in `link/src/elf` is left alone: it writes a static PIE for Linux, which shares little with this file.

## What is proved, tested and open

- **Proved** (`link_baremetal_test`, in `//compiler:proved`): the crate is safe and total. No arithmetic overflows, every index and cast is in range, every loop ends, and nothing panics. That rests on `Image`'s invariant, which `lay_out` establishes. Weakening the invariant makes the proof fail.
- **Proved** (same test): what flashing the files writes, as [`refinement/baremetal/loading`](../../refinement/baremetal/loading/README.md) reads them. `write_elf`'s file gives exactly two runs, `specs.read_only image` at `flash` and `.data`'s initial values at `load`; `specs.read_only` is the initial stack pointer, the vector table, `.text` and `.rodata`, each at its offset from `flash`, padded with zeros. `write_hex`'s file reads without error and places the same byte at every address as those two runs. The answers are in `proofs/` and the lemmas in `refinement/baremetal/loading/lemmas`. The lemmas use no axioms, and the crate declares none. Writing `.data`'s physical address as its RAM address, or a wrong hexadecimal digit, makes the proof fail.
- **Tested** (`tests/`, in CI): 12 tests check the addresses, the misfits, that the `PT_LOAD` segments hold exactly the read-only part and `.data` at their physical addresses, that each section points at its bytes, and that the HEX file holds the same bytes, with good checksums and records that stop at 64 KiB boundaries.
- **Tested by hand** (`tests/qemu.py`): random programs laid out for QEMU's `mps2-an505`, booted from the ELF file and from the HEX file. The start code checks from inside that the core took the stack pointer and reset handler from the vector table, that `.rodata` is where it was told, and that copying `.data` from flash to RAM gives back the bytes it was given. The harness also checks that llvm-readelf reads the segments and llvm-objcopy reads the sections as the tests do. Seeds 1 to 5 with 20 images each passed on QEMU 8.2.2, before and after the HEX writer moved to 16-byte-aligned records. Deliberate bugs are caught every time: `.data`'s physical address set to its RAM address, a wrong initial stack pointer, and a dropped extended address record in the HEX file.

The start routine that copies `.data` and zeroes `.bss` is in [`start/`](start) and [`runtime/baremetal`](../../runtime/baremetal/README.md).

Symbols and DWARF are in [`debug/`](debug/README.md), which adds them to `write_elf`'s file without changing what it loads. They are tested, not proved.

The whole build from a program's MIR, with the start code, the stack check and the debug information, is in [`program/`](program/README.md).

## Running

```
bazel test //compiler/backend/link/baremetal/... //compiler/backend/link/baremetal:link_baremetal_test
bazel build //compiler/backend/link/baremetal/tests/tool:baremetal_image
compiler/backend/link/baremetal/tests/qemu.py --tool bazel-bin/compiler/backend/link/baremetal/tests/tool/baremetal_image --seed 1
```
