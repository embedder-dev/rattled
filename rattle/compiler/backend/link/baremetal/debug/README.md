# Symbols and DWARF for the bare-metal image (M10)

`add_debug` takes the file that [`write_elf`](../README.md) wrote and gives a copy that a debugger can use: `.symtab` and `.strtab`, then DWARF 4 `.debug_abbrev`, `.debug_info`, `.debug_aranges`, `.debug_line` and `.debug_frame`. The new sections go after the file's end, with a new section header table. The program headers, and every byte that a `PT_LOAD` segment loads, stay as they were, so flashing the copy writes what the claim is about. The claim doesn't read these sections, and nothing here is proved.

## What it takes

A `Debug` has the source files and, for each function as the plug-in placed it, its name, address and position, and its Core Machine ops: each op's start and end address, its `Effect` on the frame, and its position if known. The plug-in's emitter has these as it places the listing, and [`program/`](../program/README.md#positions) finds the positions. A function also lists the calls that were inlined in it (`Inlined`): the function that was called, where from, and the range of its code, with the calls inlined in that. Each op's effect follows from the op alone:

| Core Machine op | `Effect` |
|---|---|
| `alu_imm sub sp n` / `alu_imm add sp n` | `Push(n)` / `Pop(n)` |
| `store word sp offset fp` | `SaveFp(offset)` |
| `mov fp sp` / `mov sp fp` | `FpIsSp` / `SpIsFp` |
| `load word fp sp 0` | `RestoreFp` |
| `return` | `Return` |
| anything else | `None` |

`armv8m::placed` turns the plug-in's `armv8m_emit::Placement`s into `Placed` ops by this table, and `baremetal_debug`'s `start` line uses it to describe the linker's start code as `rattle::start` and `rattle::panic`, both outermost.

`Conventions` says what the plug-in's expansions do: the DWARF numbers of `sp`, `fp` and the return address column, the word size, and how far into a return the link has left the stack. `ARMV8M` is the Cortex-M plug-in's.

## What it writes

| Section | Has |
|---|---|
| `.symtab` | Each function as `STT_FUNC` with the Thumb bit in its address and its size, and the mapping symbols `$t` at each function and `$d` at the vector table and `.rodata`, so disassemblers read Thumb and data apart |
| `.debug_info` | One compile unit (language Rust, which Rattle's paths and syntax follow), and a subprogram for each function with its range, its declaration's file and line, and `DW_OP_call_frame_cfa` as its frame base. Each inlined call is a `DW_TAG_inlined_subroutine` in its caller, with its range and the line of the call, and it points at one abstract subprogram for the function that was called. So a backtrace shows the call, `next` steps over it, and `break` finds it |
| `.debug_line` | A sequence for each function. A row starts at each op whose position differs from the row before; an op without one stays in that row. A second row at the end of the prologue is marked `prologue_end`, so `break f` stops with the frame set up |
| `.debug_frame` | One CIE and an FDE for each function. On entry the base (CFA) is `sp + 4` and the return address is at `CFA - 4`, which the call pushed. The prologue moves the base to `r7 + 8` with the caller's `r7` at `CFA - 8`; each return's epilogue moves it back to `sp`, and from 8 bytes into the return the link is in `ip`. After a return the rules go back to the prologue's. A function marked `outermost` (the reset handler) has no return address, so a backtrace ends there |

Following the ops in placement order is enough because the core's `sp` moves relative to the frame's base only in the prologue and in each return's epilogue, which are straight lines; in the body the base is `r7 + 8` whatever `sp` does.

## What is tested

- **Unit tests** (`tests/`, in CI): each frame op's effect, the start code's placements described as two outermost functions, and addresses past 32 bits refused; the frame's rows for a function with two returns, the outermost function and a function without a frame; that the program headers, the loaded bytes and the old section headers are unchanged; that symbols have the Thumb bit, sizes and the right section, which is `.data` for code that runs from RAM; that a function inlined twice is named once; and that malformed input is refused, such as an inlined call outside its caller.
- **By hand** (`tests/gdb.py`): the linker's real start code, from `start_code` and described through `armv8m::placed`, calling `main` and the hook of random programs written as the core writes code and as the Armv8-M plug-in expands it (prologues, calls that push their link, two returns in some functions, a recursive function up to 5 deep), assembled with a label between ops so that the description has each op's exact addresses. GDB steps each one instruction at a time on QEMU's `mps2-an505`, from reset to the start code's `wfi`. At every step its backtrace must match one built from the steps alone (each call's `b.w` records the caller, return address, `sp` and `r7`; each `bx ip` drops one), in names, return addresses, `sp` and `r7`. Frame 0's line must be what the description gives, and so must llvm-symbolizer's at each op. `break f` must land at the end of the prologue, and `llvm-dwarfdump --verify` must pass. Seeds 1 to 4 with 10 programs each, and seed 5 with 5, passed with GDB 15.1 and QEMU 8.2.2. GDB stops a backtrace at the function holding the ELF entry point anyway, so it can't show whether the start code is outermost; the unit tests check that. Each of these planted bugs fails it: the link popped 4 bytes early in a return, `r7` saved a word off, no reset of the rules after a return, the epilogue left on `r7`, line rows one instruction late, and no `prologue_end`.
- **By hand** ([`program/tests/stepping.py`](../program/tests/stepping.py)): GDB steps through a real program by lines.

## Open

- GDB's `step` into a function that wasn't inlined stops at the line of its `fn` first, since GDB's Arm support doesn't know how the plug-in's prologue makes the frame. `break` stops after the prologue.
- No variables or types: the core keeps every value in the frame, and a `DW_TAG_variable` for each local would need MIR's locals' names and types.
- Exception entry (phase 4) stacks a hardware frame with no link pushed, so handlers will need their own rules.

## Running

```
bazel test //compiler/backend/link/baremetal/debug/...
bazel build //compiler/backend/link/baremetal/tests/tool:baremetal_image \
    //compiler/backend/link/baremetal/start/tests/tool:start_code //compiler/backend/link/baremetal/debug/tests/tool:baremetal_debug
compiler/backend/link/baremetal/debug/tests/gdb.py --tools bazel-bin/compiler/backend/link/baremetal --seed 1
```

`gdb.py` needs clang, ld.lld, llvm-nm, llvm-symbolizer and llvm-dwarfdump, qemu-system-arm and gdb-multiarch with Python.
