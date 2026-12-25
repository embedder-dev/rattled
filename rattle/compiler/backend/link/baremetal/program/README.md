# A whole program for the Cortex-M

`build` turns a program's MIR into the files for a chip: an ELF with symbols and DWARF, and an Intel HEX, from the crates' `codegen::Unit`s, `main`'s id, the interrupt handlers by line, and the chip's flash, RAM and vector count. It joins proved parts and is tested, not proved.

| Step | Part |
|---|---|
| The functions that `main` and the handlers reach, by calls or by pointers to functions, handed to the specializer, which gives each generic call an instance for its arguments and inlines small callees | `link_baremetal_specialized` (`specialized/`) |
| Each of those that is called or pointed to, compiled once by the core to find its calls and pointers, and loaded with its layouts | `cm_backend`, `link_baremetal_items` (`items/`) |
| Each function's layouts, from its terms, then the driver and the stack check, with the room between `.bss` and the stack's top | `layout` (`Layouts::new_on`), `cm_program` (`compile_program`) |
| `.text`: the start code, the routines for system calls, then the functions. The start code names `main`, the hook and where `.data` and `.bss` go, and its size depends on them, so it is laid out again with the addresses each layout gives until nothing moves | `cm_program_thumb` (`lay_text`, `settles`) |
| The stack that handlers add: no priorities are known here, so any handler may preempt any other, each at most once. Each adds what it needs (`stack_bound` from it), its veneer's 24 bytes, the 36 that the exception entry stacks (eight words, as the core uses no floating point, and a word of alignment) and 8 that the proof asks for | `cm_program` (`stack_bound`), `link_baremetal_made` (`PER_LINE`) |
| A veneer per handler after the functions, 32 bytes each, which calls the handler as the core's code is called | `link_baremetal_made` ([`veneer`](../made/README.md)) |
| The vector table: reset is the start code, line `N`'s entry (exception `16 + N`) its handler's veneer, every other entry the panic routine | here |
| Flash and RAM: the vector table, `.text`, `.data`'s initial values, `.bss` and the stack, which reserves `need` bytes below its top. The top is at least 8 bytes below the end of RAM, since the start code calls `main` with only its link below the top and `main` writes its result above that | `link_baremetal` (`lay_out`, `write_elf`, `write_hex`) |
| Where each op came from, for debuggers ([below](#positions)) | here (`src/positions.rt`) |
| Symbols and DWARF: `rattle::start`, `rattle::panic`, the routines for system calls (`rattle::mask_interrupts`, `rattle::restore_interrupts`, `rattle::device_read`, `rattle::device_write`), each function, with the address and position of each op and the calls inlined in it, and each veneer as `rattle::interrupt::N`, where a backtrace stops | `link_baremetal_debug` (`add_debug`) |

`Built` holds both files, the stack bound, where `.text` starts, where the code (the routines and the functions) starts, where `main` does, where each static is, each handler's line, address and veneer, and what the debug information was written from.

## Statics

Every static that the crates declare goes in the image, even if no code reaches it (`src/statics.rt`), since MIR's first memory has them all and the chip theorem is about that memory. One that holds the address of a function or a table is refused, reached or not. One that is never written goes in `.rodata`, in flash after the code and the veneers. A writable one goes in `.data`, whose first values are in flash for the start code to copy (after the code and the veneers, with `Code::Sram`), or in `.bss` if it starts as all zeros. `x64_backend`'s `compile_static` gives each one's first bytes, as it does for x86-64. `.data` and `.bss` take their room from the stack, so a program whose stack bound no longer fits is refused. The statics' addresses decide the size of the code that names them, so the text and the statics are laid out again until nothing moves.

## Code in SRAM

`build_in` with `Code::Sram` puts the code at the start of RAM instead of right after the start code, for a program that changes flash's wait states, such as one that raises the clock (ES0565 2.2.18). The code goes in `.data`, so the start code copies it from flash before it calls `main`, and RAM has to hold it as well as the stack. Calls between the two, from the start code to `main` and from the code to the panic routine, are the plug-in's long calls. `rattle_baremetal_binary(code = "sram")` does this, and `example_sram` is `example` built this way. Both boot on QEMU's `mps2-an505` and reach the hook, the second with `main` running from SRAM. The claim doesn't cover it yet: it needs the chip model to fetch from SRAM while flash isn't ready (WS3), and a proof that nothing writes over the code once it is copied.

## Positions

MIR has no source positions, and the specializer and the core's generator are proved without any. So the positions come from a second build that only debuggers see, and nothing in it can change the image or refuse the program:

1. `rattle_lines` (`../lines/`) checks each crate again and walks each function's typed body, whose statements have spans, beside the MIR that it was lowered to. It writes the line and column of each MIR statement to `NAME.lines/CRATE.lines`. `build_in` takes these.
2. `src/marks.rt` puts a mark in the crates' MIR where the line changes, and after each call. A mark is storage of an empty type of its own, which the specializer keeps and copies with the code around it.
3. `src/insisting.rt` specializes the marked crates. Marks make functions longer, so a function that the image never calls is told to be inlined here too.
4. The core compiles the result, in which each mark is an op with the mark's number. `src/matching.rt` finds the image's ops among the others, and each gets the place of the last mark before it. A mark of another function begins an inlined call.

In the examples here and those of the STM32H5, every op of the image is found. An op that isn't would stay on the line before it. A function whose MIR `rattle_lines` can't follow has only the line where it is declared: this is so for 24 of `core`'s 10,070 functions, all of them made by macros. What a macro makes is on the line of its call.

## From a verdict

`rattle_baremetal_binary` in `//bazel:rules.bzl` builds a proved crate for a chip. Its verdict writes the MIR that it proved (`rattle verdict --mir`), and beside it, in `NAME.verdict.handlers`, the program's `#[interrupt]` handlers by line. `tool/` (`rattle_baremetal`) builds the image from those with the verdict's limits, and from what `rattle_lines` writes for the program and each crate below it. It writes `NAME.elf` and `NAME.verdict.chip`, whose first line is the stack bound, and a plan of the image. From the verdict's two files and that plan, [`baremetal_image`](../image/README.md) writes `NAME.hex`, and the build stops unless it is the image in the ELF file. With `--config=proved-image`, that tool is the one that its own verdict built. A program with its code in SRAM, or for another chip than the STM32H563, gets `rattle_baremetal`'s HEX file.

```
stack 40 bytes at most, below 0x2003fff8
target thumbv8m.main-none
flash 0x08000000, 2097152 bytes
ram 0x20000000, 262144 bytes
text 0x08000040
main 0x0800012a
```

A program with handlers has a line for each after those, such as `interrupt 45 0x08000190, veneer 0x080001c4`.

`example/` is such a program for the STM32H563's flash and SRAM1: a loop that keeps the larger of two values with a generic function, which the specializer inlines for `u32`. The comparison leaves an `Option<Ordering>` in `main`, which its own layouts lay out. It reads its values from a static in `.rodata`, and `main` returns the result, 15. `example_test` checks its files.

`example_atomic/` loads and stores two `AtomicU32` statics, one in `.data` that starts at 7 and one in `.bss`, and returns 70.

`example_pointer/` calls one of two functions through a `fn(u32) -> u32`, which an `AtomicU32` picks, 5 times each. `main` returns 179. The stack bound, 84 bytes, has room for either function, and the run takes 72 (tested by hand in the Unicorn emulator).

`example_interrupt/` has a handler on line 5 that stores 1 in an `AtomicU32`. `main` enables the line in the NVIC, makes it pending, waits for the 1 and returns 1. Built for the memory map of QEMU's `netduinoplus2`, which has flash at the same address, it takes exception 21 from the vector table, returns from it through the veneer, and reaches the hook with 1 in the static and as `main`'s result (tested by hand).

`example_interrupt_h5/` is the same program with its own theorem about the STM32H5 (`proofs/OnTheChip.antt`). Its claim meets what its verdict asks of a chip: `main` enables no line without a handler, and none of its accesses faults. So the chip does only what its MIR may do, whichever image of it is flashed. Its verdict checks that for the MIR that the image is made from ([`chip_theorem`](../../../refinement/baremetal/flashed/README.md)).

`example_timer/` has a handler that clears its timer's flag before it stores the 1, as every timer's has to. The register is TIM1's status register on the STM32H563, which the handler's attribute lists. Built for `netduinoplus2` in the same way, it takes exception 58, writes 0xFFFFFFFE to 0x4001_2C10, where that machine has no timer, and reaches the hook with 1 in the static and as `main`'s result (tested by hand). Built for the STM32H563, it ran on a NUCLEO-H563ZI at revision X from flash: the interrupt was taken, the write to TIM1's status register (with TIM1's clock off) didn't fault, and it reached the hook with 1 in the static and as `main`'s result, as did `example`, `example_atomic` and `example_interrupt_h5` with theirs ([record](../../../../../../validation/records/h563-revX/2026-12-22-examples/run.json)).

`example_stepping/` is for stepping through in a debugger: `tests/stepping.py` runs it in GDB on QEMU's `mps2-an505` with `next`, `step`, `finish` and breakpoints, and checks the functions and lines of the backtrace at each of its 194 stops (run by hand). They cover a call that stays a call, inlined calls within inlined calls, a generic function, a loop, branches, a macro and a second file. `example_stepping_test` checks in CI that the ELF names the files and the inlined functions.

The rule always builds the program and its crates for `thumbv8m.main-none`, whatever `--//bazel:target` says, so the verdict is about the program on a chip, with a 32-bit `usize`. A crate that lists its targets has to list that one. The bare-metal claim, that the chip runs the image as MIR runs `main`, is the composition's (`docs/backend/baremetal-claim.md`).

## Limits for now

- A generic call that the specializer leaves shared is refused (`Error::Generic`), and so is a function with a type that has no layout (`Error::Types`). The driver refuses a function whose result is neither `()` nor has a home, or one of whose terms has no value.
- A call through a `dyn` table isn't supported.
- A static that holds the address of a function or of a table is refused (`Error::Static`), and so is a thread-local, which the core refuses.
- Of the atomic operations, loads and stores of at most a word compile. The others, such as `swap`, `compare_exchange` and `fetch_add`, and fences are refused (`Error::Refused`).
- Of the system calls, `mask_interrupts`, `restore_interrupts`, `device_read` and `device_write` have routines, and the tests check that a program calls them. `report` has none yet, so a program that makes it is refused (`Error::Unplaced`).
- The theorem from the crates to the chip is proved with handlers too ([`flashed_verified_on_every_core`](../verified/README.md)). It starts from what the verdict states of a program whose handlers are all plain `#[total]` functions with no IO (`IsVerifiedOnEveryCore`). With any other handler, the verdict covers `main` with no interrupts.
- Two handlers for one line are refused (`Error::SameLine`), and so is a line past the vector table (`Error::Line`).
- The stack that handlers add counts no floating-point context, which the core never makes.
- The hook is a `wfi` loop of its own after all the code (`HOOK`), so that the chip theorem can tell the end of a run from the code (`hook_off_code`), and its bytes are the ones after the code that decoding reads. Before it, after `main` returns or panics, the start code calls `mask_interrupts`, so no handler runs once `main` has ended. A panic makes that call below wherever `main` left `sp`, so the stack bound counts its 8 bytes too.
- A program with its code in flash gets the image and the HEX file of [`link_baremetal_verified`](../verified/README.md)'s `image`, which is proved down to what the chip does once that file is flashed. The build lays the image out as before, calls `image` with the settings and statics it settled on, and stops (`Error::Unchecked`) if `image` refuses or makes another one. The specializer runs twice for that, and a third time in `baremetal_image`. The tests of such programs check this. The ELF file has the same image, but `add_debug` then rewrites it to add symbols and DWARF, and that is tested, not proved.
- A test of an inlined call's result, as in `if let Some(x) = f()`, may show as `f`'s last line, since the specializer needs the two side by side.
- The start code and the routines have no source, so they point at line 1 of the program's file.
- Only a proved program is built: `rattle build` with `--unproved` doesn't run it yet.

## Running

```
bazel test //compiler/backend/link/baremetal/program/tests:baremetal_program_tests_run //compiler/backend/link/baremetal/program/example:example_test //compiler/backend/link/baremetal/program/example_atomic:example_atomic_test //compiler/backend/link/baremetal/program/example_pointer:example_pointer_test
bazel build //compiler/backend/link/baremetal/program/example_stepping
compiler/backend/link/baremetal/program/tests/stepping.py bazel-bin/compiler/backend/link/baremetal/program/example_stepping/example_stepping.elf
```

`stepping.py` needs llvm-dwarfdump, qemu-system-arm and gdb-multiarch with Python.
