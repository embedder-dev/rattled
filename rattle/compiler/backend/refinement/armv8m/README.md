# The Thumb core

What the instructions of [`thumb/inst`](../../thumb/inst/README.md) do on a Cortex-M33 (Armv8-M Mainline), one at a time, as the processor that the Cortex-M plug-in runs on. It is an AnTT library, `RattleThumbMachine`, and gives the Core Machine its `Chip` (`Step.chip`): registers, the program counter, and what one step may do. [`docs/backend/core-machine.md`](../../../../../docs/backend/core-machine.md) says how it fits in the backend.

| Module | What it has |
|---|---|
| `State` | The registers: r0 to r14 as numbers, the program counter, the NZCV flags and PRIMASK. Writing `sp` clears its low two bits, as Arm does |
| `Execute` | `execute`: an instruction, its size, the registers and memory give the new registers and memory, and the addresses read and written, after Arm's pseudocode (`AddWithCarry`, `ThumbExpandImm_C`, `ConditionPassed`, the shifts, `BXWritePC`) |
| `Step` | `step`: fetch the instruction at the program counter from the image's code, run it, and keep the result only if its reads and writes are within the rights. `MayRun`, `Step` and `chip` are its shapes for `RattleFunction.Processor` and the Core Machine. `chip_of` is the core for code that has only some of the instructions, and `code_chip`, the plug-in's, is for code with none that changes PRIMASK |
| `Run` | A run an instruction at a time |
| `Calm` | A step of `chip_of` is the core's. Compiled code leaves PRIMASK as it is, and code that never unmasks leaves it set |
| `Bytes`, `Wider` | An instruction leaves every byte below 256, and does the same with the rights to read more |

The settled choices hold: Non-secure, privileged Thread mode, TrustZone off, integer only, and no exceptions here: the chip model (`refinement/model/source/chip/thumb`) takes them, and only while `primask` is clear. PRIMASK is the one special register: `cpsid i` sets it, `cpsie i` clears it, `msr primask, n` writes bit 0 of `n` to it, and `mrs d, primask` reads it as 0 or 1. The model has no `CONTROL`, `BASEPRI`, `FAULTMASK` or stack pointer banking, and memory is plain bytes.

## Where it gives `none`

`execute` gives `none`, so the step can't happen, for:

- `udf`, which faults on the core;
- what Arm calls UNPREDICTABLE in this subset, such as `pc` as an operand, `sp` where only a general register is allowed (in `mrs` and `msr` too), `umull` or `smull` into one register twice, `push` or `pop` of fewer than two registers, `push` of `sp` or `pc`, and `pop` of both `lr` and `pc`;
- a few legal uses that the plug-in never makes: a load into `sp` or `pc`, and `push` or `pop` with `sp` not word aligned;
- `bx` or `blx` to an address without the Thumb bit, which faults on the core.

`step` also gives `none` if the instruction's bytes aren't all in the image's code, or if it reads or writes outside the rights. With an atomic access's rights, that is outside the access's own bytes (`may_read` and `may_write` of the core machine's `Rights`). Divides by zero give zero, as they do with `DIV_0_TRP` clear, its reset value.

## What is tested, and how

Nothing about `execute` is proved, because it is the model: it is what the plug-in's proofs (`codegen/plugins/armv8m`'s `Simulate`) take as the core. Its evidence is that it agrees with QEMU's Cortex-M33, instruction by instruction:

- `tests/qemu.py` draws random instructions with `thumb/inst`'s `tests/vectors.py` makers, plus the uses of `sp` that the plug-in makes, and random registers and flags, with every load and store inside a RAM window. It runs each on QEMU through `chip-model/tools/armspec/tests/qemu_m33.py`, and fails if QEMU writes a byte outside what Arm's rules say the instruction writes.
- It writes `tests/src/Cases.antt`: one theorem per kind of instruction, that `failures` of the list of checks is empty, proved by `refl`. Each check decodes the bytes, runs `execute` and compares r0 to r14, the program counter, NZCV, PRIMASK and every byte written with what QEMU gave. A failing theorem shows the positions of the cases that disagree. One more theorem runs `b<c>.w` with each of the 14 conditions under all 16 flag values. QEMU's gdb stub can't write PRIMASK, so every case starts with it clear; the `masking` theorem runs pairs of instructions, `cpsid i` or `msr primask, n` and then one of the four that read or write it, so that `mrs` reads a set PRIMASK and `cpsie` and `msr` clear one.
- The committed file has 671 cases (`--seed 1 --count 20`), with `add` and `sub` of a register to `sp`, which the plug-in uses to move `sp`. Seeds 2 and 3 with 100 cases per kind (2,452 and 2,438 cases) also agree, and before PRIMASK was added seed 2 with 200 per kind (4,271 cases) did. None of them faulted on QEMU.
- Deliberate bugs are caught: carry out as `2^32 <` instead of `≤` (by `cmp_reg`), overflow without its `not` (by four groups), `ge` negated (by the conditions), `cpsie` setting PRIMASK and `mrs` reading it inverted (each by the PRIMASK group and `masking`). Earlier runs also caught `asr` by 32 or more and a wrong rotation in `ThumbExpandImm`.

Not tested on QEMU: `udf` (it faults), `yield` (QEMU's gdb stub runs the next instruction in the same step) and `wfi` (QEMU sleeps until an interrupt, and this harness has none). All three are simple enough to read. `wfi` goes on to the next instruction: Arm lets it return at any time, nothing changes while it waits, and the model has no interrupts. The plug-in's QEMU test runs `wfi` with an interrupt pending, which wakes it. QEMU is not the silicon: the bench runs check that, and the chip model's Lean core, from Arm's pseudocode, is the other reference.

## Running

```sh
tests/qemu.py --seed 1 --count 20 --out tests/src/Cases.antt   # needs qemu-system-arm 8.2 or later
(cd tests && antt check src)
```
