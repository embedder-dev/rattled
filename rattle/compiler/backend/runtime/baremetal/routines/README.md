# The bare-metal routines

`mask_interrupts`, `restore_interrupts`, `device_read` and `device_write` on the Cortex-M33, as Thumb code under the shared core's calling convention, and for the first two the proof of what each does from its call to its return on the processor (all four are proved on the chip, see below). It is an AnTT library, `RattleBaremetalRoutines`. The first two are the rows that the platform's table has for interrupts ([`RattleBaremetal.Interrupts`](../../../../../logic/baremetal/src/Interrupts.antt)): the first sets PRIMASK and answers its old value, and the second puts back a value that the first gave and answers 0. The other two are its rows for a chip's devices ([`RattleBaremetal.Platform`](../../../../../logic/baremetal/src/Platform.antt)): a load of 1, 2 or 4 bytes, answered as a word, and a store of that many, answered with 0.

| Module | What it has |
|---|---|
| `Return` | `return_insts`, the plug-in's expansion of the core's `return` (`return-expands`), and `return-runs`: from there, the run goes back to the link with `sp` a word up and the rest as it was (`Returns`) |
| `Interrupts` | `mask_insts`, `restore_insts`, what they leave (`Returned`, `Masked`, `Restored`), and `mask-runs` and `restore-runs` |
| `Device` | `read_insts` and `write_insts`: the size picks a `ldrb`, `ldrh` or `ldr` (or the matching store), and each goes on to store the answer and return |

Each routine starts as a callee does under [`Convention.antt`](../../../codegen/core/refinement/src/Convention.antt): `sp` at the link that the call pushed, the arguments above it, then the word for the result. Each uses only `ip`, writes only its result's word (and the device's register), and returns as the core's `return` does. `device_write` needs a second register for the value, so it keeps `r0` in its result's word until it is done, then puts it back.

```
mask_interrupts:                    restore_interrupts:
    mrs     ip, primask                 ldr.w   ip, [sp, #4]
    str.w   ip, [sp, #4]                msr     primask, ip
    cpsid   i                           movw    ip, #0
    ldr.w   ip, [sp]                    str.w   ip, [sp, #8]
    add.w   sp, sp, #4                  ldr.w   ip, [sp]   ...the same return
    orr.w   ip, ip, #1
    bx      ip
```

## What is proved

`mask-runs`: placed in the image's code, with `sp + 8` at most 2^32, the link's word readable and the result's word writable, every run of the Thumb core's `chip` from the first instruction gets to `Masked before`:

- the pc is the link with bit 0 clear, and `sp` is a word up;
- r0 to r5, r7, and the registers that the plug-in keeps (r6, r8 to r11, `lr`) are as they were;
- PRIMASK is set;
- memory is as it was but for the word at `sp + 4`, which holds PRIMASK's old value, 0 or 1.

`restore-runs`: the same, with `sp + 12` at most 2^32, the link's and the argument's words readable and the result's word writable, to `Restored before`: PRIMASK is bit 0 of the argument, and memory is as it was but for the word at `sp + 8`, which holds 0.

`antt check` accepts both with no hole, and `antt-core` checks them again with no axiom:

```sh
export ANTT_CACHE_DIR=$(mktemp -d)
antt check src
antt-core --allow-native-ext nat,char,string --show RattleBaremetalRoutines.Interrupts.restore-runs $ANTT_CACHE_DIR
```

## What is tested, and how

`tests/qemu.py` runs the four routines on QEMU's `mps2-an505` (a Cortex-M33). The image has one copy of each, written as `src/Interrupts.antt` and `src/Device.antt` say. Each case sets PRIMASK, puts a frame on the stack at a random depth (a guard word, the link, four words for the arguments and result, a guard word), fills r0 to r11 and `lr` with random words and jumps to the routine. A device routine's address is in eight bytes of SRAM that the case owns, standing in for a device's registers, at a random offset aligned to a random size of 1, 2 or 4. Where it returns to, the case writes down the registers, `sp`, PRIMASK, the frame and the eight bytes, and the script checks them against `Masked` and `Restored`, and for the device routines against the load or store that the size asks for, with every other register, PRIMASK and the guards as they were. Then it writes `tests/src/Bytes.antt`: that `bytes_of thumb` of each routine's instructions is exactly the bytes that ran, proved by `refl`.

- The committed file comes from 200 cases (`--seed 1 --count 200`). Seeds 2 and 3 with 2,000 cases each also passed.
- Deliberate bugs are caught: `cpsie` in place of `cpsid`, restoring the opposite of bit 0, the wrong answer from `restore_interrupts`, a halfword load for a byte, a word store for a halfword, and `r0` not put back by `device_write`.

All four are proved on the H5 chip itself, whose load and store steps make the device accesses: [`refinement/baremetal/h5`](../../../refinement/baremetal/h5/README.md) (`read-runs`, `write-runs`, `mask-runs-chip`, `restore-runs-chip`), with their calls and returns as the core's convention sees them (`Convention`).

`Preempted` proves `mask_interrupts` again on the processor with a handler allowed before any of its instructions (`mask-anyway`), and gives as much of it as the start code asks (`mask-returns`). The four routines on the chip with interrupts are in [`refinement/baremetal/preempted`](../../../refinement/baremetal/preempted/README.md).

## Where they are used

The core lowers a system call to a call of its routine, with its answer as a word (`codegen/core/refinement/src/SystemCalls.antt`). `lay_text` (`codegen/core/program/thumb`) puts these bytes right after the start code, or at the start of SRAM, and the Thumb layer calls each routine there.

## Not yet

- `report`.

## Running

```sh
tests/qemu.py --seed 1 --count 200 --out tests/src/Bytes.antt   # needs clang, ld.lld, llvm-objcopy, llvm-nm, qemu-system-arm
(cd tests && antt check src)
```
