# The bare-metal start code

The reset handler of a bare-metal image, as Core Machine ops, and the proof of what it does. It is an AnTT library, `RattleBaremetalRuntime`, and the first part of M7 of [the backend plan](../../../../../docs/backend/core-machine.md). [`docs/backend/baremetal-image.md`](../../../../../docs/backend/baremetal-image.md) says what the start code must do.

| Module | What it has |
|---|---|
| `Start` | `Settings` (where the linker put `.data`, its initial values, `.bss`, the stack's top, `main`, the hook and `mask_interrupts`), `ops`, the 25 ops of the start code and the 5 of the panic routine after them, and `Placed`: the listing has them at the addresses `at 0`, `at 1`, … and the image has their expansions, each ending where the next begins |
| `Steps` | Running the Core Machine an op at a time: `machine` (it as a `Chip`), `by-op`, what a write of a byte or a word leaves in memory, and `read-word`, that reading those bytes back gives the word |
| `End` | the two ends again when a handler may run before any op (`RattleCoreMachine.Preempted`): `to-mask`, `mask-done`, `panics` and `panic-masked`, each an op at a time from preconditions that no handler changes (the program counter, `sp` and words from `sp` up), over any way of running an op (`Steps`; `cm-steps` for the Core Machine) |
| `Boot` | `boot`, and the steps of its proof: `to-copy`, `copy-loop`, `to-zero`, `zero-loop` and `enter-main`; `call-mask`, `to-mask`, `mask-done`, `call-hook`, `main-returns`, `panics` and `panic-masked` |

The start code sets `sp` to the stack's top, copies `.data` from flash a byte at a time, zeroes `.bss` a byte at a time, and calls `main`. If `main` returns, it reserves a word below `sp` for the answer, calls `mask_interrupts`, drops the word, calls the safe-state hook, then runs `wfi` in a loop. The panic routine, at `at 25`, reserves the word and calls `mask_interrupts` below whatever `sp` the program left, then sets `sp` to the stack's top again and jumps to the call of the hook. So no interrupt comes once `main` has ended. `mask_interrupts` is Thumb, not ops, so the proofs here stop at its entry (`Masking`) and go on from its return; [`refinement/baremetal/h5`](../../refinement/baremetal/h5/README.md) joins them with the routine's run. Being ops, it works for any plug-in, and its proof is about the Core Machine, not about Thumb.

## What is proved

`boot`: whatever the registers, from the first op, every run of the Core Machine gets to `main`'s entry (`Leads … (Entered c.bytes) c`), where

- `.data` holds its initial values from flash, and `.bss` is zero;
- `sp` is a word below the stack's top, and that word is the link back to the call of the hook;
- every other byte of memory is as it was.

`to-mask` and `call-mask`: from the reserving op, with `Room` below `sp` (the two words are writable and `sp` less 4 is word-aligned), the start code gets to `mask_interrupts`' entry with the link back on the stack and memory otherwise as it was (`Masking`).

`mask-done`: back from `mask_interrupts` with `sp` on the reserved word, the start code drops it and calls the hook. `panic-masked` does the same from the panic routine's op after its call.

`call-hook`: with `sp` back at the stack's top, the start code calls the hook, with the link to the final loop on the stack and memory otherwise as it was.

`main-returns`: a `return` anywhere in the listing, with `sp` where the call to `main` left it and the link still in its word, gets back to the start code and on to `mask_interrupts`' entry, as `to-mask` says. It also needs `Room` at the stack's top, the return to be allowed (the rights let it read the word), the link to fit in a word, and the start code's op 19 to be at an even address, which `links_back` asks for.

`panics`: from the panic routine's first op, whatever the registers, with `Room` below `sp`, the start code gets to `mask_interrupts`' entry. The call uses the 8 bytes below the `sp` that the program left, so the linker's stack bound counts 8 more bytes.

Both need `Placed`, `Fits` (`.data`'s initial values in flash below `.data`, then `.bss`, then at least a word of stack, all below the word size, with the stack's top a whole number of words) and `Grants` (the rights let it read the initial values and write `.data`, `.bss` and the pushed word). `antt check` accepts it with no hole, and `antt-core` checks it again with no axiom:

```sh
export ANTT_CACHE_DIR=$(mktemp -d)
antt check src
antt-core --allow-native-ext nat,char,string --show RattleBaremetalRuntime.Boot.boot $ANTT_CACHE_DIR
```

With M6's `Isa` for a plug-in, the Core Machine's runs become the processor's (`runs-cm`), so `boot` holds on the Cortex-M33 too.

## What is tested, and how

`tests/qemu.py` boots the start code on QEMU's `mps2-an505` (a Cortex-M33). For each random layout, with `.data` and `.bss` from empty to a few hundred bytes, it expands the ops with the Cortex-M plug-in's mirror of `Expand.antt` and builds an image whose reset stub fills RAM with junk and the Core Machine's registers with garbage before jumping to the start code. `main` writes down `sp` and the word at `sp`, then returns as a Core Machine return does, or, in every other image, moves `sp` down and goes to the panic routine. The start code then calls `mask_interrupts` (the routine's instructions) and the hook, which writes down `sp`, the word at `sp` and PRIMASK, and writes RAM out. The script checks `.data`, `.bss`, `sp` and the link at `main` and at the hook, that PRIMASK is set at the hook, that `mask_interrupts`' link and answer are where it was called from, and that the rest of RAM is still junk. Then it writes `tests/src/Images.antt`: for each image, that the AnTT `ops`, expanded by the AnTT plug-in at that image's addresses, give exactly the bytes that ran, proved by `refl`.

- The committed file has 10 images (`--seed 1 --count 10`). Seeds 2 to 5 with 40 images each also booted.
- With `--rattle`, it also checks that the linker's start code ([`link/baremetal/start`](../../link/baremetal/start/README.md)) has each image's addresses and bytes. Seeds 1 to 5 passed that too.
- Deliberate bugs are caught: `.bss` one byte short, `.data` one byte long, loading from the wrong byte, and a panic routine that doesn't move `sp`. A changed byte in `Images.antt` fails its theorem.

## Not yet

- `report`, the last routine that the bare-metal claim's image may call. [`routines/`](routines/README.md) has `device_read`, `device_write`, `mask_interrupts` and `restore_interrupts`, and [`refinement/baremetal/chip`](../../refinement/baremetal/chip/README.md) joins the device routines and the start code into the chip's runs.
- Copying a word at a time. Byte copies keep the proof simple, and `.data` is small.
- `link/baremetal` putting the start code at the start of `.text`. [`link/baremetal/start`](../../link/baremetal/start/README.md) has its bytes, proved to be the expansions of `ops`, but `link/baremetal` still takes the reset handler as part of `.text`.

## Running

```sh
tests/qemu.py --seed 1 --count 10 --out tests/src/Images.antt   # needs clang, ld.lld, llvm-objcopy, qemu-system-arm
(cd tests && antt check src)
```
