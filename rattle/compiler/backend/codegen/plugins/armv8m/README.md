# The Cortex-M plug-in

The Core Machine's plug-in for Armv8-M Mainline (Cortex-M33): Thumb-2, wide encodings, no IT blocks, integer only. `Expand` has `expand`, each op as Thumb-2 instructions from [`thumb/inst`](../../../thumb/inst/README.md), and `Plugin` has `thumb`, the Core Machine's `Plugin` on the Thumb core of [`refinement/armv8m`](../../../refinement/armv8m/README.md). `Simulate` proves that every expansion simulates its op: `simulates-landing` gives the run for each of the 26 ops, given `Lands`, the alignment of a write to `sp` and that a load or store ends at or below 2^32. The core's `Allowed` gives both (`lands`, `fits_below`), so `simulates : Simulates thumb` and `isa : Isa` follow. `Preempted` proves the same with an interrupt before any instruction of an expansion (`simulates-anyway`): one that raises `sp` has read all that it needs from below it first, and one that lowers `sp` does so before it writes there.

| Register | Is |
|---|---|
| `r0`–`r5` | `r0`–`r5` |
| `fp` | `r7` |
| `sp` | `sp` |
| scratch | `ip` (`r12`), and the flags |

`Keeps` says that r6, r8 to r11 and `lr` don't change: no expansion writes them. A call doesn't use `lr` either: it moves `sp` down a word, stores its link there (the address after the call, with the Thumb bit), then branches, and a return loads the word into `ip`, moves `sp` back up, sets the Thumb bit and does `bx ip`, so it goes to the word's `code_address` whatever its bit 0. So `link next = next + 1` and `code_address` clears bit 0, and `links_back` is proved.

`expand` gives `none` for what Arm calls UNPREDICTABLE (`sp` except in `mov`, as the base of `address`, `load` or `store`, as the target of `address` from `sp` itself, and as the target of `alu_imm` `add` or `sub`; `alu_pair` or `multiply_wide` into one register), for a 64-bit load or store or extend, for `popcount`, which is a routine's, and for a branch that doesn't reach. A call reaches anywhere below 2^32: past `b.w`'s 16 MiB, as from flash to SRAM, it puts its target in `ip` with `movw` and `movt` and goes there as `call_register` does (`long_jump`), and `simulates-call` proves both ways.

[`emit/`](emit/README.md) has `expand` as Rattle code, proved to give `expansion_bytes`.

## What is tested, and how

Proved: `Keeps`' laws, `links_back`, and that each op's expansion runs on the Thumb core's `chip` to a state where the op has been performed (`Simulate`, with `Straight`, `Stack`, `Offsets` and `Memory` for its parts). `isa` has no axioms (`antt-core --show RattleArmv8m.Simulate.isa`). `simulates-landing` takes each op's `Lands`: a write to `sp` stays word aligned, and a load or store ends at or below 2^32, which the Thumb model needs because it clears `sp`'s low two bits and wraps each address. `allowed-lands` gets them from the core's `Allowed`. `Atomic` proves that a load or a store with no offset, run as an atomic access, is one instruction of the core (`simulates-atomic`).

A sequentially consistent store is a plain `str` too, with no barrier. That is enough for one thread on one core, whose own accesses the core keeps in order, and it's all that the claim covers: a second core, or a DMA that has to see two stores in order, needs a `dmb`.

`tests/qemu.py` checks the expansions on QEMU, so that the model the proofs run on and the bytes they are about agree with a Cortex-M33. It draws random ops and starting states, writes each expansion as assembly (a mirror of `src/Expand.antt`), assembles them into one bare-metal image for QEMU's `mps2-an505` (a Cortex-M33, Secure state, code at `0x10000000`), runs it, and compares the Core Machine registers, `sp` and the word a call pushes, a 64-byte memory window and the path taken with what the core machine's `Words` says (through its `tests/words.py`). Then it writes `tests/src/Expansions.antt`: for each case, that the AnTT `expansion_bytes` gives exactly the bytes that ran, proved by `refl`. So the AnTT `expand` is tied to the bytes that QEMU ran.

- The committed file has 200 cases (`--seed 1 --count 200`). Runs with seeds 1 to 5 and 1,000 cases each passed on QEMU 8.2.2.
- A call or return that moves `sp` by 8, or pushes a link 2 bytes off, fails the run.
- `wfi` runs with PendSV pending under PRIMASK, set up before the cases: it is never taken, but it wakes every `wfi` at once, as Arm says it must. Without it the first `wfi` sleeps until QEMU's time limit.
- Deliberate bugs are caught: a wrong condition in `set`, no copy to `ip` when `alu_pair`'s low destination is its high source, and a shift by the whole register instead of its low 5 bits.
- `tests/src/Edges.antt` covers what QEMU doesn't reach: branches beyond `b<c>.w`'s 1 MiB, targets out of reach, calls between flash and SRAM, and refused ops.

Not tested on QEMU: `sp` as an operand of other ops (the harness keeps its own stack; `alu_imm` on `sp` is in `Edges.antt`), `trap` (it faults, as it should), and far branches (by `refl` only). QEMU is not the silicon: the bench runs in [`validation/`](../../../../../../validation/README.md) check that.

## Running

```
tests/qemu.py --seed 1 --count 200 --out tests/src/Expansions.antt
(cd tests && antt check src)
```

It needs clang and ld.lld (LLVM 14 or later), llvm-objcopy and qemu-system-arm.
