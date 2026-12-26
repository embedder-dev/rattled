# The STM32H563 with the Thumb core

The chip that the bare-metal claim (`refinement/baremetal/claim`) is about: the STM32H5 of [`chip-model/chips/stm32h5`](../../../../../../../../chip-model/chips/stm32h5) with the Cortex-M33 core of [`refinement/armv8m`](../../../../armv8m), as a `Chip`, and the processor's view of it that the composition needs ([`docs/backend/baremetal-claim.md`](../../../../../../../../docs/backend/baremetal-claim.md)).

| File | What it has |
|---|---|
| [`src/Memory.antt`](src/Memory.antt) | Flash and SRAM as native tests (`readable_mem`, `writable_mem`), equal to the Lean model's `readableMem` and `writableMem`, and `ready`: which bytes the H5 answers as plain memory in a state |
| [`src/Chip.antt`](src/Chip.antt) | The chip's states, steps and states out of reset, `chip rev`, and `view` |
| [`src/View.antt`](src/View.antt) | `as_processor`, `progress-ready` and `progress`: the chip's steps and the processor's agree wherever the rights cover only memory |
| [`src/Plain.antt`](src/Plain.antt) | `Plain`, from the Lean model: it holds out of reset, every step that writes none of RCC, PWR and FLASH keeps it, and from it each step of the processor is one of the chip |
| [`src/Model.antt`](src/Model.antt) | `model rev`, the device model that a program on the chip is proved against, and `tracked`: every run of the chip keeps its devices where the model, after the run's accesses, says they may be |
| [`src/Nvic.antt`](src/Nvic.antt) | Instructions that read or write the NVIC's registers (`NvicStep`), and `xmodel rev`, the H5's device model joined with the NVIC machine of `logic/baremetal/interrupts`, with the proofs that steps keep it tracking the devices |
| [`src/Exceptions.antt`](src/Exceptions.antt) | `xchip rev`, the chip with exception entry and return and the NVIC, and that a run with neither is one of `chip rev` (`quiet`), the device model allows its accesses (`xtracked`, `xallowed`, `xrefused`), and plain states stay plain (`xstep-plain`) |
| [`src/ExceptionsExample.antt`](src/ExceptionsExample.antt) | An entry and return computed: the frame's alignment word, the stacked xPSR, the USART3 vector's address, and every stacked register, the flags and the stack pointer back after the return; which lines may be taken with PRIMASK set and clear; and the NVIC's registers: ISER and ISPR writes that let IRQ60 be taken, ICPR, STIR and an IPR byte |
| [`src/Protocol.antt`](src/Protocol.antt) | `Protocol rev` and `no_faults`: a program whose accesses keep to a protocol never faults on `xmodel rev`; and bridges from the Lean model's `Total` and `Ensures` to the protocol's fields |
| [`src/ProtocolExample.antt`](src/ProtocolExample.antt) | A protocol that allows only reads of DBGMCU_IDCODE, met from Lean's `State.load_idcode`, so no number of them faults |
| [`src/Example.antt`](src/Example.antt) | A step computed out of reset: `ldr.w r0, [r1]` reads RCC_CR's reset value as the step's one access |

## The chip

A state is the core's registers and bytes (`Cpu Registers`, as the processor has them) and the devices' state, which is that of the device machine `h5 rev` (`ChipBridge.H5`). Memory is the core's bytes: flash (0x0800_0000 to 0x0820_0000) and SRAM1 to SRAM3 (0x2000_0000 to 0x200A_0000). The H5 model answers flash's bytes as plain memory while flash is clocked, its wait states fit the clock and no VOS range or change lets ES0565 2.2.18 fail a read (`State.flashOk`), and SRAM's while the SRAMs are clocked (`State.sramOk`), whatever flash's state. `Memory.ready` says which, byte by byte, so code in SRAM runs while a VOS change is pending, as 2.2.18's workaround needs. `State.memOk` is both. The Lean lemmas `load_flash`, `load_sram` and `store_sram` in [`Proofs/Plain.lean`](../../../../../../../../chip-model/chips/stm32h5/lean/Stm32h5/Proofs/Plain.lean) show it. They stay in Lean: their translations are past antt's limit on one declaration's size.

One step of the chip (`Step`) is:

1. any number of the devices' own steps, inputs and outputs (`Idle`), each one a state that the device machine's `after` lists. They are not accesses, so the claim doesn't see them;
2. then one instruction whose bytes are memory (`Fetch`), and which is one of the following. Every byte of memory that it fetches, reads or writes must be ready (`core_ready`):
   - `memory`: its reads are memory and its writes SRAM. It makes no access, and the devices don't change;
   - `load`: its one read is a naturally sized load of a device address that the machine owns and doesn't refuse. The device answers `value`, which the core reads as though memory held it, and the step's access is `device_read address size value`;
   - `store`: likewise for one store, with the bytes it stores as `value`, and the access `device_write address size value`.

Anything else, such as a store to flash, a load of an unclocked peripheral or an access that straddles memory and a device, has no step: the chip model has nothing to say about it, and a proof that reaches one fails.

Out of reset (`Resets`), the devices are as `h5 rev` resets them, flash holds what was flashed (other bytes hold anything), and the core is as Armv8-M's reset leaves it with the vector table at 0x0800_0000, the H5's boot address with TrustZone off and the option bytes as shipped: SP from the table's first word, PC from its second, which must have bit 0 set, and LR all ones. The other registers and SRAM hold anything. With its exceptions the chip also starts with none pending or active, no access made, and PRIMASK clear, as Armv8-M's reset leaves it (`XResets`).

## The processor's view

`view s` is the core's part. With `InMemory readable writable` (the plain rights read only memory and write only SRAM), and the processor's image decoding as the core's bytes at the program counter (`decode (code_bytes image) pc ≡ decode s.cpu.bytes pc`):

- `as_processor`: if the processor may run an instruction, every step of the chip makes no access and is the processor's step. A load or store of a device would need rights over a device address, and no memory byte is a device's (`device_of_readableMem` in Lean, `memory-not-device` here).
- `progress-ready`: if the image's code is memory, and every byte that the code and the rights cover is ready, each step of the processor is a step of the chip that makes no access and leaves the devices alone. With code and data in SRAM, `ready-of-sram` gives that from `State.sramOk` alone. `progress` takes `memOk` instead, and `progress-plain` takes `Plain`.

## Plain

`Plain s` is chip-model's `State.plain`: `memOk`, and nothing that the clock tree settles on its own pending (each oscillator and PLL1 ready exactly when on, the HSI divider in effect, the clock switch done, VCORE at the range selected). chip-model proves in Lean that every tree of the platform keeps it: its steps, inputs, loads, and stores outside RCC, PWR and FLASH. `ensures-results` turns such a proof, translated, into one about every way the tree ends under the revision's profile, which is what the device machine's `after` lists. So:

- `reset-plain`: every state out of reset is plain;
- `step-plain`: every step whose writes leave the clock registers alone (`LeavesClocks`) keeps it.

Until a driver writes RCC, PWR or FLASH, then, the start code and `main` run on the processor exactly. A driver that changes the clocks needs its own argument that `memOk` comes back, which is chip-model's driver proof (`Proofs/Driver.lean`) carried over.

## The device model

The device machine `h5 rev` takes the devices' own steps, inputs and outputs as events, but the claim's trace shows only accesses. So the model that a program on the chip is proved against is `model rev = drifting (h5 rev)` ([`ChipBridge.Drift`](../src/Drift.antt)): its state is the set of states that the devices may be in at the last access, and before each access they may have idled from any of them. A read answers any value that such a state gives, and an access is refused when such a state refuses it.

`tracked` proves, by induction on `RunsTo`, that after every run of the chip from reset some state in `possible (model rev) accesses` leads to the devices' state by idling. So:

- `allowed`: the model allows every run's accesses, which is the chip model's premise in [`docs/backend/baremetal-claim.md`](../../../../../../../../docs/backend/baremetal-claim.md), that the devices answer as the device model allows;
- `refused`: a read that the devices would refuse after a run is one that the model faults on, so a program verified never to fault never meets one. `ChipBridge.Drift` has the same for writes (`refused_write-tracked`) and interrupt lines (`raised-tracked`).

## Exceptions

`xchip rev` is `chip rev` with the Cortex-M33's exceptions, after Arm's pseudocode for entry and return (DDI0553), Non-secure only (TrustZone off), with no floating-point context and the main stack only. Its state adds the handlers that have started and not returned (`logic/baremetal/interrupts`' `Frame`s, innermost first), the pending lines, and the device accesses so far, from which its NVIC functions read enable bits and priorities (`h5_nvic`: IRQ0 to IRQ130, four priority bits, the NMI as line 0x10000). A step is one of:

- `runs`: a step of `chip rev`;
- `pends`: the H5 raises a line, which stays pending until its handler starts;
- `enters`: a pending line that may preempt, under the semantics' rule (`may_take_in`: not active, a level above the core's, and the NMI, or enabled while PRIMASK is clear), starts its handler. With flash and SRAM plain, the core stacks r0 to r3, r12, lr, the return address and xPSR below the main stack pointer, skipping a word to keep the frame 8-byte aligned and recording that in xPSR bit 9. lr becomes EXC_RETURN (0xFFFFFFB8 from thread mode, 0xFFFFFFB0 from a handler), the program counter the vector at 0x08000000 + 4 × the exception number, and r0 to r3, r12 and the flags may hold anything; PRIMASK stays as it was. The frame must be in SRAM and the vector in memory with bit 0 set;
- `nvic`: an instruction whose one access is a load or store of the NVIC's registers (ISER, ICER, ISPR, ICPR, IABR, IPR, STIR), which the H5 doesn't own. A read may give any value, as `nvic_machine` answers; a write is added to the accesses, so it may enable or disable lines and set priorities, and ISPR and STIR writes pend lines while ICPR writes clear them (`pending_from`);
- `returns`: in a handler, `bx` or `pop` with the program counter loads the EXC_RETURN that names the preempted context's mode, and the core pops the frame back. The frame must be in SRAM, its return address halfword aligned, EPSR.T set and IPSR the preempted context's.

Anything else that silicon would fault on has no step. Tail-chaining and late arrival are timing: a return followed by an entry, or the more urgent line's entry first.

What it keeps:

- `quiet`: a run that takes no exception and makes no access of the NVIC (`extras run ≡ 0`) is a run of `chip rev` with the same accesses, so everything proved of `chip rev` holds of it;
- `xtracked`: every run's devices are where the device model says they may be, as `tracked` says for `chip rev`. That model is `xmodel rev = join (model rev) (nvic_machine h5_nvic)`: an access goes to the H5's cloud when the H5 owns it and to the NVIC's machine otherwise. So the model allows every run's accesses (`xallowed`), and a read that the devices refuse is one that it faults on (`xrefused`);
- `keeps-accesses` and `xstep-plain`.

## Protocols

`RulesOutFaults` asks that no access a claim allows faults on the device model, which for this chip is `xmodel rev`: the H5's clouds joined with the NVIC. A driver's claim usually allows accesses step by step, each one given what came before. `Protocol rev` puts that in the H5's terms:

- `Bus`, `start`, `ok` and `track`: a record of what the program has done, the accesses it allows next, and how each one changes the record. `all_ok rev P b events` says that every access of `events` keeps to it from `b` on;
- `Inv`: a proposition on the H5's Lean state and the record. It holds after a power-on reset, and the H5's own steps and inputs keep it (`inv_step`, `inv_input`);
- for each access that `ok` allows: the H5 owns it, its load (and a write's store) can't get stuck in a state where `Inv` holds (`read_safe`, `write_safe`), and each way that it ends leaves `Inv` holding of the next record (`read_keeps`, `write_keeps`). `ok` allows nothing else.

`no_faults rev P events` proves `accesses_fault (of_machine (xmodel rev)) [] events ≡ false` whenever `all_ok rev P P.start events`. The proof keeps every cloud of `possible (xmodel rev) seen` non-empty and every state near it (idled from it) in `Inv` of the record after `seen`. So a protocol never meets the clouds, the drift or the NVIC.

The fields speak of the platform's trees. `load-free` and `store-free` give `may_stick ≡ false` from Lean's `Total` of the load or store, and `step-ensured`, `input-ensured`, `load-ensured` and `store-ensured` give a property of every way a tree ends from Lean's `Ensures`. chip-model's [`Proofs/Steady.lean`](../../../../../../../../chip-model/chips/stm32h5/lean/Stm32h5/Proofs/Steady.lean) and [`Proofs/Access.lean`](../../../../../../../../chip-model/chips/stm32h5/lean/Stm32h5/Proofs/Access.lean) have the facts a GPIO and USART driver needs: the steps, inputs and loads keep each port's configuration, each USART's, and a set TXE; and how RCC enable, IDCODE, GPIO MODER and AFR, and USART3 ISR, RDR, BRR, CR1 and TDR accesses end.

## Not yet

- SysTick, PendSV, SVCall, the SCB, BASEPRI, faults as exceptions, and the process stack.
- NVIC reads answer anything rather than the registers' values, which over-approximates them; IABR and the NVIC's own pending bits aren't read back.

## Checking it

With the chip models staged in `build/chip-model` as [`../README.md`](../README.md) says, run in `rattle/`:

```bash
(cd compiler/backend/refinement/model/source/chip/thumb && antt check .)
```

Bazel checks it as `//compiler/backend/refinement/model/source/chip/thumb`.
