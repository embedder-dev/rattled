# An interrupt on the chip

On the STM32H563 with exceptions ([`xchip`](../../model/source/chip/thumb/src/Exceptions.antt)), an interrupt gives the code it preempted its registers and `sp` back, and leaves memory as it was but for the stack below `sp` and what the handlers wrote. This is part B of the [proof about handlers](../handlers/README.md).

The registers come back as every instruction reads them (`Alike`), not equal as records: the frame holds each register modulo 2^32, and entry says nothing of the model's register numbers from 15 up. So the library also proves that an instruction does the same from registers that are `Alike`.

| Module | Says |
|---|---|
| `Alike` | `execute-alike`: an instruction that runs from one state runs from any that agrees on the registers and on the bytes it reads, reads and writes the same addresses, and leaves the two in agreement |
| `Steps` | `goes`: a step of the chip at an instruction that touches only memory is that instruction's effect, or a line pends, or a handler starts |
| `Processor` | The same against the simulation's processor. `may-alike`: if it may run the instruction, the chip may. `chip-alike`: each step of the chip there is the processor's step, or a line pends, or a handler starts |
| `Frame` | `entry-stacks`, `entry-keeps`: entry stacks the frame and changes no other byte. `pops-frame`: with the frame intact, the exception's return gives the registers back |
| `Veneer` | `Follows`: what a step of the chip in the veneer is, its own instruction or an interrupt, for the invariant of a whole run ([`interrupted`](../interrupted/README.md)). `veneer-steps`: the [veneer](../../../link/baremetal/program/src/veneer.rt), one instruction at a time. `veneer-returns`: its last one is the exception's return. `stage-kept`: a nested interrupt before any of them changes nothing that the veneer needs |
| `Handler` | `is-entry`: at the handler's first instruction, `IsEntry` holds, for a stack that ends where the veneer's saved words start. `comes-back`: from the handler's return by the core's convention, the core is back in the veneer |
| `Interrupt` | `gives-back`: the whole interrupt, with others nested in it. `begins`, `goes-on`, `resumes`, `handled` and `ends` are its steps, for the invariant of a run |

## What it takes as given

- The line's vector holds the veneer's address with the Thumb bit, and the veneer's code is in memory as the linker writes it (`HasVeneer`).
- The preempted code has 60 bytes of stack left, 36 for the frame and 24 for the veneer, and the veneer's `b.w` reaches the handler (`Fits`).
- The handler returns as the core's convention says, with PRIMASK as it found it. It and any handler nested in it write only below the veneer's saved words in the stack, or outside the stack where `wrote` allows, and never to the veneer (`Handles`, `IsApart`).

```
antt check src
```
