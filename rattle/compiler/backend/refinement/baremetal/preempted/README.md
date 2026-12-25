# The bare-metal routines under interrupts

`mask_interrupts`, `restore_interrupts`, `device_read` and `device_write` on the STM32H563 with exceptions ([`xchip`](../../model/source/chip/thumb/src/Exceptions.antt)), where an interrupt may come before any of their instructions, and a device access may be of the NVIC's registers. This is part D of the [proof about handlers](../handlers/README.md).

Each routine has one instruction that the rest of the chip can see, its act: it sets PRIMASK, or accesses a device. The act settles the routine's answer. MIR's core makes the call's request and gets its reply there, and does nothing at the other instructions.

| Module | Says |
|---|---|
| `Follows` | `follows`: from a routine's [script](../h5/src/Script.antt), what each step of the chip does from every state that a handler may have left (`Disturbed`). A step is an intervention (a line pends, or a handler starts), one of the routine's other instructions, or its act. `resumed-disturbed`: a whole interrupt ([`Resumed`](../exception/src/Interrupt.antt)) leaves the routine's core `Disturbed` from the same undisturbed one |
| `Routines` | `mask-follows`, `restore-follows`, `read-follows` and `write-follows`: the four routines, with what each act may be (`MaskActs`, `RestoreActs`, `ReadActs`, `WriteActs`) and the undisturbed core at the return (`Answered`), to which the `-returns` lemmas of [`h5`](../h5/README.md)'s `Convention` apply |
| `Access` | `load-goes`, `store-goes`: a step of the chip at a load or store of a device or of the NVIC is that access, or an intervention |
| `Pending` | `core-pending`: an access of the H5's own devices leaves the NVIC's pending lines |
| `Replies` | A call's request and its reply as two steps of MIR's core with handlers (`calls-and-goes`) |
| `Matches` | `Matches`: the chip and MIR's core have the same PRIMASK, active handlers, pending lines and accesses. It is kept by a reply (`replies-match`), an instruction that isn't an act (`works-match`), a line that pends (`pends-match`), and a handler's start and return (`enters-match`, `returns-match`). `enters-allowed`: MIR's core may start the handler that the chip starts |
| `Calls` | `mask-answers`, `restore-answers`, `read-answers` and `write-answers`: at the act, MIR's core takes the request and the reply with the routine's answer, and `Matches` holds afterwards |

## What a handler may change

`Disturbed low kept c d` compares the chip's core `d` with `c`, the core of the same routine with no interrupts. The registers agree as instructions read them (`Alike`), and so does every byte in `kept` that is below the stack's start `low` or at `sp` and up. An interrupt overwrites the stack below `sp`. That matters at the end of a routine, whose return pops the link and then has two instructions left: the link's word may be gone by then, and no instruction reads it again. A script shows that by reading only from `sp` up.

## What it takes as given

- A handler returns with PRIMASK as it found it. `mask_interrupts` reads PRIMASK and sets it two instructions later, so it would answer wrongly if a handler in between changed it.
- The call's frame is in SRAM, apart from the routine's code (`Called`). No handler writes to either, and the code is outside the stack or above the frame (`Keeps`).
- For `read-answers`, the device model allows the accesses that the chip has made (`has_any (possible …)`), as `xallowed` says of every run.

```
antt check src
```
