# What the model claims

For the STM32H563 on a NUCLEO-H563ZI board, revision `r`: whatever the chip does in answer to a sequence of bus accesses, events on its pins and time passing, some run of the platform `Stm32h5.platform` under the profile of `r` does too, up to the first stuck state or failed assumption. The run has the same

- value for each load, and the same effect of each store on later loads,
- events on the pins the model drives (GPIO levels, USART frames and breaks, TIM1 outputs), in the same order,
- and interrupt-line levels whenever the bus is idle.

The same holds for the union profile `anyRevision` on every board of the four revisions, since `UnionCovers` lets a proof against the union stand for each. The core is not part of the claim yet: no Armv8-M model is committed (Map, below), so a proof about a program today runs it against the platform through Rattle's machine, or through the small core of the 2.2.18 demo.

Rows A1 to A12 below are the assumptions. `COVERAGE.md` lists what is modelled, what is stuck and where the model is looser or narrower than the manuals. `ERRATA.md` lists the errata of ES0565 that touch modelled parts and have no overlay.

## Main limits

- **Mostly not measured.** Every revision's profile is `manual`: built from ES0565 and RM0481, not yet checked against our board's revision X by enough validation records to call it `measured` (Levels of evidence). The bench has checked one erratum and the core's data-processing instructions, not the peripheral models.
- **Not free of errors.** The peripheral models are hand-written from RM0481, and the claim is false where one is wrong. Each entry of `desc/model.json` (what the HAL generator relies on) is proved of the model, which checks the description against the model but not the model against the chip.
- **One-sided.** The model allows runs that no chip has: delays without bound, any order of internal steps, any value where an erratum or the manual leaves one free. A program that meets a contract on the model meets it on the chip; two programs equal on the model need not be equal on the chip.
- **Untimed.** Nothing has a deadline. Oscillators, PLL1, VCORE, conversions and frames finish in a step of their own, after any delay. A property that needs a bound on time, such as "the PWM stops within 2 µs of a break", is outside the claim.
- **Silent on power, timing and side channels.** Consumption, electrical limits, EMC and leakage through timing are not modelled.
- **Ends where the model is stuck.** Every part, mode and register outside `COVERAGE.md` is stuck, and so is whatever RM0481 forbids. A proof that the machine is never stuck (`Machine.Live`) shows that the program stays inside the model.
- **Ends where an assumption fails.** The rows below are about the board and how it is used. A debugger, a different board or other option bytes end the claim.

## Map

| Layer | Where | State |
|---|---|---|
| Framework: profiles, trees, the bus-device interface, the machine, the interpreter | `framework/lean/Chip`, `framework/antt/Chip` | Done; four theorems proved in Lean and AnTT |
| Chip map and register descriptions | `chips/stm32h5/desc`, `lean/Stm32h5/Desc` | Generated from ST's SVD with RM0481's corrections; claims proved |
| Peripheral models | `chips/stm32h5/lean/Stm32h5/{Platform,Periph}` | Flash, SRAM, PWR (VOS), RCC, FLASH_ECCDETR, DBGMCU_IDCODE, GPIO A–I, USART2, USART3, TIM1, ADC1 |
| Revision profiles and errata overlays | `chips/stm32h5/lean/Stm32h5/{Config,Errata}.lean` | A, Z, X and W; seven ES0565 errata (`ERRATA.md`) |
| Armv8-M core | `tools/armspec` (oracle, local only) | The reference oracle builds from DDI0553; the proof model, NVIC, SCB and SysTick are not committed |
| AnTT | `chips/stm32h5/antt` (translated), `chips/stm32h5/glue` | Every Lean declaration that `lean2antt.txt` names is checked again in AnTT |

## Levels of evidence

A profile is held to one of two levels (`Chip.Evidence`):

- `manual`: from ST's and Arm's documents alone: RM0481, ES0565, PM0264, DDI0553 and the board's user manual UM3115.
- `measured`: also checked on a chip of that revision by validation records (`validation/records`), each cited by its SHA-256.

Every revision is `manual` today (`Stm32h5.Revision.evidence`). Our board's revision X becomes `measured` once records cover the modelled peripherals. The records so far:

| Record | Checks |
|---|---|
| `h563-revX/2026-12-20-6c97157c` | The bench stub's self-test |
| `h563-revX/2026-12-20-d524e40c` | 10,000 random data-processing sequences on the core, all equal to QEMU's results |
| `h563-revX/2026-12-20-9ae6fc9c`, `h563-revX/2026-12-20-127c4f5d` | ES0565 2.16.1 on USART: the form of the corruption that the `rxStopBitGlitch` overlay allows for 8-bit frames without parity |

A verdict names the revision or `anyRevision`, the level of each profile, and the records it rests on. Revisions A, Z and W stay `manual`: we have no board of them.

## What is proved

| Result | Where | Says |
|---|---|---|
| `ProfileMonotone` | `framework/*/Chip/Proofs/Monotone` | A larger profile only adds steps |
| `UnionCovers` | same | What holds under `anyRevision` holds under each revision |
| `SubsetMonotone` | `framework/*/Chip/Proofs/Subset` | Modelling more of the core or the platform never breaks a proof that the machine is never stuck |
| `InterpreterExact` | `framework/*/Chip/Proofs/Interp` | The interpreter takes exactly the machine's steps, so a run it finds is a run of the machine |
| `claims_hold` | `chips/stm32h5/lean/Stm32h5/Proofs/Model.lean` | Each of the 1,393 claims of `desc/model.json` holds of the platform on every profile |
| `plain_reset`, `step_plain`, `load_plain`, `store_plain`, `input_plain` | `chips/stm32h5/lean/Stm32h5/Proofs/Plain.lean` | Out of reset flash and SRAM answer as plain memory with the clocks settled (`plain`), and every step, input, load, and store outside RCC, PWR and FLASH keeps it; `load_flash`, `load_sram` and `store_sram` say what plain memory means. The Thumb core's chip in `rattle/` rests on these |
| The 2.2.18 demo | `chips/stm32h5/lean/Stm32h5/Proofs/Erratum2218.lean` | A clock setup in VOS1 from flash can raise the NMI on A and Z and cannot on X and W; the workaround cannot on any (chip README) |

The Lean builds fail if a proof uses an axiom beyond Lean's three (`Proofs/Proved`). AnTT checks the framework's four theorems in their own twin, and the 2.2.18 results and the `plain` lemmas (but `load_flash`, `load_sram` and `store_sram`, past antt's limit on one declaration) again through the library that `tools/lean2antt` translates. `claims_hold` is Lean only, since the register descriptions have no AnTT twin yet.

## Assumptions

### The board

- **A1.** The part is an STM32H563ZI (2 Mbytes of flash, 640 Kbytes of SRAM) whose DBGMCU_IDCODE reads DEV_ID 0x484 and the REV_ID of a revision in ES0565's table.
- **A2.** TrustZone is off (option bit TZEN = 0, as shipped). The core runs in Non-secure state and uses the Non-secure aliases of the peripherals. A board with TZEN = 1 is outside the claim.
- **A3.** HSE comes from ST-LINK's 8 MHz MCO in bypass mode, as UM3115 fits the board by default. The other option bytes are as shipped.
- **A4.** Supply, temperature and clock frequencies stay within the datasheet's limits (DS14258). The model's checks of wait states and VCORE only cover what RM0481 states as limits in software.

### Use

- **A5.** Nothing but the core accesses the bus: no debugger writes, no DMA, no second master.
- **A6.** The run starts at reset, or at a state that software reached from reset under these assumptions.
- **A7.** Register accesses are 32 bits wide unless `desc/model.json` lists other widths for that register; others are stuck, so a proof shows the program never makes them.
- **A8.** Signals from outside reach the chip as the model's inputs: a level on a pin's line, a whole frame or idle frame on a USART's RX pin, and the 12-bit code that a conversion of an ADC channel gives. A glitch within a frame is modelled only where an erratum names it (2.16.1); noise on an analog input is in the code that comes in.
- **A9.** A peripheral's own steps (a settled clock, a finished conversion, a sent frame) happen eventually but at no particular time, and in an order that the model may choose (Untimed, above).

### Documents

- **A10.** RM0481 Rev 5 and ES0565 Rev 9 describe the chip, except where ES0565 says otherwise. A later errata sheet may add errata, and `docs/sources.md` records which versions were read.
- **A11.** Where RM0481 forbids something, or says the hardware ignores or refuses it, a program never relies on what the chip then does. The model makes these cases stuck.
- **A12.** The errata in `ERRATA.md` that have no overlay do not occur in a run that the claim covers, because the program avoids their conditions or because the part they touch is stuck.
