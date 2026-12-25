# Errata that are left out

For the STM32H563, from ES0565 Rev 9. [`errata/survey.md`](../chips/stm32h5/errata/survey.md) classifies every erratum; the [chip README](../chips/stm32h5/README.md#errata) has the overlays. An overlay adds behaviour under a choice that only the affected revisions' profiles allow, so that `ProfileMonotone` and `UnionCovers` hold. This file lists the rest: errata that touch a modelled part but have no overlay of their own, and why a proof still covers them.

## Subsumed: the model is stuck before the erratum can show

| Erratum | Revisions | Why no overlay is needed |
|---|---|---|
| 2.2.27, clearing PLL1PEN while PLL1's P output is the system clock is not refused | A, Z, X, W | Any change to PLL1's setup while it runs is stuck on every revision, as RM0481 forbids it. A proof shows the program never does it, which is the workaround |
| 2.2.3, HSE does not work as a crystal oscillator | A | HSE crystal mode is stuck: the board drives OSC_IN from ST-LINK (CLAIM A3) |
| 2.7.4, the analog watchdog output is reset by a conversion of a channel it does not guard | A, Z, X, W | The watchdog outputs reach only the timers' ETR inputs and PLAY, and TIM1's ETR and PLAY are stuck |

Each keeps its choice (`Stm32h5.Choice`) and its entry in `desc/errata.json`, so that WS5's HAL generator carries the workaround as a token, and an overlay can be written if the part it waits on is modelled.

## Waiting on a part that a later phase models

| Erratum | Revisions | Part | Waits on |
|---|---|---|---|
| 2.1.1, with the MPU on, a permission fault is reported before an unaligned UsageFault for Device memory | A, Z, X, W | Core | The MPU (phase 4). Until then the MPU is stuck; the overlay will be `permissionBeforeUnaligned` |
| 2.2.9, flash read-while-write in VOS0 or VOS1 limits zero-wait-state reads | A, Z | FLASH | Flash programming |
| 2.2.33, the first program or erase after power-on blocks flash for a while | A, Z, X, W | FLASH | Flash programming; the freeze is a delay, which the untimed model already allows |
| 2.7.1, 2.7.2, 2.7.5 | A, Z, X, W | ADC | Injected conversions |
| 2.7.3, 2.7.6 | A, Z, X, W | ADC | Dual mode |
| 2.16.2, no DMA requests after DMAT is cleared and set | A, Z, X, W | USART | DMA |
| 2.16.4, clearing ABREN during reception may corrupt data | A, Z, X, W | USART | Auto baud rate |
| 2.2.4, ICACHE refill after an SRAM bus error | A, Z, X, W | ICACHE | ICACHE |

Each touches a mode or part that is stuck today, so a program that the model covers never meets it. The survey lists the errata of parts the model leaves out for good (electrical errata, the low-power modes, and peripherals outside the showcase); they are stuck in the same way.

## Not surveyed yet

- **Arm's Cortex-M33 errata.** The core's own errata notice (Arm's SDEN for the M33 revision in the H563) has not been read. It comes with the core profile, and its errata that touch the modelled instructions or exception entry become overlays like ST's.
- **Later errata sheets.** An erratum that ST publishes after ES0565 Rev 9 is outside the claim until `docs/sources.md` records the new revision and the survey covers it (CLAIM A10).
