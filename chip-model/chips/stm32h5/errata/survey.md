# ES0565 survey (Rev 9, November 2026)

Every limitation in ES0565, classified for the STM32H563 model. The status columns copy ES0565's Table 3 for revisions A, Z, X and W: **A** workaround available, **P** partial workaround, **N** no workaround, **–** not applicable, **A/–** fixed during the revision. Our board is revision **X**.

- **Scope**: *model* if it touches what phase 2 models (the M33 core without FPU, MPU or Secure state; flash and SRAM reads; RCC, PWR and FLASH_ACR; GPIO; TIM1; ADC1 regular conversions; one USART; NVIC, SCB and SysTick). *Later* if it touches a part that a later phase models. *Out* if the model has no such part, or the erratum is electrical or about timing that an untimed model cannot see. While a part is out of scope, the model makes it stuck, so a proof that relies on it fails instead of missing the erratum.
- **Kind** (decision 2 of the plan): an overlay must *add* behaviour. Each in-scope erratum is written as "may also do X" under a choice that only the affected revisions' profiles allow.
- **Status** of the reproducer on our board (plan, exit criterion 7) is filled in by WS4: *reproduced on rev X*, *not applicable to our rev*, or *intermittent*.

## In scope for phase 2

| Erratum | Part | What goes wrong (paraphrased) | A Z X W | Overlay (choice) | Rev X |
|---|---|---|---|---|---|
| 2.2.18 | FLASH, PWR | In VOS1 or VOS2, a read or fetch from flash may fail with an ECC double error, and the NMI is taken | A A – – | `flashReadFailsMidVos`: a flash read while PWR_VOSCR.VOS is VOS1 or VOS2, or while VCORE has not reached the range selected (the switch passes through them), may return any value, set FLASH_ECCDETR.ECCD and raise the NMI. Workaround token: run from flash only in VOS3 or VOS0, and change VOS3 to VOS0 from SRAM. **Proof demo for WS7.** | not applicable |
| 2.2.27 | RCC | Clearing PLL1PEN while PLL1P is SYSCLK is not refused (the guard acts on PLL1Q), and the system locks up | A A A A | `pll1pUnguarded`. Subsumed: RM0481 allows PLL1PEN to change only while PLL1 is off, and the model is stuck on any change to PLL1's setup while it runs, on every revision. Workaround: never clear PLL1PEN while SW = PLL1 | applies |
| 2.2.3 | RCC | HSE does not work as a crystal oscillator (bypass works) | N – – – | `hseOscillatorDead`. Subsumed on our board: it drives OSC_IN from ST-LINK's MCO (UM3115 10.1), so the model makes HSE crystal mode stuck | not applicable |
| 2.10.1 | TIM1 | Bidirectional break (BKBID, BK2BID) does not drive the pin low for pulses under two kernel clocks, nor for software breaks | N N N N | `breakPinMissesShortPulse`: in bidirectional mode, a break shorter than two kernel clocks, or a software break, may leave the BKIN pin undriven (the internal break still happens). The safety monitor must not rely on the pin | applies |
| 2.16.1 | USART | A glitch to 0 shorter than half a bit in the second half of the stop bit may corrupt the received data (not in synchronous slave mode) | – A A A | `rxStopBitGlitch`: an input event "glitch in stop bit" may corrupt the received byte, as `(d >> 1) \| 0x80` with no flag for an 8-bit frame without parity (measured by WS4 on rev X); `rxStopBitGlitchUnmeasured` (Z, W) and unmeasured configurations keep ES0565's wide reading. Workaround: a clean line or a filter. **Bench moment for WS7.** | applies |
| 2.16.5 | USART | With ONEBIT = 1, noise on the start bit still sets NE | N N N N | `noiseFlagWithOneBit`: NE may set on start-bit noise with ONEBIT = 1 | applies |
| 2.7.4 | ADC | The analog-watchdog output signal is also reset by the end of a conversion of a channel it does not guard | A A A A | `awdOutResetByUnguarded`, needed only if ADC_AWDy_OUT drives TIM1's break input. Workaround: guard every converted channel, or use only the rising edge. Subsumed in the model: the outputs reach only the timers' ETR inputs and PLAY, which the model leaves stuck | applies |
| 2.1.1 | Core | With the MPU on, a permission fault is reported instead of an unaligned UsageFault for an unaligned access to Device memory | N N N N | `permissionBeforeUnaligned` (a fault-priority choice). Phase 2 models no MPU, so the MPU-enabled case is stuck; the overlay comes with the MPU (phase 4) | applies |

## Later phases

| Erratum | Part | What goes wrong (paraphrased) | A Z X W | Why later |
|---|---|---|---|---|
| 2.2.9 | FLASH | During read-while-write in VOS0 or VOS1, zero-wait-state reads are limited to 32 MHz | A A – – | Flash programming and erasing are not modelled (stuck) |
| 2.2.33 | FLASH | The first program or erase after power-on or Standby blocks flash for about 120 µs and freezes the CPU | A A A A | As above; and the freeze is timing, which an untimed model shows only as a delay |
| 2.7.1, 2.7.2, 2.7.5 | ADC | Injected-context queue and injected-data errata | A A A A | Injected conversions are not modelled |
| 2.7.3, 2.7.6 | ADC | Dual-ADC modes | A A A A | Only ADC1 alone is modelled |
| 2.16.2 | USART | No DMA requests after clearing and setting DMAT | A A A A | DMA is not modelled |
| 2.16.4 | USART | Clearing ABREN during reception may corrupt data | A A A A | Auto baud rate is not modelled (ABREN = 1 is stuck) |
| 2.19.1, 2.19.2 | FDCAN | Edge-filtering desynchronization; Tx FIFO order | A A A A | FDCAN is optional, phase 4 |
| 2.2.4 | ICACHE | Refill from SRAM after an SRAM bus error | N N N N | ICACHE is not modelled |

## Out of scope

These touch parts the model leaves out (they stay stuck), or are electrical, security-boot or production matters.

| Errata | Part |
|---|---|
| 2.2.1, 2.2.17, 2.2.25 | LSE oscillator (electrical) |
| 2.2.2, 2.13.1–2.13.3, 2.2.20 | RTC, TAMP, backup domain |
| 2.2.5, 2.2.7, 2.12.1, 2.2.32, 2.11.1 | Standby and Stop modes, consumption |
| 2.2.6 | SRAM erase option bits |
| 2.2.8, 2.2.10, 2.2.12, 2.2.13, 2.2.19 | Product state, BOOT0 ESD, flash endurance (early samples, A and Z) |
| 2.2.11, 2.2.21, 2.2.23, 2.2.35, 2.2.36 | Debug and debug authentication |
| 2.2.14, 2.2.15, 2.2.16 | SRAM2 erase on backup reset; watchdog option bits |
| 2.2.22 | Flash bank layout of 1-Mbyte parts (our STM32H563ZI has 2 Mbytes) |
| 2.2.26, 2.2.28, 2.2.29, 2.2.31 | OCTOSPI, Ethernet and DAC clocks; secure ADC clock selection (TrustZone is off) |
| 2.2.30 | SoC ID in the discovery function |
| 2.2.34, 2.2.37–2.2.40 | TrustZone on FDCAN, STiRoT |
| 2.3.1 | PA1 input hysteresis (electrical, revision A) |
| 2.4.1, 2.4.2 | FMC |
| 2.5.1–2.5.12 | OCTOSPI |
| 2.6.1 | SDMMC |
| 2.8.1 | VREFBUF |
| 2.10.2 | TIM2 and TIM5 with USB SOF |
| 2.11.2–2.11.5 | LPTIM |
| 2.14.1–2.14.3 | I2C |
| 2.15.1–2.15.4 | I3C |
| 2.16.3 | USART smartcard mode (revision A) |
| 2.17.1, 2.17.2 | LPUART |
| 2.18.1–2.18.4 | SPI |
| 2.20.1 | USB |
| 2.21.1, 2.21.2 | UCPD |
| 2.22.1–2.22.11 | Ethernet |
| 2.23.1, 2.23.2 | HDMI-CEC |

Documentation errata (ES0565 Table 4: 2.2.24 Ethernet alternate functions, 2.4.3 FMC_SDCMR access, 2.9.1 SAES key loading) touch no modelled part.

## Picks for WS7

- **Proof demo: 2.2.18.** It affects A and Z only, so it is model work, not bench work. A clock-setup driver that runs from flash in VOS1 at 100 MHz fails its no-NMI proof on the A and Z profiles and passes on X and W. With the workaround, it passes on every profile, the union of all four included. Proved in [`Erratum2218.lean`](../lean/Stm32h5/Proofs/Erratum2218.lean); see the [README](../README.md#the-2218-proof-demo).
- **Bench moment: 2.16.1** on our revision X: a GPIO wired to the USART RX pin injects a glitch shorter than half a bit into the second half of the stop bit.
- **Safety-monitor tie-in: 2.10.1**, all revisions, no workaround: the PWM driver's proof must not depend on the BKIN pin being driven in bidirectional mode.
