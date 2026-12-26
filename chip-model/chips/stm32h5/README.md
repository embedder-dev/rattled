# STM32H563

The STM32H563ZI on a NUCLEO-H563ZI board, as a platform of the [chip framework](../../framework/README.md): its memories, its registers, and the behaviour of the peripherals modelled so far. Our board is revision X (REV_ID 0x1007); revisions A, Z, X and W are each a profile.

## What is modelled

| Part | Model | Source |
|---|---|---|
| Flash (2 Mbytes at 0x0800_0000) | Reads, with the wait states FLASH_ACR.LATENCY must give for the AHB clock and VCORE range; programming is stuck | RM0481 7.3.4, Table 48 |
| SRAM1–3 (640 Kbytes at 0x2000_0000) | Reads and writes, behind their RCC clock gates | RM0481 2.3.3 |
| PWR | VOS selection; VCORE settles in a later step; VOSRDY, ACTVOS and ACTVOSRDY read from it | RM0481 10.7, 10.11.5–6 |
| RCC | HSI (with its divider), CSI, HSE in bypass from ST-LINK's 8 MHz MCO, PLL1 (P output), the system clock switch, the AHB prescaler, clock gates | RM0481 11.8, UM3115 10.1 |
| FLASH_ECCDETR | Double-ECC errors: ECCD, cleared by writing 1, raises the NMI | RM0481 7.11.42 |
| DBGMCU_IDCODE | REV_ID of the revision, DEV_ID 0x484 | RM0481 66.12.4 |
| GPIO A–I | Input, output (push-pull, open drain) and analog modes; ODR, BSRR, BRR; each change of a driven level is an event, and levels on the lines come in as inputs. Alternate functions other than those of modelled peripherals (`Gpio.afPins`: USART2 on PD5/PD6, USART3 on PD8/PD9, TIM1 CH1–CH4 and BKIN on PE9/PE11/PE13/PE14/PE15) and the debug pins reset leaves in them, LCKR and sub-word accesses are stuck | RM0481 13.3–13.4 |
| USART2, USART3 | Asynchronous mode with the FIFO off: 7 to 9 data bits, parity, 1 or 2 stop bits, oversampling by 16 or 8, ONEBIT, OVRDIS, character match, every interrupt of that mode. Frames out are events on the TX pin and frames in arrive whole on the RX pin, each only while the pin is on AF7; with RE set and the RX pin elsewhere, any frame may arrive (an analog or output pin reads 0, a break). The FIFO, synchronous, smartcard, IrDA, LIN, mute, Modbus, flow control, driver enable, DMA, auto baud rate and receiver timeout are stuck, and so is changing a locked field while UE = 1, writing TDR while TXE = 0, or clearing TE mid-frame | RM0481 56 |
| TIM1 | Edge-aligned up-counting PWM: channels 1–4 in frozen, forced or PWM mode 1/2 with preload; MOE, OSSI, OSSR, AOE and the idle levels; BKIN with polarity, filter, bidirectional mode and disarming; software breaks; LOCK; update, compare and break interrupts. Outputs are events on the channel pins (a level, a PWM shape, or released to GPIO); updates and compare matches are steps. Complementary outputs, input capture, other counting and compare modes, slave and encoder modes, break2, comparator break sources and DMA are stuck | RM0481 43 |
| ADC1, ADC common | Regular conversions on software trigger: deep power-down, the regulator, calibration, ADEN/ADDIS, single and continuous sequences of up to 16 ranks of channels 0–15, resolution and alignment, overrun with OVRMOD, analog watchdog 1 and the interrupts of that mode; CCR's clock mode and prescaler. A channel converts to the 12-bit code last given for it as an input; calibration, ADRDY, each conversion and each stop are steps. Injected conversions, hardware triggers, discontinuous mode, oversampling, offsets, differential inputs, the internal channels, watchdogs 2 and 3, DMA and dual modes are stuck, and so is what RM0481 28.4.10 forbids (configuration writes while ADSTART = 1, ADSTART before ADRDY, ADCAL with ADEN = 1) | RM0481 28 |

The model is untimed: oscillators, PLL1, the clock switch and VCORE each settle in a step of the platform's own, in any order and after any delay. Whatever RM0481 forbids, or says the hardware refuses, is stuck, so a driver proved against the model never does it: changing PLL1's setup while it runs, stopping a clock in use, running the AHB clock faster than VCORE or the flash wait states allow, sub-word register accesses. Turning on parts outside the model (HSI48, PLL2, PLL3, the clock security system, an HSE crystal, which the board does not fit by default) is stuck too.

TrustZone is off (TZEN = 0): addresses are the Non-secure aliases and the core runs in Non-secure state only.

## Errata

[errata/survey.md](errata/survey.md) classifies every ES0565 erratum. Those that touch the parts above:

| Erratum | Choice | In the model |
|---|---|---|
| 2.2.18 | `flashReadFailsMidVos` (A, Z) | While VOS1 or VOS2 is selected, or VCORE has not reached the range selected, a flash read may return any value, set ECCD and raise the NMI. Proof demo below |
| 2.2.27 | `pll1pUnguarded` (all) | Subsumed: any change to PLL1's setup while it runs is already stuck on every revision |
| 2.2.3 | `hseOscillatorDead` (A) | Subsumed on this board: the HSE crystal mode is stuck, since the board drives OSC_IN from ST-LINK |
| 2.7.4 | `awdOutResetByUnguarded` (all) | Subsumed: the ADC_AWDy_OUT signals reach only the timers' ETR inputs and PLAY, and both TIM1's ETR (SMCR, AF1.ETRSEL, OCxCE) and PLAY are stuck |
| 2.10.1 | `breakPinMissesShortPulse` (all) | In bidirectional break mode, any break (the model cannot tell a short one) may leave BKIN undriven; the break itself still happens |
| 2.16.1 | `rxStopBitGlitch` (Z, X, W), `rxStopBitGlitchUnmeasured` (Z, W) | After a glitch in the second half of a stop bit, an 8-bit frame without parity may be received as `(d >> 1) \| 0x80` with no error flag, and the next frame is unharmed: what the bench measured on revision X. Elsewhere (other word lengths, parity, a frame with its own error, and every frame on Z and W) the overlay keeps ES0565's wide reading: that frame and the next may be received with any data and any of NE, FE and PE, the next may be lost, and a frame never sent may arrive |
| 2.16.5 | `noiseFlagWithOneBit` (all) | With ONEBIT = 1, start-bit noise may set NE |

## The 2.2.18 proof demo

ES0565 2.2.18 lets a flash read fail while VCORE is in, or passing through, VOS1 or VOS2, on revisions A and Z. The demo runs two clock-setup drivers (`lean/Stm32h5/Demo/Driver.lean`) on a core that fetches each instruction from flash or SRAM and then writes or polls one register. The property proved is that the NMI never comes, which in this model means FLASH_ECCDETR.ECCD is never set. `lean/Stm32h5/Proofs/Erratum2218.lean` has the results:

| Theorem | Says |
|---|---|
| `noNmi_of_never` | On a profile where flash reads never fail mid-VOS, no core and no driver ever sets ECCD |
| `vos1At100_noNmi` | So `vos1At100`, which runs from flash at 100 MHz in VOS1, passes on revisions X and W |
| `vos1At100_nmi_a`, `vos1At100_nmi_z` | It fails on A and on Z: a run selects VOS1 and its next fetch from flash fails |
| `vos0At248_noNmi` | `vos0At248`, which keeps to the workaround (VOS3 to VOS0 from SRAM, back to flash only once ACTVOSRDY reads 1), passes on every profile, so on each revision and on their union |
| `vos1At100_finishes`, `vos0At248_finishes` | Neither pass is vacuous: each driver has a run that passes its last instruction at its target clock |

The workaround proof does not trace one run. `Proofs/Driver.lean` turns a certificate, checked by `decide`, into an invariant that holds through every step of the machine, including late device writes, the platform's own steps and events from outside. The certificate names the instructions that may run while VCORE is unsettled, and checks that none of them is fetched from flash, that PWR_VOSCR is only ever written with VOS0, and that the window ends only at a poll of ACTVOSRDY. `Proofs/Frame.lean` has what each answer of the platform can change (a USART or GPIO access, step or input changes only its own block, never VCORE, FLASH_ECCDETR or PWR_VOSCR), and `Proofs/Proved.lean` fails the build if any of it uses more than Lean's standard axioms.

## In AnTT

Nothing of the H5 is written twice. [`tools/lean2antt`](../../tools/lean2antt/README.md) translates the Lean model to the AnTT library `Stm32h5Lean` in `antt/`, with what it uses of Lean's core, and AnTT checks every declaration again. [`lean2antt.txt`](lean2antt.txt) lists what it takes: the platform, the profiles, reset, the frame lemmas and the 2.2.18 results, so the workaround proof holds in AnTT too. Only the two `_finishes` runs stay in Lean alone, since the translator takes ten minutes on each. CI translates again and fails if `antt/src` differs.

[`glue/`](glue) turns `Stm32h5Lean`'s platform into the framework's `Platform`, with numbers for words and the framework's trees, and has runs checked by computing them. It reads the translator's twins over native arithmetic (`platform-nat` and the like, each with a proof that it equals the original), since Lean's own clauses count in unary.

## Layout

| Path | Contents |
|---|---|
| `desc/select.txt`, `desc/overrides.json` | Which peripherals of ST's SVD to describe, and the corrections RM0481 makes to it |
| `desc/registers.json` | The reviewed register descriptions (generated; `desc/regen.sh --svd` remakes it) |
| `lean/Stm32h5/Desc/Registers.lean` | The same in Lean: a namespace per peripheral with each register, field and address (generated; `desc/regen.sh`) |
| `desc/model.json` | What the model does that the SVD can't say, for the HAL generator: which registers it answers and which only read, access widths, what BSRR and BRR do to ODR, what write-only fields read as, named field values (such as the clock switch's sources, PLL1's source and ranges, and the VOS ranges), which RCC, PWR and FLASH registers read back what is written, and which enable bit gates each modelled peripheral's clock. It covers GPIO, RCC, PWR, FLASH, USART2, USART3 and ADC1 so far; TIM1 comes with the motor demo. `desc/regen.sh` merges it into `registers.json` |
| `lean/Stm32h5/Desc/Model.lean`, `lean/Stm32h5/Proofs/Model.lean` | Each entry of `model.json` as a `Chip.Desc.Claim` (generated), and the proof that every one holds of the platform on every profile, so a wrong entry fails the build. The proofs per peripheral are in `Proofs/Model/` |
| `lean/Stm32h5/Config.lean` | Choices, revisions and their profiles |
| `lean/Stm32h5/Errata.lean`, `desc/errata.json` | Each erratum overlay's ES0565 section, peripherals and workaround, and the JSON for the HAL generator that `lake exe errata` prints from them and `Config` (CI fails if the committed file differs) |
| `lean/Stm32h5/Platform/` | The platform: state, events and reset (`State`), clock frequencies and limits (`Clock`), GPIO (`Gpio`), the bus (`Platform`) |
| `lean/Stm32h5/Demo/Driver.lean` | The two drivers of the 2.2.18 demo and the core that runs them |
| `lean/Stm32h5/Proofs/` | What the platform's answers change (`Frame`), the workaround certificate and its invariant (`Driver`), the demo's results (`Erratum2218`), where flash is plain memory (`flashOk`), where SRAM is (`sramOk`, whatever flash's state) and what keeps both so (`Plain`), what a GPIO and USART driver can count on between its accesses: steps, inputs and loads keep the ports' and USARTs' configuration and a set TXE (`Steady`), and what RCC enable, IDCODE, GPIO MODER and AFR and USART3 accesses do and when they can't get stuck (`Access`), the axiom check (`Proved`) |
| `lean/Stm32h5/Periph/` | Peripheral models: what comes in from outside and what they keep (`Signals`), USARTs (`Usart`), TIM1 (`Tim1`), ADC1 (`Adc`) |
| `lean/Stm32h5Test/` | Runs of the platform under each revision, checked at build time |
| `errata/survey.md` | ES0565, erratum by erratum |
| `lean2antt.txt`, `antt/` | What `tools/lean2antt` translates, and the AnTT library it writes (`antt/src` is generated) |
| `glue/` | The translated platform as the framework's `Platform`, the codes that a trace shows for its events and inputs (`Trace.antt`), and runs of them |
