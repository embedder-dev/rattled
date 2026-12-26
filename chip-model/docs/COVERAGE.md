# What the model covers

For the STM32H563. `CLAIM.md` says what the model claims of what is covered; the [chip README](../chips/stm32h5/README.md#what-is-modelled) has each part's details and the sections of RM0481 behind it.

## Modelled

| Part | Covered |
|---|---|
| Flash | Reads, with the wait states FLASH_ACR.LATENCY must give for the AHB clock and VCORE range |
| SRAM1–3 | Reads and writes, behind their clock gates |
| PWR | VOS selection, VCORE settling, VOSRDY, ACTVOS and ACTVOSRDY |
| RCC | HSI and its divider, CSI, HSE in bypass, PLL1's P output, the system clock switch, the AHB prescaler, the clock gates of the modelled peripherals |
| FLASH_ECCDETR | Double-ECC errors (ECCD), which raise the NMI |
| DBGMCU_IDCODE | The revision's REV_ID and DEV_ID 0x484 |
| GPIO A–I | Input, output and analog modes, ODR, BSRR and BRR, the alternate functions of the modelled peripherals |
| USART2, USART3 | Asynchronous mode with the FIFO off, and every interrupt of that mode |
| TIM1 | Edge-aligned up-counting PWM on channels 1–4, the break input and software breaks, LOCK, update, compare and break interrupts |
| ADC1 and the ADC common registers | Regular conversions on software trigger, calibration, single and continuous sequences, overrun, analog watchdog 1 |
| Interrupt lines | The levels that the modelled peripherals drive, and the NMI from FLASH_ECCDETR |

`desc/model.json` says, register by register, which of these registers the model answers, which only read and which read back what is written. Its 1,393 claims are proved of the model (`CLAIM.md`, What is proved).

## Stuck

Stuck means the model takes no step, so a proof that the machine is never stuck fails if a program can get there.

- **The core.** No Armv8-M model is committed yet. NVIC, SCB, SysTick, the MPU, the FPU, Secure state and the Security Extension come with it; the FPU and Secure state stay stuck after it (the showcase is integer only, and TZEN = 0).
- **Addresses** outside flash, SRAM1–3 and the registers of the parts above, and every reserved address in a peripheral.
- **An unclocked peripheral**: any access to a modelled peripheral while its enable bit in RCC is clear (`desc/model.json`, `clocks`).
- **Sub-word and unaligned register accesses**, unless `desc/model.json` lists the width for that register.
- **What RM0481 forbids**: changing PLL1's setup while it runs, stopping a clock in use, running the AHB clock faster than VCORE or the flash wait states allow, writing TDR while TXE = 0, changing a USART field that UE = 1 locks, clearing TE mid-frame, configuration writes to ADC1 while a conversion runs, ADSTART before ADRDY, ADCAL with ADEN = 1.
- **Parts and modes left out**:
  - Flash programming and erasing, option bytes, ICACHE.
  - Clocks: HSI48, PLL2, PLL3, the clock security system, HSE crystal mode, LSE and LSI.
  - GPIO: LCKR, alternate functions of peripherals outside the model.
  - USART: the FIFO, synchronous, smartcard, IrDA, LIN, mute and Modbus modes, flow control, driver enable, DMA, auto baud rate, the receiver timeout.
  - TIM1: complementary outputs, input capture, other counting and compare modes, slave and encoder modes, break2, comparator break sources, DMA, ETR and PLAY.
  - ADC: injected conversions, hardware triggers, discontinuous mode, oversampling, offsets, differential inputs, the internal channels, watchdogs 2 and 3, DMA, dual mode.
  - Every other peripheral of the part: DMA, the other timers and USARTs, SPI, I2C, I3C, FDCAN, USB, Ethernet, OCTOSPI, FMC, SDMMC, DAC, RTC, TAMP, the low-power modes and the rest.

## Looser than a manual

The model allows more than RM0481 describes where the chip's behaviour is open or would need time to pin down. A proof covers every choice.

- **Time.** Oscillators, PLL1, the clock switch, VCORE, conversions, sent frames and timer updates each finish in a step of the platform's own, after any delay and in any order.
- **Device writes.** A store to a peripheral may land after later instructions until a DMB or DSB (`deviceWriteLate`, allowed on every revision). Accesses to one peripheral stay in order.
- **A received frame with RE set and the RX pin elsewhere** may be any frame: an analog or output pin reads 0, which the receiver sees as a break.
- **Errata overlays** keep ES0565's wording where the bench has not narrowed it: a flash read under 2.2.18 may return any value, and 2.16.1 on Z and W, or on a frame other than 8 bits without parity, may corrupt that frame and the next in any way and set any error flag (`ERRATA.md`, chip README).

## Narrower than a manual

The model follows our board or its own scope where RM0481 allows more.

- **HSE** is bypass only, since the board drives OSC_IN from ST-LINK (A3).
- **Inputs arrive whole**: a USART receives whole frames and idle frames, not bits, and an ADC channel converts to the code last given for it. Noise, glitches within a frame other than 2.16.1's, and the sample-and-hold's settling are outside the model (A8).
- **TrustZone is off** (A2): the Secure aliases of memory and peripherals are stuck.
