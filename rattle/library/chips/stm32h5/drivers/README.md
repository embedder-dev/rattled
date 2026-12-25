# Drivers for the STM32H5

The crate `stm32h5_drivers`: GPIO, RCC, USART, ADC, TIM1 and system clock drivers over the generated [accessors](../access/README.md) and [numbers](../registers/README.md). Each function's `io` contract lists its exact device accesses after its caller's, and no other system call (`Does`, from WS1's `logic/baremetal`). A driver that reads a register states the value it read as a witness, and what its result or next write is in terms of it. The style is in [mmio-contracts.md](../../../../../docs/ws5/mmio-contracts.md).

| Module | Functions | Accesses |
|---|---|---|
| [`gpio`](src/gpio.rt) | `set_high`, `set_low` | one BSRR write, so a handler's write between can't be undone |
| | `is_high` | one IDR read |
| | `set_mode` | a MODER read, then a write with the pin's mode set, with interrupts masked |
| | `set_alternate` | an AFRL or AFRH read-modify-write giving the pin its function, then a MODER read-modify-write to alternate mode, with interrupts masked |
| [`rcc`](src/rcc.rt) | `enable_ahb2`, `enable_apb1l`, `enable_apb2` | an enable register's read, then a write with the bit set, with interrupts masked |
| [`usart`](src/usart.rt) | `start` | BRR, then CR1 (8N1, oversampling by 16) |
| | `can_send`, `send`, `can_receive`, `receive` | one ISR read, one TDR write, one ISR read, one RDR read |
| | `write_byte`, `read_byte` | ISR reads until TXE (or RXNE), then a TDR write (or an RDR read) |
| [`adc`](src/adc.rt) | `start`, `done`, `take` | a CR read and write with ADSTART set, one ISR read, one DR read |
| | `power_up` | two CR read-modify-writes: DEEPPWD cleared, then ADVREGEN set |
| | `calibrate` | a CR read-modify-write with ADCAL set, then CR reads until ADCAL clears |
| | `turn_on` | ADRDY cleared in ISR, a CR read-modify-write with ADEN set, then ISR reads until ADRDY |
| | `convert` | `start`, ISR reads until EOC, then a DR read |
| | `select_channel` | one SQR1 write: a sequence of one conversion, of the channel given |
| [`tim1`](src/tim1.rt) | `start_pwm` | PSC, ARR, CCR1, CCMR1 (PWM mode 1, CCR1 preloaded), EGR with UG, SR clearing UIF, CR1 with ARPE and CEN |
| | `output_on`, `output_off` | BDTR with MOE then CCER with CC1E; CCER with CC1E clear |
| | `set_duty` | one CCR1 write, which takes effect at the next update |
| | `wait_update` | SR reads until UIF, then an SR write clearing UIF only |
| [`poll`](src/poll.rt) | `until` | reads of one register until a bit has the value asked for |
| | `until_field` | the same for a field of several bits |
| [`clock`](src/clock.rt) | `set_wait_states` | one FLASH_ACR write: 5 wait states, WRHIGHFREQ 2 |
| | `select_vos0` | a PWR_VOSCR write selecting VOS0, then VOSSR reads until VOSRDY |
| | `start_pll1` | PLL1CFGR and PLL1DIVR for 250 MHz from the HSI, RCC_CR with PLL1ON set, then CR reads until PLL1RDY |
| | `switch_to_pll1` | RCC_CFGR1 with SW set to PLL1, then CFGR1 reads until SWS shows it |
| | `boost` | all four in that order: the system clock at 250 MHz from reset |

The single-access drivers are proved by `auto`; those with two accesses join their callees' contracts with `device`'s `then`, in [`proofs/Sequences.antt`](proofs/Sequences.antt), and TIM1's in [`proofs/Tim1.antt`](proofs/Tim1.antt).

A driver that waits calls `poll::until`, whose contract lists the reads that found the bit still busy (`polls address busy`), each with that bit the other way (`AllBit`), then the read that found it, with the word it returns. The loop's invariant ([`proofs/Invariants.antt`](proofs/Invariants.antt)) is that same trace so far; it is `#[partial]`, as a peripheral that never answers keeps it waiting. The drivers that wait are proved in [`proofs/Blocking.antt`](proofs/Blocking.antt).

`boost` handles ES0565 2.2.18 (revisions A and Z), where a flash read may fail with a double ECC error and raise the NMI while VOS1 or VOS2 is selected, or while VCORE is still moving to the range selected. Its contract lists its one VOSCR write, which selects VOS0 straight from VOS3, never VOS1 or VOS2; changing that constant to VOS1 is refused. The code that runs from that write until VOSRDY still has to come from SRAM, which a whole program states (`rattle_baremetal_binary` with `code = "sram"`), not a driver. The clock drivers are proved in [`proofs/Clock.antt`](proofs/Clock.antt). A read-modify-write of a register that other drivers or handlers also change (MODER, RCC's enables) states `DoesMasked`: `device::mask`, the accesses, and a restore of what the mask gave, built with `device`'s `masked`.

[`chip/`](chip/src/Traces.antt) runs these events on WS3's STM32H5 machine (revision X) from reset, computed: PA5 driven high after its clock is on, its mode set and BSRR written, with ODR then reading 0x20 and not 0; USART2 started at 115200 baud from 32 MHz, with ISR then showing TXE, and a byte written once it does; ADC1 powered up, calibrated (with ADCAL still set before the chip's steps) and turned on, then a conversion with ISR showing EOC and DR read; MODER or BRR refused while their clock is off; and `boost` from reset, on revision X and on revision Z, with VCORE, PLL1's lock and the clock switch each settling in a step of the chip's own, after which the chip goes on at 250 MHz. Switching to PLL1 while still in VOS3, whose limit is 100 MHz, is refused at the chip's next step.

TIM1 runs the showcase's PWM there too, on PE9 (AF1): `start_pwm 0 1599 800` and `output_on` give a wave high for 800 counts of every 1600, 20 kHz from the 32 MHz reset clock, and no other; `wait_update`'s poll sees UIF only after the chip's own step for the overflow, and its write clears it; `set_duty` changes the wave at the next update, not at once; `output_off` releases PE9 and `output_on` puts the same wave back; and `select_channel` writes ADC1's SQR1 once ADC12EN is on.

What the H5 model ([`Periph/Tim1.lean`](../../../../../chip-model/chips/stm32h5/lean/Stm32h5/Periph/Tim1.lean), [`Platform/Gpio.lean`](../../../../../chip-model/chips/stm32h5/lean/Stm32h5/Platform/Gpio.lean), [`Periph/Adc.lean`](../../../../../chip-model/chips/stm32h5/lean/Stm32h5/Periph/Adc.lean)) refuses, or gets stuck on, for these drivers:

- Any TIM1 access before `rcc::enable_apb2(11)`, and any GPIOE access before `rcc::enable_ahb2(4)`.
- ARR or CCR1 of 2^16 or more, so `start_pwm` and `set_duty` require values below it. PSC, ARR and CCR1 writes while the counter runs are allowed: with ARPE and OC1PE they take effect at the next update.
- An EGR read, and a CCMR1 value outside PWM mode 1 or 2, frozen or forced, or with input capture or OC1CE. `start_pwm` writes PWM mode 1 only.
- BDTR's first write after reset sets LOCK for good; `output_on` writes LOCK 0, so later BDTR writes stay free. A BDTR value with break2 bits set is stuck.
- A pin moved to an alternate function that the model gives no modelled peripheral: of TIM1's, only PE9, PE11, PE13, PE14 (channels) and PE15 (BKIN) on AF1. `set_alternate` writes AFRL or AFRH before MODER, so the pin enters alternate mode with its function already set.
- An SQR1 write while a conversion runs, and a conversion of channels 16 to 19, which the model doesn't cover. `select_channel` allows channels 0 to 19, as RM0481 does.
- Reading CNT while the counter runs gives any value up to ARR; TIM1 has no timing, so an overflow or a compare match is a step of the chip's own, in any order.

What comes next:

- Typed handles that carry a peripheral's state and its errata evidence (plan decisions 2 and 3).
- `always io` clauses that bound each step, so that a program whose `main` states its accesses can call these drivers.
- The abstract half: each driver's effect on the chip's state (`Acts`, `Shows`) against WS3's machine for all states, not only the computed traces.

```sh
bazel build //library/chips/stm32h5/drivers:stm32h5_drivers
bazel test //library/chips/stm32h5/drivers/chip:chip_test
```
