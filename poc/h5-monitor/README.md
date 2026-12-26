# H5 overcurrent monitor

The showcase: an overcurrent safety monitor for one PWM-driven phase, specified from seven requirements, proved in Rattle on the x86-64 host, and run on a NUCLEO-H563ZI (STM32H563ZI, silicon revision X) from the same source.

| Folder | Contents |
|---|---|
| [`reqs/`](reqs) | The requirements SR-040 to SR-046, their ReqIF export and the triage table |
| [`trip/`](trip), [`status/`](status), [`monitor/`](monitor) | The monitor, in `#![total]` Rattle crates split by requirement group: the threshold and the trip's terms, the status frame, and the step that ties them. `monitor::step` has a named clause per requirement, `sr_040` to `sr_045` |
| [`host/`](host) | The proved monitor as a program that runs a vector file |
| [`strip/`](strip) | The contract stripper and the Rust-compatible subset it enforces |
| [`rust/`](rust) | The stripped crates (`gen.sh` writes them) and a rustc runner of the same vector files |
| [`chip/`](chip) | The showcase firmware built by Rattle for the H563, with the replay mode and the physical mode (on CN7: ADC1's channel 19 on PA5, which DAC1's channel 2 holds at mid-scale, TIM8's PWM on PC6 and the latency marker on PD14; the button on PC13; all at 100 MHz from PLL1): the monitor's crates and a shell whose `main` claims each register access that it makes (`chip/specs/Lib.antt`), from the MIR that its verdict proved |
| [`mcu/`](mcu) | The rustc firmware: the stripped monitor in a thin Rust shell for the H563, with the same two modes |
| [`bench/`](bench) | The replay client and the board runs' records |
| [`vectors/`](vectors) | The corpus generator and the formats on stdin and on the serial line |
| [`power/`](power), [`clocks/`](clocks) | Demo (b): a hand-written model of PWR and FLASH with ES0565 erratum 2.2.18, and the clock setup built for revisions A, Z and X |
| [`demo/`](demo) | The three demos as scripts |
| [`trace.toml`](trace.toml) | Each requirement's specs, clauses, goals and crates |

## Commands

```sh
./check.sh              # stripper tests, rustc builds, proofs, and the x86 differential
demo/no_check.sh        # (a) without the overcurrent check, the build fails on returns-clause-sr_042
demo/revisions.sh       # (b) the clock setup on revisions A, Z and X
demo/edit_sr_042.sh     # (c) editing SR-042's spec verifies only what depends on it
```

The proofs and the differential need a Rattle compiler in `rattle/build/rattle`, which `./get-compiler.sh` at the top of the repository downloads.

## What is proved, and what is tested

The logic is proved down to the x86 host binary. On the H563 there are two images, and both passed the 100,000-step replay on the board:

- **`chip/`** is built by Rattle from the MIR that its verdict proved, with the monitor's crates at a 32-bit `usize`.
- **`mcu/`** is built by rustc from the stripped source, and is only tested.

### What `chip/`'s `main` claims

Its verdict holds on every chip. `main` claims which register accesses it makes, one at a time (`specs.Good`), each only once what it needs is done: a clock before its peripheral, TXE before a byte, ADRDY before a conversion, and PLL1 locked and the flash's wait states set before the switch to PLL1. It touches only these:

| Part | Accesses |
|---|---|
| RCC | the three enable registers, PLL1's setup and dividers, CR, CFGR1 (PLL1 on, then the switch to it) and ADC12's clock |
| FLASH | ACR |
| GPIO | MODER, AFRL, AFRH, PUPDR, IDR and BSRR |
| USART3 | BRR, CR1, ISR, RDR and TDR |
| TIM8 | its setup, with the values that `stm32h5_drivers::tim1` uses for TIM1, and its output forced low on a trip |
| ADC1 | CR commands one per phase, in the order that RM0481 28.4.10 gives, and its channel |
| DAC1 | channel 2 |
| DBGMCU | IDCODE |

The shell makes these accesses itself, with the drivers' sequences and values, because the drivers' contracts don't yet bound each step.

### The chip theorem

From that claim, [`chip/proofs/OnTheChip.antt`](chip/proofs/OnTheChip.antt) proves the theorem's three premises about the chip:

1. No interrupt line is ever enabled.
2. The NMI is never raised, on silicon revisions X and W.
3. No access that the claim allows faults on the H5 model, on any revision (`rules_out_faults`, the `RulesOutFaults` premise).

For the third, [`chip/proofs/Faults.antt`](chip/proofs/Faults.antt) shows that the claim keeps the same record as the Lean model's mirror of the accesses (`Stm32h5.Demo.Shell`): what they have done, what may come next and how each one changes that. The model's own proofs keep the mirror's invariant through each of the chip's steps, each input and each allowed access, and every allowed access is a word one. These proofs make the verdict rest on the chip model's axioms (`chip.verdict.axioms`).

With those three, `on_the_chip` (the end of `OnTheChip.antt`) states the image's theorem, `VerifiedOnTheH5`. It is about revisions X and W of the STM32H5, flashed with any HEX file that is an image of these crates. At every point of every run from reset up to the safe-state hook, the crates' MIR may make the same device accesses, and those accesses keep the claim and have no device fault. `rattle verdict` checks `on_the_chip` for the MIR that it writes, in the same AnTT file as the verdict (`chip_theorem` in `chip/BUILD.bazel`; see [`flashed/README.md`](../../rattle/compiler/backend/refinement/baremetal/flashed/README.md)).

### What stays trusted

- That the build ran `rattle verdict` and the image tool on the files that it names, and nothing changed them in between. The build from the verdict's MIR to the HEX file is proved (`flashed_verified` in `rattle/compiler/backend/link/baremetal/verified`). `--config=proved-image` makes the HEX file with the image tool that its own verdict built; without it, the same code runs unproved.
- AnTT, and the axioms in `chip.verdict.axioms`.
- The flash tool and the debug probe that put the HEX file on the board.
- How well the H5 model matches the silicon.
- The time that ADC1's regulator takes to start (RM0481 28.4.6). The shell waits for two of TIM8's updates, at least 50 µs, where 10 are needed.

The ELF's symbols and debug information are only tested. The clock demo's register model (`power/`) is written by hand and isn't the chip model that the image's theorem uses.

### Board runs

| Record | What ran |
|---|---|
| [`bench/showcase/run-record-cn7-100mhz.json`](bench/showcase/run-record-cn7-100mhz.json) | `chip/`, the image with the claim: the replay, at 100 MHz with the CN7 pins |
| [`bench/showcase/run-record.json`](bench/showcase/run-record.json) | the earlier image with PWM on PE9: the replay, and its physical mode |
| [`bench/latency/`](bench/latency) | trip latency of the CN7 images |
| [`bench/replay/`](bench/replay) | `mcu/`: the replay |

### In short

| Proved | Tested | Reviewed |
|---|---|---|
| The monitor's contracts, at MIR level and down to the x86-64 Linux executable. No panic and termination on every input, for 32- and 64-bit `usize`. The H563 image's verdict, with the drivers' contracts. The clock setup against the hand-written model | The stripper and rustc (by the three-way differential), both MCU images, the Rattle image's ELF symbols and debug information, the rustc shell, the register model against silicon, and trip latency | The translation from each requirement to its spec |
