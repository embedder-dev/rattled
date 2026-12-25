# H5 overcurrent monitor

The phase 0 showcase: an overcurrent safety monitor for one PWM-driven phase, specified from seven requirements, proved in Rattle on the x86-64 host, and run on a NUCLEO-H563ZI (STM32H563ZI, silicon revision X) from the same source.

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
| [`power/`](power), [`clocks/`](clocks) | Demo moment (b): a hand-written model of PWR and FLASH with ES0565 erratum 2.2.18, and the clock setup built for revisions A, Z and X |
| [`demo/`](demo) | The three demo moments as scripts |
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

The logic is proved down to the x86 host binary. On the H563 there are two images. `chip/` is built by Rattle from the MIR that its verdict proved, with the monitor's crates at a 32-bit `usize`. Its verdict holds on every chip, and the build from the verdict's MIR to the HEX file is proved (`flashed_verified` in `rattle/compiler/backend/link/baremetal/verified`); only the ELF's symbols and debug information are tested. Its `main` claims which register accesses it makes, one at a time (`specs.Good`): only RCC's three enable registers, PLL1's setup and dividers, CR and CFGR1 (PLL1 on, then the switch to it), FLASH's ACR, the pins' MODER, AFRL, AFRH, PUPDR, IDR and BSRR, USART3's BRR, CR1, ISR, RDR and TDR, TIM8's set-up with the values `stm32h5_drivers::tim1` uses for TIM1 and its output forced low on a trip, ADC1's CR commands one per phase in the order RM0481 28.4.10 gives, its channel and ADC12's clock, DAC1's channel 2, and DBGMCU_IDCODE, each only once what it needs is done, such as a clock before its peripheral, TXE before a byte, ADRDY before a conversion, and PLL1 locked and the flash's wait states set before the switch. The shell makes these accesses itself, with the drivers' sequences and values, because the drivers' contracts don't yet bound each step. Waiting for ADC1's regulator to start (RM0481 28.4.6) is a timing assumption outside the claim; the shell waits for two of TIM8's updates, at least 50 µs, where 10 are needed. From that claim, `chip/proofs/OnTheChip.antt` proves the theorem's three premises about the chip: no interrupt line is ever enabled, the NMI is never raised (on silicon revisions X and W), and no access that the claim allows faults on the H5 model, on any revision (`rules_out_faults`, the `RulesOutFaults` premise). For the third, `chip/proofs/Faults.antt` shows that the claim's record of what the accesses have done, what it allows next and how each access changes it are the Lean model's mirror of them (`Stm32h5.Demo.Shell`), whose invariant the model's own proofs keep through each of the chip's steps, each input and each allowed access, and that every allowed access is a word one. Those proofs make the verdict rest on the chip model's axioms (`chip.verdict.axioms`). With those three, `on_the_chip` (the end of `OnTheChip.antt`) states the image's theorem, `VerifiedOnTheH5`. On revisions X and W of the STM32H5, flashed with any HEX file that is an image of these crates, at every point of every run from reset up to the safe-state hook, the crates' MIR may make the same device accesses, and those accesses keep the claim and have no device fault. `rattle verdict` checks `on_the_chip` for the MIR that it writes, in the same AnTT file as the verdict (`chip_theorem` in `chip/BUILD.bazel`; see `rattle/compiler/backend/refinement/baremetal/flashed/README.md`). The image is the same as before, byte for byte. What stays trusted: that the build ran `rattle verdict` and the image tool on the files that it names, and nothing changed them in between; AnTT and the axioms in `chip.verdict.axioms`; the flash tool and the debug probe; and how well the H5 model matches the silicon. `--config=proved-image` makes the HEX file with the image tool that its own verdict built; without it, the same code runs unproved. The flash tool and the debug probe that put the HEX on the board are trusted. `mcu/` is built by rustc from the stripped source and is only tested. Both passed the 100,000-step replay on the board ([`bench/showcase/run-record-cn7-100mhz.json`](bench/showcase/run-record-cn7-100mhz.json) for `chip/`, the image with the claim, at CN7 and 100 MHz; [`bench/showcase/run-record.json`](bench/showcase/run-record.json) is the earlier PE9 image's, whose physical mode also ran there; the CN7 image's latency runs are under [`bench/latency/`](bench/latency)). The register model of the erratum demo is hand-written; the real chip model comes in phase 2.

| Proved | Tested | Reviewed |
|---|---|---|
| The monitor's contracts, at MIR level and down to the x86-64 Linux executable. No panic and termination on every input, for 32- and 64-bit `usize`. The H563 image's verdict, with the drivers' contracts. The clock setup against the hand-written model | The stripper and rustc (by the three-way differential), both MCU images, the Rattle image's ELF symbols and debug information, the rustc shell, the register model against silicon, and trip latency | The translation from each requirement to its spec |
