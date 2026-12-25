# Triage

Each requirement of [requirements.md](requirements.md) falls in one of three groups. This table is kept by hand until the reqproof CLI produces it.

| Group | Meaning |
|---|---|
| Provable now | Today's Rattle proves it on the x86-64 host, for 32-bit and 64-bit `usize` |
| Needs chip model | It depends on how the STM32H563 behaves, which phase 2's chip model will state. Until then, the monitor's part is proved and the rest is tested |
| Verified another way | It is about time or the analogue world, so a bench measurement verifies it |

| SR | Title | Group | Evidence | Where |
|---|---|---|---|---|
| SR-040 | Safe state at start-up | Needs chip model | Proved now: the monitor starts disarmed and enables PWM only after an accepted reset (clause `sr_040`). Tested now: the shell keeps the PWM pins inactive from reset until the first step. Later: the chip model's reset state of TIM1 and GPIO | `monitor`: `State::new`, `step` |
| SR-041 | No failure on any input | Provable now | `#![total]` on the `trip`, `status` and `monitor` crates: every function ends and never panics, and every operator's goal holds | `trip`, `status`, `monitor` |
| SR-042 | Overcurrent trip | Provable now | Clause `sr_042`, goal `returns-clause-sr_042` | `monitor`: `step` |
| SR-043 | Trip latch | Provable now | Clause `sr_043`, goal `returns-clause-sr_043` | `monitor`: `step` |
| SR-044 | Invalid sample | Provable now | Clause `sr_044`, goal `returns-clause-sr_044` | `monitor`: `step` |
| SR-045 | Status frame | Provable now | Clause `sr_045`: the frame's bytes. Sending them over the USART is the shell's, and tested | `monitor`: `step`; `status`: `record`, `frame` |
| SR-046 | Trip latency | Verified another way | Bench: a logic analyzer measures from the ADC end-of-conversion GPIO to the PWM pins going inactive, over the HIL corpus | Bench scripts (WS4) |

What each proof covers: the monitor's logic at MIR level and down to the x86-64 Linux executable. The STM32H5 binary is built by rustc from the same source with the contracts stripped, and it is tested against the proved host build, not proved.
