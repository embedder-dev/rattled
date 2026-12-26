# HAL and async executor: design notes

These notes were written while the code was designed, mostly before it existed, so some say what was still to come. The code is in [`rattle/library/hal`](../../rattle/library/hal/README.md), [`executor`](../../rattle/library/executor/README.md), [`device`](../../rattle/library/device) and [`chips/stm32h5`](../../rattle/library/chips/stm32h5), whose READMEs say what is done.

| Note | What it has |
|---|---|
| [no-heap-profile.md](no-heap-profile.md) | Which of Rattle's library crates survive with no heap and no OS |
| [owed-wakes.md](owed-wakes.md) | How to state "every pending task is owed a wake" on one core with interrupts |
| [mmio-contracts.md](mmio-contracts.md) | How a HAL function's contract talks about registers, worked on GPIO ODR and BSRR |
| [errata-tokens.md](errata-tokens.md) | The two kinds of errata token, tried on a made-up erratum |
| [halgen-input.md](halgen-input.md) | What the HAL generator reads from the chip's register descriptions, with its [schema](halgen-input.schema.json) |
| [executor-design.md](executor-design.md) | The executor's parts mapped to Embassy's, each with its proof obligations, and the order of work |

Decided on 19 Dec: the API is Rattle-native, with no `embedded-hal` or C interop; tasks live in one arena filled at startup; the executor claims "never stuck, no latency bound"; the first chip is the STM32H563ZI, silicon revision X; integer only.
