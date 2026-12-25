# WS5: HAL and async executor

Notes from the HAL and executor stream. The code lives in `rattle/library/{hal,critical,executor,chips}` once it exists.

| Note | What it has |
|---|---|
| [no-heap-profile.md](no-heap-profile.md) | Which of Rattle's library crates survive with no heap and no OS, and what that changes in the plan |
| [owed-wakes.md](owed-wakes.md) | A proposal to WS1 for stating "every pending task is owed a wake" on one core with interrupts |
| [mmio-contracts.md](mmio-contracts.md) | How a HAL function's contract talks about registers, worked on GPIO ODR and BSRR |
| [errata-tokens.md](errata-tokens.md) | The two kinds of errata token, tried on a made-up erratum |
| [halgen-input.md](halgen-input.md) | What the HAL generator reads from WS3's register descriptions, with its [schema](halgen-input.schema.json) |
| [executor-design.md](executor-design.md) | The executor's parts mapped to Embassy's, each with its proof obligations, and the order of work |

Decided so far (19 Dec): the API is Rattle-native, with no `embedded-hal` or C interop; tasks live in one arena filled at startup; the executor claims "never stuck, no latency bound"; the first chip is the STM32H563ZI, silicon revision X; integer only.
