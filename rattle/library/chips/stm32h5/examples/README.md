# STM32H5 examples

Proved programs for the NUCLEO-H563ZI over [`stm32h5_drivers`](../drivers/README.md), each built from the MIR that its verdict proved (`rattle_baremetal_binary`). They are always built for the chip:

| Example | What it does |
|---|---|
| [`hello`](hello/src/main.rt) | Turns on GPIOB's and USART2's clocks, drives the green LED, LD1 (PB0), high, starts USART2 at 115200 baud and sends one byte |
| [`boost`](boost/src/main.rt) | Runs the system clock at 250 MHz with `clock::boost`, from SRAM1 (`code = "sram"`), as ES0565 2.2.18 asks, then turns LD1 on |

Each verdict holds on every chip (`IsVerifiedOnEveryChip`). Its claim is only `always io { ⊤ }` for now: that `main`'s events rule out the H5 model's faults (`on_the_chip`) is the claim's work, not these programs'. USART2's TX pin isn't routed yet: there is no alternate-function driver. LD1 is on PB0 with the NUCLEO-H563ZI's default solder bridges (SB43 on, SB51 off, UM3115 11.1); PA5 drives it only with both swapped.

```sh
bazel test //library/chips/stm32h5/examples/...
```
