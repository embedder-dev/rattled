# STM32H5 examples

Proved programs for the NUCLEO-H563ZI over [`stm32h5_drivers`](../drivers/README.md), each built from the MIR that its verdict proved (`rattle_baremetal_binary`). They are always built for the chip:

| Example | What it does |
|---|---|
| [`hello`](hello/src/main.rt) | Turns on the green LED, LD1 (PB0), then sends `hello` and a new line from USART3 at 115200 baud, 8N1. USART3's TX is on PD8, which the ST-LINK shows as its virtual COM port, so a serial terminal on the board's USB cable prints it |
| [`boost`](boost/src/main.rt) | Runs the system clock at 250 MHz with `clock::boost`, from SRAM1 (`code = "sram"`), as ES0565 2.2.18 asks, then turns LD1 on |

Each verdict holds on every chip (`IsVerifiedOnEveryChip`). Its claim is only `always io { ⊤ }` for now: that `main`'s events rule out the H5 model's faults (`on_the_chip`) is the claim's work, not these programs'. LD1 is on PB0 with the NUCLEO-H563ZI's default solder bridges (SB43 on, SB51 off, UM3115 11.1); PA5 drives it only with both swapped.

```sh
bazel test //library/chips/stm32h5/examples/...
```
