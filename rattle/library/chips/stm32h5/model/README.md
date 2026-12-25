# STM32H5 device models for the HAL

The STM32H5's peripherals as WS1's device machines (`logic/baremetal`), and HAL contracts over them in the style of [`hal/model`](../../../hal/model/README.md). The contract style is in [docs/ws5/mmio-contracts.md](../../../../../docs/ws5/mmio-contracts.md).

| Module | Contents |
|---|---|
| [`src/Gpio.antt`](src/Gpio.antt) | One GPIO port's ODR and BSRR (RM0481 13.4.6, 13.4.7) as a `DeviceMachine`, with BSRR's `Acts` and ODR's `Shows` proved |
| [`src/Pins.antt`](src/Pins.antt) | `set_high` as a driver promises it: its one BSRR write, its effect on ODR, and the two facts a client uses, `high_after_set` and `others_kept` |
| [`src/Examples.antt`](src/Examples.antt) | Port A traces, among them why the HAL writes BSRR: a read-modify-write of ODR loses a pin that a handler set in between |

Status: a stub ahead of two things. WS3's chip model will give whole ports in AnTT, and then `Gpio.antt` becomes a bridge to it. WS1's D4 will let Rattle contracts name device calls, and then a driver states `Pins.antt`'s facts in its `ensures io` clause. Until then nothing in Rattle uses this library.

```sh
bazel test //library/chips/stm32h5/model:model_test
```
