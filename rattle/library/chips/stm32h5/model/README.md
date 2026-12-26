# STM32H5 device models for the HAL

The STM32H5's peripherals as device machines (`logic/baremetal`), and HAL contracts over them in the style of [`hal/model`](../../../hal/model/README.md). The contract style is in [docs/hal/mmio-contracts.md](../../../../../docs/hal/mmio-contracts.md).

| Module | Contents |
|---|---|
| [`src/Gpio.antt`](src/Gpio.antt) | One GPIO port's ODR and BSRR (RM0481 13.4.6, 13.4.7) as a `DeviceMachine`, with BSRR's `Acts` and ODR's `Shows` proved |
| [`src/Pins.antt`](src/Pins.antt) | `set_high` as a driver promises it: its one BSRR write, its effect on ODR, and the two facts a client uses, `high_after_set` and `others_kept` |
| [`src/Examples.antt`](src/Examples.antt) | Port A traces, among them why the HAL writes BSRR: a read-modify-write of ODR loses a pin that a handler set in between |

This library is a worked example of the style, on a hand-written GPIO port, and nothing else uses it. The drivers in [`stm32h5_drivers`](../drivers/README.md) state their accesses in `ensures io` clauses, and [`drivers/chip`](../drivers/chip/src/Traces.antt) runs them on the whole chip's model. Still to do: state facts such as `Pins.antt`'s against that model, in place of `Gpio.antt`.

```sh
bazel test //library/chips/stm32h5/model:model_test
```
