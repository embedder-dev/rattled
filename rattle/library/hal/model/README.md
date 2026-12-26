# The HAL's contracts, for any chip

What a HAL function's contract says about a peripheral, over the semantics' device machines (`logic/baremetal`). Chip models, such as [`chips/stm32h5/model`](../../chips/stm32h5/model/README.md), use it. The style is described in [docs/hal/mmio-contracts.md](../../../../docs/hal/mmio-contracts.md).

| Module | Contents |
|---|---|
| [`src/Acting.antt`](src/Acting.antt) | `Acts` (a write that the machine takes as a function on its state) and `Shows` (a register whose reads give a view of the state), with `possible-acts` and `reads-all`, which lift them to every state that a trace can reach |
| [`src/Field.antt`](src/Field.antt) | `field` and `with_field`, a register's field as numbers, as the generated register code computes them: a field reads back what was written (`field-with_field`), a field apart from it keeps its bits (`field-with_field-apart`), and a write stays in 32 bits (`with_field-lt`) |
| [`src/Stale.antt`](src/Stale.antt) | A made-up peripheral whose first read after its clock is enabled may be wrong on one of two revisions, and whose data read faults with the clock off, for trying errata tokens on ([docs/hal/errata-tokens.md](../../../../docs/hal/errata-tokens.md)) |

```sh
bazel test //library/hal/model:model_test
```
