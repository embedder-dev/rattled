# Chip models as device machines

The bridge from the chip models in [`chip-model/`](../../../../../../../chip-model/README.md) to the bare-metal semantics in [`logic/baremetal`](../../../../../../logic/baremetal/DESIGN.md). Given a chip's `Platform` (everything on the bus outside the core) and a profile (which errata and unspecified behaviours may show), [`src/Bridge.antt`](src/Bridge.antt) builds a `DeviceMachine`, so `of_machine` gives the `DeviceModel` that MIR's volatile accesses read. `chip-model/` never imports Rattle, so the bridge lives here.

| File | What it has |
|---|---|
| [`src/Results.antt`](src/Results.antt) | `results p t`, every way that a device tree `t` can end under the profile `p`, and the proof that a `Total` tree has one |
| [`src/Bridge.antt`](src/Bridge.antt) | `Wiring`, what a chip adds to its platform, and `machine`, the device machine |
| [`src/Drift.antt`](src/Drift.antt) | `drifting M`, the machine `M` as a core sees it: the device may idle before each access. `Tracks`, and the proofs that idling and accesses keep it |
| [`src/Nmi.antt`](src/Nmi.antt) | On silicon revisions X and W, no access makes the H5 raise its NMI. The model's one source is a double ECC error of the flash, which only a read during a voltage change shows (erratum 2.2.18), and these revisions don't have that (`Unfailing`). `thumb/src/Nmi.antt` gives it for the bare-metal claim's chip (`never_nmi`) |
| [`src/Example.antt`](src/Example.antt) | A made-up latch whose loads may glitch, checked against traces under the strict and the permissive profile, with an address that is refused until the latch holds something |
| [`src/H5.antt`](src/H5.antt) | `h5 rev`, the STM32H5 of `chip-model/chips/stm32h5` as a device machine for silicon revision `rev`, and `reset rev`, its state after a power-on reset |
| [`src/H5Example.antt`](src/H5Example.antt) | Runs of `h5`: RCC_CR's reset value, a read of USART2 that is refused until its clock is on, and a refused bus disable |
| [`thumb/`](thumb/README.md) | The STM32H5 with the Thumb core as the bare-metal claim's `Chip`, and the processor's view of it (its own library) |

## The machine

A state is the platform's state and the outputs that it has shown but the trace hasn't taken yet. Each event runs the platform's tree under the profile, and the machine may be in any state that a way of ending gives:

| Event | After it |
|---|---|
| `device_read a z v` | the ways that `load` ends reading a word whose low `z` bytes are `v`, if the platform owns `a` and `z` is 1, 2 or 4 bytes |
| `device_write a z v` | the ways that `store` ends, under the same condition |
| `device_tick` | the ways that `step` ends |
| `device_input c` | the ways that `input` ends, for each input that `decode c` may mean |
| `device_output c` | the oldest queued output taken, if `encode` gives it `c` |

`raises` is the platform's `irq`, and the reset states are the `Wiring`'s, one for each silicon revision that a proof covers, say.

## What a core sees

Between two accesses a device may take any number of its own steps, inputs and outputs, and a core's trace shows none of them. `drifting M` is the device machine that accounts for that, as the design of the semantics asks (a read's `allows` covers whatever the device did since the last access). Its state is a set of `M`'s states, those that the device may be in at the last access, decided by excluded middle:

| | `drifting M` |
|---|---|
| reset | the set of `M`'s reset states |
| an access `e` | the states that `e` may lead to from any state that idling may reach from the set; no state if there are none |
| a tick, input or output | no change |
| `refuses` | a state that idling may reach from the set refuses, or the set is empty |
| `refuses_write`, `raises` | a state that idling may reach from the set refuses the write, or raises the line |

`answers` picks the least value that the read may give. `Tracks M xs d` says that a set in `xs` leads to `d` by idling; `tracks-reset`, `tracks-drift` and `tracks-access` show that reset, idling and each access keep it, which is how a chip shows that its devices answer only as `drifting M` allows (`ChipThumb.Model.tracked` does it for the STM32H5).

## What a chip proves

A device machine `refuses` an access that the program must never make, and `answers` every other owned read. Here a load is refused when it `may_stick` under the profile: a read of an unclocked STM32H5 peripheral, say. `total_of` turns a load that can't stick into one that always has a way to end, so `answers` needs nothing more from the chip. The claim's proof obligation is that a verified program never makes an access that its machine refuses.

A write is refused by `refuses` when its load may stick, and by `refuses_write` when a store of that value may stick: a change to a running PLL's configuration, say, or a bus disable in RCC_CFGR2.

## The STM32H5

`h5 rev` is `machine` for the platform and profile of `chip-model/chips/stm32h5/glue`, the translation of the Lean model. It owns the peripheral region (0x40000000 to 0x5FFFFFFF), so flash and SRAM are the program's, and the reset state's flash and SRAM contents don't matter. The trace shows the chip's pin levels, USART frames and breaks, and TIM1 outputs with the codes of [`Stm32h5.Trace`](../../../../../../../chip-model/chips/stm32h5/glue/Stm32h5/Trace.antt), and takes pin levels, received frames, idle lines and ADC levels as inputs in the same codes.

## Checking it

Bazel checks it as `//compiler/backend/refinement/model/source/chip`. [`chip_model.bzl`](chip_model.bzl) copies the libraries that it mounts from `chip-model/` (`$CHIP_MODEL` names another copy): the framework as `Chip`, the STM32H5's translation as `Stm32h5Lean`, and its glue as `Stm32h5`. To check it with plain antt, put them where the project file mounts them:

```bash
models=build/chip-model
mkdir -p $models/framework $models/chips/stm32h5/antt $models/chips/stm32h5/glue
cp -r ../chip-model/framework/antt/Chip $models/framework/src
cp -r ../chip-model/chips/stm32h5/antt/src $models/chips/stm32h5/antt/src
cp -r ../chip-model/chips/stm32h5/glue/Stm32h5 $models/chips/stm32h5/glue/src
echo '{"name": "Chip", "mounts": {"native": "../../../antt/lib/native", "std": "../../../antt/lib"}, "native-extensions": ["nat"]}' \
  > $models/framework/antt-project.json
echo '{"name": "Stm32h5Lean", "mounts": {"native": "../../../../../antt/lib/native", "std": "../../../../../antt/lib"}, "native-extensions": ["nat"], "axioms": ["Prim.Axiom.ac", "Prim.Axiom.lem", "Stm32h5Lean.Base.Choice.eps"]}' \
  > $models/chips/stm32h5/antt/antt-project.json
echo '{"name": "Stm32h5", "mounts": {"Chip": "../../../framework", "Stm32h5Lean": "../antt", "native": "../../../../../antt/lib/native", "std": "../../../../../antt/lib"}, "native-extensions": ["nat"], "axioms": ["Prim.Axiom.lem"]}' \
  > $models/chips/stm32h5/glue/antt-project.json
(cd compiler/backend/refinement/model/source/chip && antt check .)
```

Links won't do: antt checks a linked file under the project file nearest to where the link leads.

Run these in `rattle/`.
