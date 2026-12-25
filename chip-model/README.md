# Chip models

Executable Lean models of embedded cores and chips, each with an AnTT twin, in the shape of [`x86-model`](../x86-model/README.md). Owned by WS3 ([owners file](../owners/ws3-chips.toml)).

A chip is described in four layers: the core profile, the chip map, peripheral models, and one overlay per silicon revision for its published errata. The first chip is the STM32H5 (Cortex-M33).

What the model claims, and on what evidence, is in [`docs/CLAIM.md`](docs/CLAIM.md). [`docs/COVERAGE.md`](docs/COVERAGE.md) lists what is modelled and what is stuck, [`docs/ERRATA.md`](docs/ERRATA.md) the errata that have no overlay, and [`docs/sources.md`](docs/sources.md) the documents read.

This folder depends on Lean (elan and Lake) and on AnTT's libraries only, so that it can be split out or open-sourced later. Nothing here may import from `rattle/`: CI fails on a Rattle path or module name in a source file here. The bridge to the compiler lives on the Rattle side, in `rattle/compiler/backend/refinement/model/source/chip/`.

CI runs [`ci.sh`](ci.sh) when anything in this folder changes. It builds every Lake project in the folder with `lake build --wfail`.
