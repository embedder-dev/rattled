# Showcase

The showcase on the STM32H5, [`h5-monitor/`](h5-monitor/README.md): an overcurrent safety monitor specified from seven hand-written requirements, proved in Rattle, and run on a NUCLEO-H563ZI.

Each showcase is its own Bazel module that depends on Rattle through `local_path_override`, as [`rattle/tests/outside`](../rattle/tests/outside/MODULE.bazel) does. Give its `.bazelrc` this line, so that it gets the shared cache settings:

```
try-import %workspace%/../../bazel/shared.bazelrc
```

CI runs [`ci.sh`](ci.sh) here after it has the Rattle compiler in `rattle/build/rattle`. It runs when anything here or under `rattle/` changes.

[`evidence/`](evidence) builds a showcase's evidence report (claim boundary, traceability, axioms, validation record) from its build and bench outputs.
