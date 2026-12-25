# Showcase

The phase 0 showcase on STM32H5: a safety monitor specified from codebeamer requirements, proved on the x86 host, and built for the MCU from the same source. Owned by WS7 ([owners file](../owners/ws7-poc.toml)).

Each showcase is its own Bazel module that depends on Rattle through `local_path_override`, as [`rattle/tests/outside`](../rattle/tests/outside/MODULE.bazel) does. Give its `.bazelrc` this line, so that it gets the shared cache settings:

```
try-import %workspace%/../../bazel/shared.bazelrc
```

CI runs `ci.sh` here, once this folder has one, after it has the Rattle compiler in `rattle/build/rattle`. It runs when anything here or under `rattle/` changes.

[`evidence/`](evidence) builds a showcase's evidence report (claim boundary, traceability, axioms, validation record) from its build and bench outputs.
