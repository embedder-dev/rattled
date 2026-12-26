# The HAL, for any chip

The parts of the HAL that don't depend on a chip. The designs are in [docs/hal](../../../docs/hal/README.md).

| Folder | What it has |
|---|---|
| [`src/`](src) | The crate `hal`. `bits::field` and `bits::with_field` read and write a register's field as numbers, which the generated register code calls |
| [`model/`](model/README.md) | `RattleHalModel`, in AnTT: the contract style over the semantics' device machines (`Acting`), the field lemmas (`Field`), and a made-up peripheral with an erratum (`Stale`) |
| [`generator/`](generator) | `halgen.py`, which writes a chip's numbers crate and its accessors crate from the chip's description ([halgen-input.md](../../../docs/hal/halgen-input.md)) |
| [`tests/`](tests) | Errata tokens on the made-up peripheral |

```sh
bazel test //library/hal/...
python3 library/hal/generator/halgen.py library/chips/stm32h5/registers/halgen.json   # regenerate
```

`ci/check-repo.sh` runs the generator's tests and fails if a generated crate differs from what the generator writes now, so a change to `registers.json` needs the generator run again.
