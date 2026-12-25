# The Thumb-2 encoder

The Thumb-2 instructions that the Cortex-M plug-in emits, as Rattle data (`Inst`), and their bytes (`encode`). It is the executable half of [`thumb/inst`](../inst/README.md), whose AnTT `Inst`, `encode` and decoder the plug-in's proofs use.

| Item | Is |
|---|---|
| `Inst`, `Reg`, `DpOp`, `ShiftKind`, `Cond`, `Width` | The same instructions and fields as `thumb/inst`'s `Inst`. `specs/`'s `inst_of` names each one as `thumb/inst` writes it |
| `encode(inst, out)` | Appends the instruction's 2 or 4 bytes to `out` |
| `formats` | Each of `thumb/inst`'s formats, packed: the fields from the lowest bit up, with the fixed bits between them |

## What is proved, and tested

- **Proved** (`thumb_encode_test`, in `//compiler:proved`): for an instruction whose immediates fit their fields (`specs.fits`), `encode` appends exactly `RattleThumb.Encode.encode (inst_of inst)`. Every instruction that `thumb/inst` calls `encodable` fits (`fits-of-encodable`), and for those, with `thumb/inst`'s round trip, the decoder reads the instruction back from the bytes. The crate is total, and no arithmetic overflows.
- **Tested** (`tests/`, in CI): the 380 instructions of `thumb/inst`'s vectors, with the bytes that llvm-mc gave for them. `tests/vectors.py` writes `tests/src/vectors.rt` from `thumb/inst/tests/src/Vectors.antt`.

## Running

```
bazel run //compiler/backend/thumb/encode:thumb_encode.dev
bazel test //compiler/backend/thumb/encode:thumb_encode_test //compiler/backend/thumb/encode/tests:thumb_encode_tests_run
```
