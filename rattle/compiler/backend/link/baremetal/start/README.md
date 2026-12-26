# The linker's start code

The start code of [`runtime/baremetal`](../../../runtime/baremetal/README.md), the 25 ops of the reset handler and the 5 of the panic routine, as bytes for the Cortex-M plug-in: each op expanded by [`armv8m_emit`](../../../codegen/plugins/armv8m/emit/README.md) at its address, one after another.

| Item | Does |
|---|---|
| `Settings` | Where the linker put `.data`, its initial values, `.bss`, the stack's top, `main` and the hook, as `RattleBaremetalRuntime.Start.Settings` has them |
| `start_op(k, at, s)` | The `k`th op, with the `j`th op at `at[j]`: `Start.op` |
| `lay(base, s)` | Each op's address from `base`, each expansion right after the one before. A branch's size can depend on how far its target is, so it lays the ops out again at the addresses it found until they stay the same |
| `emit_start(at, s)` | The bytes, if each op has an expansion at `at[k]` that ends at `at[k + 1]` |
| `start_code(base, s)` | All three: the addresses, the bytes, and a `Placement` for each op, for the debug information. `PANIC` is the panic routine's first op |

## What is proved, tested and open

- **Proved** (`link_baremetal_start_test`, in `//compiler:proved`): `start_op` gives `Start.op` for each `k`, and the bytes of `emit_start` and `start_code` are `specs.laid … 30`: the first op's expansion at `at 0`, then each next op's at `at k`, each ending at `at (k + 1)`, as `Start.Placed` asks of the image. `start_code`'s first address is `base`. The crate is total, and no arithmetic overflows. A wrong op, or a missing check that an expansion ends where the next op starts, fails the proof.
- **Tested** (`tests/`, in CI): the addresses and bytes of the 10 images of `runtime/baremetal`'s `tests/src/Images.antt`, whose start code booted on QEMU. `tests/images.py` writes `tests/src/images.rt` from it.
- **Tested by hand**: `runtime/baremetal/tests/qemu.py --rattle` boots random layouts and checks that `start_code` gives each one's addresses and bytes.
- **Open:** putting the bytes at the start of `.text` in `link/baremetal`, which needs `main`'s address from the code generator.

## Running

```
bazel test //compiler/backend/link/baremetal/start:link_baremetal_start_test //compiler/backend/link/baremetal/start/tests:link_baremetal_start_tests_run
bazel build //compiler/backend/link/baremetal/start/tests/tool:start_code
compiler/backend/runtime/baremetal/tests/qemu.py --seed 1 --count 10 --rattle bazel-bin/compiler/backend/link/baremetal/start/tests/tool/start_code
```
