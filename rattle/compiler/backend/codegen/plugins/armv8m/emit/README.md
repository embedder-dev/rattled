# The Cortex-M plug-in's emitter

The plug-in's [`Expand`](../src/Expand.antt) as Rattle code: `emit(at, op, out)` appends the bytes of the op's Thumb-2 instructions at address `at`, through the encoder of [`thumb/encode`](../../../../thumb/encode/README.md), or returns false if the op has no expansion there.

| Item | Is |
|---|---|
| `Op`, `Register`, `Width`, `AluOp`, `PairOp`, `ShiftOp`, `DivideOp`, `CountOp`, `Condition` | The Core Machine's ops, as in `RattleCoreMachine.Ops`, with each branch or call target an address. `specs/`'s `op_of` names each one as the Core Machine writes it |
| `emit(at, op, out)` | Appends the op's bytes at `at`, below 2^32, and returns true, or returns false |
| `Placement` | An op and where its expansion went, for the linker and the debug information |
| `mov`, `constant`, … `wfi` | Each op, as `Expand.expand` writes it, with `constant_into`, `address_at`, `load_at`, `store_at`, `far_offset`, `near_offset` and `push_link` for the parts that several share |

## What is proved, and tested

- **Proved** (`armv8m_emit_test`, in `//compiler:proved`): `emit` returns true exactly when `RattleArmv8m.Expand.expansion_bytes at (op_of op)` is `some bytes`, and then it has appended exactly `bytes` (`specs.lands`). With the plug-in's `Simulate`, those bytes simulate the op. Each op's function proves the same for its op, from the encoder's contract. The crate is total, and no arithmetic overflows. A wrong instruction in any op (`nop` for `hint`'s `yield`, say) fails the proof.
- **Tested** through the start code: [`link/baremetal/start`](../../../../link/baremetal/start/README.md) gives, with this crate, the same bytes as each image that booted on QEMU in `runtime/baremetal`'s tests.

## Running

```
bazel run //compiler/backend/codegen/plugins/armv8m/emit:armv8m_emit.dev
bazel test //compiler/backend/codegen/plugins/armv8m/emit:armv8m_emit_test
```
