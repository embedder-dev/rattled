# Putting the bare-metal claim together (M8)

How the claim in [`../claim`](../claim/README.md) follows from what each part of the backend proves. Proved, not trusted.

| Module | Says |
|---|---|
| `Lift` | `lift-within`: the shared core's statement of a function over the Core Machine (`cm p listing abi`) gives the same statement over the instruction set's processor (`machine_of p abi`). Both are for code that an interrupt may preempt ([`ReachesAnyway`](../handlers/README.md)): the Core Machine has handlers between ops, and the processor also has them between the instructions of one op, which the plug-in's `SimulatesAnyway` ([`Interrupted`](../../../codegen/core/machine/README.md)) allows for. An op that runs with an atomic's rights is exactly one instruction (`runs-cm-atomic`), so an atomic access stays one. `lift-core` does the same for the whole of `CoreImplementsAnyway` |
| `Core` | `core_implements`: what the shared core proves, `CoreImplementsAnyway` over the Core Machine, from `IsCore`, what the generator gives for the program: room for a link and a saved `fp` in every frame, and for each call the plan its callee was compiled from (`Planned`). Each call's `Activation` is built once its start is known to be well formed, and the leaves (`RattleCoreRefinement.Leaves`) give its simulation |

One thread on the chip is in [`../chip`](../chip/README.md): from the whole-thread simulation (`RattleBaremetalStack.Compose`), the start code's run to `main`, the routines' runs and the processor's steps as the chip's, it builds a run of MIR for every run of the chip, which is `IsCompiledForChip`'s `explained`. [`../interrupted`](../interrupted/README.md) does the same with interrupt handlers. [docs/backend/baremetal-claim.md](../../../../../../docs/backend/baremetal-claim.md) lists what it takes from each part.

```
antt check src
```
