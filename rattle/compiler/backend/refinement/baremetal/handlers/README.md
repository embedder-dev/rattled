# Interrupt handlers in the chip proof

`main` and an `#[interrupt]` handler may share an atomic static, as the executor's wake flags do. This library holds what the parts of that proof share, and MIR's side of it: what each context, `main` or a handler, knows of memory while the others run. The theorem is in [`interrupted`](../interrupted/README.md).

## The statement

[`RattleBaremetalClaim.Handlers`](../claim/src/Handlers.antt) (trusted). On the chip with exceptions ([`ChipThumb.Exceptions.xchip`](../../model/source/chip/thumb/src/Exceptions.antt)), from reset, every point of every run up to the hook is a point of a run of MIR's core with handlers ([`RattleInterrupts.Core`](../../../../../logic/baremetal/interrupts/src/Core.antt)), with the same device accesses in the same order (`IsExplainedOnCore`). The theorem of [`chip`](../chip/README.md) is over the chip with no exceptions, so it says nothing of a run in which an interrupt is taken.

## Code that may be preempted

| Module | What it has |
|---|---|
| `Reaching` | `ReachesAnyway`: `Reaches` for code that may be preempted before any instruction. Bytes below `sp` may be anything when the code goes on (`Clobbers`), no instruction reads them (`live_rights`), nothing of MIR's lies there, and the code always leaves `spare` bytes of its stack for handlers (`IsShieldedOver`) |
| `Compose` | `reaches_then`: one stretch of such code after another |
| `Within` | `CoreImplementsAnyway`, what the generator proves of each function, and `WholeAnyway`, the same of a whole context |
| `Whole` | Functions compose to a `WholeAnyway`, as `RattleBaremetalStack.Compose` composes those of `Reaches` |
| `Undisturbed` | `reaches` and `implements`: `ReachesAnyway` gives `Reaches`, and `CoreImplementsAnyway` gives `CoreImplements`, for a processor whose instructions do the same with more rights to read (`Widens`). So what is proved from `Reaches` stays |

## What contexts know of memory

`Sharing/Scene` has the invariant, `Shared`. Memory as a whole holds together (`Core`): it is well formed, the chip's bytes encode MIR's wherever no context has a write under way, and two contexts never hold the same byte if one has written it. Each context has a picture of memory (`Local`) from when it last synchronized, and `Present` says how the picture and memory agree. Its own stack from `sp` up is as it left it. Any other byte is as it last knew it, or another context has written it since, and then a plain access of its own races, so MIR has faulted.

`Sharing/Laws` proves that `Shared` holds after each step of MIR's core, or the core faults. There is a law for each thing that happens:

- the innermost context's steps: a plain operation, an atomic, an instruction that MIR doesn't see, a routine's request and its reply;
- a line pends, a handler starts over the context that it preempts (`RestsAbove`: its stack ends at or below that context's `sp`, with the interrupt's frame between), and a handler returns.

| Module | What it has |
|---|---|
| `Picture` | what a context has accessed since it last synchronized (`touches`, `writes_to`), and the writes that it hasn't seen (`Misses`) |
| `Sharing/Scene`, `Secrets` | the invariant, and that no other context has seen an access since its maker synchronized, so one that conflicts with it races |
| `Sharing/Accesses`, `Births`, `Instructions` | plain operations, and what an instruction does |
| `Sharing/Atomics`, `Performing`, `Operated` | an atomic reads the latest message, and gives the same answer on the context's picture as in MIR's core |
| `Sharing/Renewal`, `Afresh`, `Knowing` | a context synchronizes, and takes a new picture |
| `Sharing/Contexts`, `Restored` | a handler starts and returns. After it, the context that it preempted knows exactly what it did before (`shared_restored`) |
| `Sharing/Beginning` | before its first step `main` knows all of memory |
| `Sharing/OnCore`, `Laws` | the steps of MIR's core, and the laws |

The other modules in `Sharing/` are lemmas for these.

`Awake` has the runs of MIR's core in which no handler returns while it waits for a futex (`AwakeSteps`). The chip's runs are all explained by such runs. `Sound` is what the chip theorem needs of a verdict on them (`SoundOnCore`).

## Where the other parts are

| Part | Library |
|---|---|
| The generated code, preempted before any instruction | [`codegen/core/refinement`](../../../codegen/core/refinement/README.md) over the Core Machine, the Cortex-M [plug-in](../../../codegen/plugins/armv8m/README.md)'s `Preempted` for the instructions of one op, and [`compose`](../compose/README.md) and [`thumb`](../thumb/README.md) for the two together |
| An interrupt on the chip: its frame, the veneer and its return | [`exception`](../exception/README.md) |
| The routines, with an interrupt before any of their instructions | [`preempted`](../preempted/README.md) |
| The start code, which masks interrupts before it calls the hook | [`runtime/baremetal`](../../../runtime/baremetal/README.md) and [`h5`](../h5/README.md)'s `Ends` |
| A whole run, over the stack of contexts | [`interrupted`](../interrupted/README.md) |

```
antt check src
```
