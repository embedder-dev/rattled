# The chip framework

What every chip model shares: profiles of choices, trees of requests, the bus-device interface, the machine that runs a core against a platform, an interpreter, and the theorems that hold for every chip. It is written in Lean (`lean/`, the source of truth) and in AnTT (`antt/`, the twin that proofs about Rattle programs use). The shapes follow [`x86-model/x86`](../../x86-model/x86/README.md).

    core.cycle regs irqLines ──▶ tree of requests ── one request per step ──┐
                                                                            ▼
        queue of late writes ──land──▶ platform: load, store, step, input, irq lines
                                         every answer a tree that the profile resolves

- A **choice** names a behaviour that some revisions show and others need not: an erratum, or a case the manual leaves open. A **profile** says whether a machine never, sometimes or always shows each one. A silicon revision is a profile, and `Profile.unionAll` is a machine that may be any of several.
- A **core** turns registers and interrupt-line levels into the tree of one instruction or exception entry (`CoreTree`): it may ask for any number, a choice, a load, a store or a barrier, and its leaves are the new registers, or stuck.
- A **platform** is everything on the bus outside the core, with one state for all of it, so that a clock gate in RCC can decide whether a USART answers. It answers loads and stores, takes steps of its own, takes events from outside, and drives interrupt lines. Each answer is a tree (`DevTree`) that may ask for a number, a choice, or show an event outside the chip. This is the signature shared with the MIR semantics (WS1): the same peripheral model answers a volatile access and an instruction's load.
- A **store to device memory** may land after later instructions when the profile allows `Config.lateWrite`, until a DMB (later accesses wait) or a DSB (the instruction waits). Accesses to one peripheral stay in order.
- **Stuck** is where the model stops describing the chip: an unknown encoding, a reserved address, an unclocked peripheral, a feature outside the claim. A stuck state takes no step, so a proof that the machine is never stuck (`Machine.Live`) fails if it ever reaches one.

## Theorems

Each holds for every core, platform and profile, and is proved in `lean/Chip/Proofs` and again in `antt/Chip/Proofs`. The Lean build fails if one lacks a proof or a proof uses an axiom beyond Lean's three (`Proofs/Proved`).

| Statement | Says |
|---|---|
| `ProfileMonotone` | A larger profile only adds steps |
| `UnionCovers` | What holds on every state of the machine whose profile is the union of several revisions holds on each revision's machine |
| `SubsetMonotone` | If the machine with a smaller core and platform (stuck where the larger one is modelled) is never stuck from a state, it follows every finite run of the larger one |
| `InterpreterExact` | The interpreter, given which rule to apply and an oracle for the answers, takes exactly the steps of the machine |

`UnionCovers` is why errata must add behaviour: a proof against the union of revisions A, Z, X and W then holds on each.

## Layout

Paths are under `lean/Chip/`.

| Module | Contents |
|---|---|
| `Base/Lts`, `Base/Word` | Transition systems; words, addresses and access sizes |
| `Config/Profile` | Policies, profiles, their order and union, levels of evidence |
| `Machine/Tree` | Trees of requests, stuck leaves, and `Extends` (more modelled) |
| `Machine/Request` | What a core and a device may ask |
| `Machine/Device` | The bus-device interface (`Platform`), `Yields` and `Total` |
| `Machine/Ensures` | `Ensures`: a rule per tree shape for showing that every result of a device's tree has a property |
| `Machine/Machine` | Cores, configurations, states, labels and every step rule; `Live` |
| `Exec/Interp` | The interpreter, and `runAll` for a list of actions |
| `Desc/Register` | Register descriptions, as `tools/svd2model` generates them |
| `Desc/Claim` | What a chip's `desc/model.json` says about its platform (`Claim`), and what each claim means as loads and stores (`Claim.Holds`); a register whose fields all take what is written reads it back (`Register.write_masked`) |
| `Theory/Theorems` | The statements |
| `Proofs` | The proofs, and the check of axioms |

`../example/ChipExample/Toy.lean` is a toy chip with an erratum on one of two revisions.

## The AnTT twin

`antt/Chip` mirrors `lean/Chip` file by file, with Lean's `T.f` written `T-f` as in `x86-model/x86/antt`. It differs where AnTT does:

- A word is a native number below 2^32, where Lean has `BitVec 32`.
- `State.Extends` keeps the running trees in a small inductive type, `RunExtends`, where Lean has a disjunction.
- `Interp.next` is split into helpers by what it looks at (`answerRun`, `lateRun`, `settle`).
- `Desc/Register` and `Desc/Claim` have no twin yet; the generated register skeletons and model claims are Lean only.

All four theorems are proved in AnTT too: `ProfileMonotone` and `UnionCovers` in `antt/Chip/Proofs/Monotone`, `SubsetMonotone` in `Proofs/Subset`, and `InterpreterExact` with `reachable_of_runAll` in `Proofs/Interp`. The proofs follow Lean's case by case. Where Lean rewrites with an equation of the running tree, AnTT inverts `RunExtends` and transports along the path, and it splits `next` by the helpers above.

## Build

- Lean: `lake build --wfail` in `lean/` (Lean 4.33.1, as `x86-model` pins). It needs nothing but Lean.
- AnTT: `antt check Chip` in `antt/`, with `chip-model/antt.lib` linked to AnTT's `lib` (`../ci.sh` makes the link from `ANTT_HOME`, or builds AnTT from this repository's `antt/`).
