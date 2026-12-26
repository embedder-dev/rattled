# The Core Machine

The machine between MIR and an instruction set, in AnTT. [docs/backend/core-machine.md](../../../../../../docs/backend/core-machine.md) has the design and the reasons for it.

| Module | What it holds |
|---|---|
| `Ops` | the registers and the ops |
| `Words` | what the ops compute, on numbers below `2^W`, with signed words as two's complements |
| `Plugin` | what an instruction set gives: its processor without a convention (`Chip`), the register view, its instructions and expansions, and the link that a call pushes; and the `Abi` that the core's convention fills in |
| `Rights` | the bytes that an instruction's rights let it read and write, an atomic access's included |
| `Machine` | `cm p listing abi : Processor`, the Core Machine over a plug-in, running the ops of a listing |
| `Isa` | a plug-in with the proof that its expansions simulate the ops, and `runs-cm`, that each step of `cm` is one or more steps of the processor. A load or a store with no offset may also run as an atomic access, and then it is exactly one (`simulates_atomic`, `runs-cm-atomic`) |
| `Preempted` | `Anyway`, `Leads` when a handler may run before any step and leave the registers and the stack from `sp` up as they were (`Clobbers`), with `sp` where the caller asks at each such point (`Shielded`), and `anyway-then` |
| `Interrupted` | `SimulatesAnyway`, what a plug-in proves of its expansions when a handler may also come between the instructions of one op: the op is performed from some state that a handler leaves before it, to one that a handler changes after it |

## What is proved and what is tested

- `runs-cm` and `runs-cm-atomic` are proved, with no axioms.
- `Words` is tested, not proved: `tests/words.py` computes each case with Python's integers, where a signed word is a negative number, and writes `tests/src/Words.antt`, a `refl` theorem per case. The committed file has 652 cases (`--seed 1 --count 6`); a run with `--seed 7 --count 60`, 6148 cases, passed too.
- Nothing here says yet that `cm` implements MIR, or that a plug-in's `simulates` holds. Those are the core's lowering proof and each plug-in's proof.

## Checking it

```
antt check src            # the library
(cd tests && antt check src)
```

Bazel: `bazel build //compiler/backend/codegen/core/machine/...` from `rattle/`.
