# Rattled

**Formal verification for embedded software, from the requirement down to the chip.**

Rattled extends Anthropic's [Rattle](https://github.com/anthropics/rattle), a Rust-like language whose programs carry machine-checked proofs, to microcontrollers. You state what the firmware must do, agents or people write the code and the proofs, and the build fails if a proof doesn't hold. The proofs are made against a model of the chip you ship on, including the published errata of its silicon revision.

> [!WARNING]
> Rattled is a research preview from [Embedder](https://embedder.dev), built to start a conversation. It isn't security audited, qualified under any safety standard, or ready for production. It is an independent fork, not affiliated with or endorsed by Anthropic, Arm or STMicroelectronics.

## What it looks like

The showcase is an [overcurrent monitor](poc/h5-monitor/README.md) for one PWM phase. One of its [seven requirements](poc/h5-monitor/reqs/requirements.md):

> **SR-042 Overcurrent trip.** If the measured current of a valid sample exceeds I_max, the monitor shall disable the PWM outputs in the outputs of the same control step, and shall enter the tripped state with the cause "overcurrent".

It becomes a named contract [on the function that has to meet it](poc/h5-monitor/monitor/src/lib.rt):

```rattle
pub fn step(state: &mut State, sample: Sample) -> Actions
    ensures sr_042 {
        specs.Valid sample
        → specs.Over state.old.config sample
        → (result.pwm_enable ≡ false) × (state.new.mode ≡ Tripped) × (state.new.cause ≡ OverCurrent)
    }
```

Delete the overcurrent check from the body, and the build stops and names the requirement (trimmed):

```text
error: `step` has goals that its tactic doesn't prove
    goal returns-clause-sr_042, line 83 : ⟦specs.Valid sample → specs.Over state.old.config sample → …⟧
```

**The same works for silicon bugs.** On revisions A and Z of the STM32H563, erratum ES0565 2.2.18 can make flash reads fail while the core voltage changes. Build one clock driver for each revision, and the proof tells you which boards it is safe on:

```text
Revision A: refused (open goals in: plain_200 …)
Revision Z: refused (open goals in: plain_200 …)
Revision X: proved
```

The same crate has a second driver with the workaround, which switches the voltage from SRAM. That one is proved on all three. This demo uses a small, hand-written model of the power and flash rules. The [full chip model](chip-model/chips/stm32h5/README.md#the-2218-proof-demo) has its own proof of the same erratum.

## What is proved, and what isn't

A proof is only worth what it states, so here is what the showcase's proofs cover.

| | |
|---|---|
| **Proved** | The monitor meets its contracts for SR-040 to SR-045 on every input, never panics and always finishes a step. The contracts hold down to the machine code of the monitor's PC build (x86-64), but not yet of the chip image, as the rows below say. For SR-040 (safe start-up) this is the monitor's part only, not the pins before it runs. |
| **Proved, on the chip model** | On silicon revisions X and W, every run of the STM32H563 image makes only the register accesses that its claim allows, in order, with no device fault. |
| **Tested** | On a real board (revision X), the same image matched the reference on all 100,000 steps of a replay. |
| **Not proved** | That the STM32H563 image sends the right outputs. The chip proof covers which registers it touches, and the replay tests the rest. |
| **Not shown** | SR-046, the 20 µs trip latency. A bench image missed it at 32 MHz, and a trip at today's 100 MHz hasn't been measured. Nothing here proves timing. |

You also have to trust some things that no proof here checks: that each spec says what its requirement means (nobody has formally signed the showcase's specs yet), AnTT's proof checker, Rattle's front end (which has known miscompiles), and that the chip model matches the silicon. The peripheral models are written from ST's manuals and have barely been measured against a board. The details are in [the showcase](poc/h5-monitor/README.md#what-is-proved-and-what-is-tested), [the chip model's claim](chip-model/docs/CLAIM.md) and [Rattle's threat model](rattle/docs/THREAT_MODEL.md).

## How it works

```mermaid
flowchart LR
    R[Requirement] --> S[Contract]
    S --> C[Code and<br/>proofs]
    C --> K{Proof<br/>check}
    K -- fails --> C
    K -- passes --> I[Chip image]
    I --> T{Chip<br/>check}
    M[Chip model<br/>and errata] --> T
    T --> B[Board]
```

**1. A requirement becomes a contract.** You write what a function requires and ensures next to its code, in AnTT, a proof assistant built into the compiler. A contract can carry the requirement's name, such as `sr_042`. This is the step that no proof can check, so a person reads the contract against the requirement. [`reqproof`](reqproof/README.md) imports requirements from tools like codebeamer, records who signed which contract, and flags any change to a signed one.

**2. Someone writes the code and the proofs.** The code is Rattle, which reads like Rust. The compiler lowers it to MIR, a small intermediate language with a formal meaning, and turns each contract into proof goals. It adds goals of its own for overflow, array bounds and memory safety. Tactics close the routine goals, and an agent or a person proves the rest.

**3. AnTT checks every proof.** It gives the same answer whoever wrote the code. If a goal is open, there is no verified build, and the error names the contract that failed. Agents can try as often as they like, because a wrong proof doesn't pass.

**4. The code becomes machine code, with a proof.** For microcontrollers, the backend compiles MIR to the [Core Machine](docs/backend/core-machine.md), an idealised processor with a handful of registers and simple operations. A [plug-in](rattle/compiler/backend/codegen/plugins/armv8m/README.md) then turns each operation into Thumb instructions for the Cortex-M33. Both steps are proved to keep the program's behaviour. So are the start-up code, the interrupt entry code and a fixed bound on the stack.

**5. The image is proved against a model of the chip.** The [chip model](chip-model/README.md) describes what the processor sees when it touches a register: clocks, flash, GPIO, timers, the ADC, UARTs and interrupts. Your program claims which registers it accesses and when. The build then proves that, on the model, the image makes only those accesses and causes no device fault. Anything that the model doesn't cover counts as a failure, so a gap shows up as a proof that doesn't close.

**6. Silicon revisions are part of the model.** Each published erratum that the model covers is an overlay on the revisions that have it. An overlay can only add behaviour, such as a flash read that may fail. A driver that ignores the erratum stops proving on those revisions, and one with the workaround proves on all of them.

**7. The board covers what proofs can't.** Timing isn't modelled, and a model can be wrong. So the image is replayed against a reference on real hardware, and [`validation/`](validation/README.md) compares the models with the chip.

### Where each part lives

| Folder | What it holds |
|---|---|
| [`rattle/`](rattle/README.md) | The language: compiler, program logic, standard library and backends |
| [`rattle/logic/baremetal/`](rattle/logic/baremetal/DESIGN.md) | What a program means without an operating system: device registers, interrupts and critical sections |
| [`rattle/compiler/backend/`](docs/backend/README.md) | The Core Machine, the Cortex-M plug-in and their proofs |
| [`rattle/library/`](rattle/library/hal/README.md) | The standard library, a hardware library, [STM32H5 drivers](rattle/library/chips/stm32h5) and an [async executor](rattle/library/executor/README.md) |
| [`antt/`](antt/README.md) | AnTT, the proof assistant |
| [`chip-model/`](chip-model/README.md) | The chip models, written in Lean so that they can run, and translated to AnTT for the proofs |
| [`reqproof/`](reqproof/README.md) | Requirements in, signed contracts and evidence out |
| [`validation/`](validation/README.md) | Test cases and records that compare the models with real silicon |
| [`poc/`](poc/README.md) | The showcase, with its [evidence report](poc/evidence/README.md) |

A new architecture needs a plug-in and a chip model, and reuses the language, the contracts and the proofs above the Core Machine. Only the Cortex-M33 exists today. The design leaves room for others, such as RISC-V, TriCore and RH850.

## Try it

You need x86-64 Linux with AVX2, 16 GiB of memory, [rustup](https://rustup.rs) and [Bazelisk](https://bazel.build/install/bazelisk) installed as `bazel`. Download the compiler, and the results of checking its standard library:

```sh
./get-compiler.sh --prechecked         # writes rattle/build/rattle
```

Then run the showcase's demos. Each takes a minute or two on four cores:

```sh
cd poc/h5-monitor
bazel build --define checked=take //monitor    # prove the overcurrent monitor
demo/no_check.sh --define checked=take         # delete the overcurrent check: the build fails on SR-042
demo/revisions.sh --define checked=take        # one clock setup, checked on revisions A, Z and X
```

`--define checked=take` trusts our results for the standard library. Without it, Bazel checks every proof on your machine, which takes hours. The STM32H563 image can't use them, as they are for 64-bit targets. So these two check the core library themselves, and need 32 GiB of memory:

```sh
bazel build //chip                             # the STM32H563 image
demo/edit_sr_042.sh                            # edit one spec: only what depends on it is checked again
```

**To check the download, build the compiler from source.** The build starts from AnTT, needs no earlier compiler, and takes four to six hours on 12 cores with 32 GiB of memory. Ours gave the same file as the download, byte for byte. [Building from source](rattle/README.md#building-from-source) lists everything it uses.

```sh
(cd antt && rustup target add x86_64-unknown-linux-musl)
(cd rattle && ./bootstrap.sh)          # writes rattle/build/rattle
sha256sum rattle/build/rattle          # compare with rattle/build/notices/COMPILER.md
```

The chip models need only [elan](https://github.com/leanprover/elan), not the compiler:

```sh
cd chip-model/chips/stm32h5/lean && lake build
```

**To learn the language,** read [Rattle's guide](rattle/docs/GUIDE.md) and [AnTT's primer](antt/docs/primer.md). **To work with a coding agent,** give it the [skills](skills), which teach it Rattle, AnTT and the requirements workflow.

## Taking part

We'd like to hear from silicon vendors, tool makers and teams that build safety-critical systems. Open an issue with a question, a gap in the chip model, or an erratum you'd want checked. We may not be able to review or merge pull requests while this is a research preview.

Working in the code? [docs/README.md](docs/README.md) is the map.

## Credits and license

Rattled is built on [Rattle](https://github.com/anthropics/rattle) by Anthropic. The language, AnTT, the original compiler and the standard library are theirs, and [their README](docs/rattle-readme.md) covers them, their demos and the research they draw on.

Licensed under [Apache 2.0](LICENSE), except where a folder's `NOTICE` or license file says otherwise. [`NOTICE`](NOTICE) lists the notices for the work of others, and [`MODIFICATIONS.md`](MODIFICATIONS.md) the files of Rattle's that we changed. ST's and Arm's manuals aren't included; the models cite them by section.
