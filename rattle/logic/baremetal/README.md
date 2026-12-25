# Bare-metal logic

What a freestanding, interrupt-driven program on one chip may observe and is promised. It mirrors `logic/linux/`, which does the same for a Linux process. [DESIGN.md](DESIGN.md) is the design note for the whole of WS1's work: target naming, MMIO events, statics in fixed places, critical sections, the safe-state hook, the bare-metal statement and interrupts.

| Module | Contents |
|---|---|
| [`src/Device.antt`](src/Device.antt) | `DeviceEvent`, the event a volatile access adds to the trace, and `DeviceModel`, the record a chip's devices implement |
| [`src/Machine.antt`](src/Machine.antt) | `DeviceMachine`, a peripheral as a nondeterministic state machine, `of_machine`, the device model it gives, with `can_answer` proved for every machine, and `join`, two machines with disjoint registers as one |
| [`src/Platform.antt`](src/Platform.antt) | The two rows, `device_read` and `device_write`, that make a device model part of a platform's table of system calls, with `can_answer` proved for every model, and `faults_in`, which finds a trace that asks a device for an access it may refuse |
| [`src/Interrupts.antt`](src/Interrupts.antt) | Two more rows, `mask_interrupts` and `restore_interrupts`, for critical sections, with PRIMASK read from the trace |
| [`src/Io.antt`](src/Io.antt) | What `io` clauses say of device accesses: `devices_of`, `Did` and `Does`, and `DidMasked` and `DoesMasked` for a critical section (D4) |
| [`interrupts/src/Nvic.antt`](interrupts/src/Nvic.antt) | The NVIC: enable bits and priorities as the program's register writes set them, the levels that preempt, `nvic_machine` to answer its registers, and `raises_of_machine` (D10) |
| [`interrupts/src/Core.antt`](interrupts/src/Core.antt) | The core that runs a program and its interrupt handlers: each handler a context over the machine's `StepBy`, priority preemption, pending lines, and what contexts see of each other's accesses (D10) |
| [`interrupts/src/Runs.antt`](interrupts/src/Runs.antt) | Runs of the core, `IsFairOnCore`, `BoundedArrival` in place of `IsFair`, and `TerminatesOnCore` |
| [`interrupts/src/Preemptive.antt`](interrupts/src/Preemptive.antt) | `IsCorrectOnCore` and `IsVerifiedOnCore`, the statement for a program with handlers |
| [`interrupts/src/Proofs/Core.antt`](interrupts/src/Proofs/Core.antt) | A run of the core in which no handler starts is a run of the machine |
| [`src/Verified.antt`](src/Verified.antt) | `IsVerifiedBareMetal`, the statement of a program on a chip: `IsVerified` on `thumbv8m_main` with the chip's table, no input, and no device faults in the claim. `IsVerifiedOnEveryChip`, what the compiler checks: `IsVerified` with every chip's table, and `RulesOutFaults`, what one chip asks of the claim: that no access which has had its reply may fault |
| [`src/Proofs.antt`](src/Proofs.antt) | Proofs, which no statement names. `Faults.antt`: a run whose claim holds at every point and rules out faults never reaches an access that may fault, nor asks for one. `OnTheChip.antt`: `on_the_chip`, which gives `IsVerifiedBareMetal` on one chip from `IsVerifiedOnEveryChip` and `RulesOutFaults` |
| [`tests/src/Contracts.antt`](tests/src/Contracts.antt) | `Did` and `devices_of` on a driver's calls |
| [`tests/src/Gpio.antt`](tests/src/Gpio.antt), [`Rows.antt`](tests/src/Rows.antt) | A made-up GPIO register with two made-up silicon revisions, as a machine and as rows |
| [`tests/src/Clocked.antt`](tests/src/Clocked.antt) | A made-up register behind a clock gate, whose accesses fault while the clock is off, and a gate that faults on a value other than 0 or 1 |
| [`tests/src/Masking.antt`](tests/src/Masking.antt) | PRIMASK through nested critical sections |
| [`interrupts/tests/src/Preemption.antt`](interrupts/tests/src/Preemption.antt) | The NVIC's registers, which line may preempt which context, and what a handler and the context it preempts see of each other |
| [`interrupts/tests/src/OnCore.antt`](interrupts/tests/src/OnCore.antt), [`Shared.antt`](interrupts/tests/src/Shared.antt) | A runner for the core, and whole MIR programs on it: a counter shared with a handler, with and without critical sections, and nested priorities |
| [`tests/src/Statement.antt`](tests/src/Statement.antt) | The statement's table, and its claim ruling out a read of an unclocked register |
| [`tests/src/Programs.antt`](tests/src/Programs.antt) | Whole MIR programs on `thumbv8m_main`, run by the machine against the GPIO's rows and the masking rows: a read gives back what was written inside a critical section, and an unowned address, a device access on Linux and a bad mask fault |

Status: `has_intrinsic` gives every target the calls `device_read`, `device_write`, `mask_interrupts` and `restore_interrupts`, and `src/Platform.antt` and `src/Interrupts.antt` define what they mean. `src/Verified.antt` cites them in `IsVerifiedBareMetal` (D8), so this library is part of what a bare-metal claim means, and trusted. The library in `interrupts/` (`RattleInterrupts`) defines what a program with interrupt handlers means (D10, DESIGN.md §11), and its `src/` is trusted the same way. It isn't in `//bazel:stated_logic` until the compiler half of D10 needs it.

`Device.antt` and `Machine.antt` use AnTT's own libraries only, so `chip-model/` can define its machines in the same shape without naming Rattle. `Platform.antt` is the bridge, and mounts the semantics, as `Interrupts.antt` does.

```sh
cd rattle/logic/baremetal && antt check src && (cd tests && antt check src)
cd interrupts && antt check src && (cd tests && antt check src)
```
