# The backend for embedded targets

The backend splits Rattle's baseline code generator into a shared core and one plug-in per instruction set, starting with Armv8-M Mainline (Cortex-M33, STM32H563). This folder holds what that work measures and decides along the way.

| File | What it has |
|---|---|
| [x86-inventory.md](x86-inventory.md) | Every backend package, and what ties it to x86-64 and Linux. Generated |
| [x86-inventory.dot](x86-inventory.dot) | The same packages as a Graphviz graph of their deps, coloured by state. Generated |
| [inventory.py](inventory.py) | The script that writes both. Run it again after an upstream merge |
| [core-machine.md](core-machine.md) | The Core Machine's ops, read from what the baseline generator emits today |
| [baremetal-image.md](baremetal-image.md) | The bare-metal image: layout, start code, ELF and HEX, and what the claim trusts |
| [baremetal-claim.md](baremetal-claim.md) | The bare-metal claim and the stack bound: the statement, the frame-size interface with the shared core, and what each part owes the proof |

## What the inventory says

Counts are from upstream's commit of 17 December 2026. The inventory was made before the work began, and some of what it says has been dealt with since.

- **Almost nothing in the backend is free of x86.** Of 257 libraries, 131 name x86 themselves and 106 more sit on one that does. The 20 generic ones are small, except `object`, `refinement/instances`, `refinement/behavior` and the specializer's rules and passes. The crate attribute `#![targets("x86_64-linux")]`, on 159 crates, is not counted: it names the host that the compiler runs on, and that stays x86-64 Linux.
- **The `Processor` record is already generic, but `Implements` is not.** `refinement/function/src/Processor.antt` names no x86. `Agreement.antt` fixes the address space to `2^47` with x86-64's page size, and `Operations.antt` performs MIR's memory steps with `x86_64` as the target. So the Core Machine can be a `Processor` today, and making `Implements` take a `Target` is its own change, which every x86 proof downstream has to recheck.
- **Several passes require the target to be x86-64.** `passes/quick-specialize` states `declarations.target ≡ x86_64` in its contract (`src/lib.rt`, `src/library.rt`, `src/terms/make.rt` and their lemmas), and so do `passes/prune` and `passes/optimize`. The bare-metal profile runs the specializer, so that precondition had to be lifted for the freestanding `Target` to reach it.
- **The ABI's layouts are x86-64's.** `abi/layout` and `abi/tables` have 45 sites that require `x86_64`, and 307 `2^64`s. The shared core parametrises them by the word size.
- **A system call's result is an `i64`, and Linux takes six operands.** `refinement/function/src/Operations.antt` fixes `routine_result (system_call _ _) result = int i64 result` and allows `calls_system_with_six`. The freestanding target replies to `device_read` with an `i32` and has no Linux calls, so the shared core takes the result type from the target. Each device call stays a routine whose body is one access of its width, so it remains a trace event and never becomes a Core Machine `load` or `store`.
- **The 64-bit word is everywhere.** 9,455 `2^64`s in the backend, 689 in `codegen/baseline` and 931 in `codegen/common`. The quick and optimizing generators, which we leave alone, hold 7,066 of them.
- **Linux is concentrated.** 2,547 of the 3,392 Linux names are in `refinement/linux`, and 394 in `runtime`. The bare-metal claim and runtime replace both.

## What baseline emits

Counted in `codegen/baseline/src` (where the generator calls `emit`) and in `codegen/baseline/refinement/specs` (the `Internal` spec, which states the code that each part of MIR gets). Floats and vectors are left out.

| x86 instruction | in `src` | in the spec | Core Machine op |
|---|---:|---:|---|
| `Mov` (register, memory or immediate source) | 191 | 181 | `mov`, `load`, `constant` |
| `Alu` (`Add` 37, `Cmp` 43, `Sub` 23, `And` 20, `Xor` 19, `Or` 9, `Sbb` 7, `Adc` 5) | 158 | 132 | `alu`, `alu_imm`; `Cmp` folds into `branch_if` and `set`; `Adc`/`Sbb` into `alu_pair` |
| `Lea` | 25 | 36 | `address` |
| `Load`, `Store` (8, 16, 32 and 64 bits) | 46 | 45 | `load`, `store` |
| `ShiftImm`, `Shift` (`Shr` 14, `Shl` 12, `Sar` 1) | 26 | 38 | `shift`, `shift_imm` |
| `Imul`, `Mul` | 25 | 25 | `alu mul`, `multiply_wide` |
| `Cmov` | 13 | 23 | `select` |
| `MovAbs` | 12 | 12 | `constant` |
| `ZeroExtend`, `SignExtend` | 9 | 17 | `extend` |
| `Set` | 5 | 7 | `set` |
| `Bits` (`Popcnt`, `Lzcnt`, `Tzcnt`) | 7 | 4 | `count` (Thumb has `CLZ` and `RBIT`; `popcount` goes to a routine through `caps`) |
| `Div`, `Idiv`, `Cqo` | 6 | 9 | `divide` (32-bit only on the M33) |
| `Locked` (`Add` 3, `CompareSwap` 2, `Swap` 1) | 3 | 5 | none: `passes/atomics` makes them plain |
| `Relative` (`JumpIf` 39, `Call` 25, `Jump` 16, `LoadAddress` 14) | | | `branch_if`, `call`, `jump`, `address_of_symbol` |
| `CallIndirect`, `JumpIndirect`, `Ret` | 15 | 22 | `call_register`, `jump_register`, `return` |
| `Ud2` | 3 | 5 | `trap` |
| `Pause` | 1 | 3 | `hint` (`YIELD` on Thumb) |
| `Syscall` | 0 | 1 | none on bare metal |

Registers, by use in the spec: `rax` 377, `rcx` 182, `rdx` 148, `rsi` 120, `rdi` 93, `rbp` 69 (the frame base), `rsp` 57, then `r8` to `r11` for arguments, `r15` (the stack limit that `CheckStack` compares with) and `r14`. So the Core Machine needs six scratch registers, the stack pointer and a frame base. On the M33 that is `r0` to `r5`, `sp` and `r7` or `r11`, with `r12` (`ip`) left to the plug-in's own expansions. A stack limit register isn't needed: a static bound is proved instead of checking.

## Regenerating

```sh
docs/backend/inventory.py > docs/backend/x86-inventory.md
docs/backend/inventory.py --dot > docs/backend/x86-inventory.dot
dot -Tsvg docs/backend/x86-inventory.dot > /tmp/backend.svg   # to look at the graph
```

The instruction counts above come from these, run in `rattle/compiler/backend/codegen/baseline`:

```sh
grep -rhoE '\b(Mov|Alu|Lea|Load|Store|ShiftImm|Shift|Imul|Mul|Cmov|MovAbs|ZeroExtend|SignExtend|Set|Bits|Div|Idiv|Cqo|Locked|CallIndirect|JumpIndirect|Ret|Ud2|Pause|Syscall)\(' src | sort | uniq -c
grep -rhoE '\b(Mov|Alu|Lea|Load|Store|ShiftImm|Shift|Imul|Mul|Cmov|MovAbs|ZeroExtend|SignExtend|Set|Bits|Div|Idiv|Cqo|Locked|CallIndirect|JumpIndirect|Ret|Ud2|Pause|Syscall)\b' refinement/specs | sort | uniq -c
grep -rhoE '(AluOp|ShiftOp|Condition|BitsOp|LockedOp)::[A-Za-z]+|\b(Jump|JumpIf|Call|LoadAddress)\b' src | sort | uniq -c
```
