# Case format, results and run records (v0)

This is the format every validation run uses, whatever runs it: the executable model, QEMU or the board. Verdicts cite runs by their record, so these files are the evidence and must outlive the bench tooling that produced them.

| File | What it holds |
|---|---|
| [`case.schema.json`](case.schema.json) | One case: an initial state and one to four instructions |
| [`result.schema.json`](result.schema.json) | What one target did with one case |
| [`record.schema.json`](record.schema.json) | The summary of one run: target, revision, stub, suite and results hashes, counts |
| [`profiles/`](profiles) | Profiles: where the code, data and stack sit, and the system configuration a case runs under |

Cases and results are JSON Lines, one object per line. `python3 -m vcase check FILE` checks a case file; `python3 -m vcase compare A B` compares two result files.

## Cases

```json
{"id":"st-adds-overflow","profile":"armv8m-main/v0","code":["1840"],"regs":{"r0":"0x7fffffff","r1":"0x00000001"}}
```

- `id` is unique within its file. Generators put their name and seed in `gen`, so a case can be made again.
- `profile` fixes everything the case doesn't say. The only profile so far is `armv8m-main/v0` (below).
- `code` lists one to four instructions. A 16-bit instruction is 4 hex digits; a 32-bit one is 8, first halfword first, as the Arm ARM prints it (`fb90f2f1` is `sdiv r2, r0, r1`). The checker refuses a 16-bit entry that starts a 32-bit encoding, and the reverse.
- `regs` sets r0 to r12 and lr. A missing register starts at 0. sp and pc come from the profile, so a case is the same wherever the harness lives.
- `apsr` sets N, Z, C, V, Q and GE (mask `0xf80f0000`). `fp` sets FPSCR and S0 to S31; both default to 0.
- `mem` gives the first bytes of the data window; the rest of the window starts at 0.

Words are written `0x` and 8 lower-case hex digits, bytes as lower-case hex, so files diff cleanly and hash the same everywhere.

### Profile `armv8m-main/v0`

Armv8-M Mainline with the FP and DSP extensions, the Cortex-M33 in the STM32H563. The addresses lie in the first 32 KB of SRAM at `0x20000000`, which both the H563 and QEMU's `mps2-an505` have.

| | |
|---|---|
| Code slot | `0x20004000` to `0x200041ff`, filled with `svc #0xef` (`dfef`) |
| Case code | starts at `0x20004100`, followed by the end marker `svc #0xee` (`dfee`) |
| Data window | `0x20005000`, 256 bytes |
| sp | `0x20006000` (the process stack) |
| Mode | Thread, privileged, process stack, FP enabled and active |
| CCR | DIV_0_TRP = 0, UNALIGN_TRP = 0 |
| SHCSR | MemManage, BusFault, UsageFault and SecureFault enabled, so a fault is taken as itself, not as HardFault |
| FPCCR | ASPEN = 1, LSPEN = 0 (FP state is stacked at once, never lazily) |
| Watchdog | SysTick ends a case after 0x100000 cycles |

A case ends when it reaches the end marker, branches onto the fill, runs an SVC of its own, faults or times out. Generators keep cases inside these rules: no writes outside the data window and the stack below sp, no changes to system registers, and no case that ends inside an IT block. A case that breaks them can disturb the harness, and its result is set aside.

## Results

```json
{"id":"st-adds-overflow","target":"qemu","stop":"end","exception":11,"regs":{"r0":"0x80000000",...,"sp":"0x20006000","pc":"0x20004104"},"xpsr":"0x91100000","fp":{...},"mem":"0000..."}
```

- `stop` says how the case ended: `end`, `escape`, `svc`, `fault` or `timeout`. The model adds `stuck` (it has no answer), and any target may report `error` (the harness failed). Both are set aside and counted, never scored.
- `exception` is the exception that ended it: 11 for the SVCs, 15 for the watchdog, 3 to 7 for faults.
- `regs` are the final registers. `pc` is the stacked return address: just after the SVC for `end`, `escape` and `svc`, and the faulting instruction for a fault.
- `xpsr` is as stacked, with bit 9 (stack realignment) cleared.
- `fault` carries CFSR and HFSR, with MMFAR and BFAR when CFSR marks them valid.
- `frame: false` means the exception frame couldn't be stacked (for example, the case moved sp somewhere unwritable). r0 to r3, r12, lr, sp, pc, xpsr and the FP state are then unknown and left out.
- `mem` is the whole data window afterwards, so memory writes are a byte diff against the case.
- `free` (model only) lists fields that the architecture leaves UNKNOWN. Any value is accepted there, and the other side's value is still logged, so a later `measured` profile can narrow it.

### Comparing results

Two results agree when they have the same `stop`, `exception`, registers, `mem`, FPSCR and S registers, and, for faults, the same CFSR and HFSR (and MMFAR or BFAR when both mark them valid). xPSR is compared under `0xff0ffc00`: N Z C V Q, GE, T and the IT bits. That leaves out SFPA (bit 20), which depends on the security state the harness runs in, not on the instruction. Cycle counts and timing are never compared.

## Run records

Each run writes `results.jsonl` and `record.json` side by side. The record names:

- the suite file and its SHA-256, and the results file and its SHA-256;
- the target. For silicon: board, part, `DBGMCU_IDCODE`, the revision letter it maps to, and the 96-bit unique ID, all read from the chip at the start of the run. For an emulator: its name, version and machine;
- the stub (platform and SHA-256 of its ELF) and the driver (name and version; for silicon, the probe and its firmware, and the OpenOCD commit). Never the driver's internals, so the temporary bench driver can be replaced without touching a record;
- the `chip-model/` commit the run was compared against, if any;
- counts by `stop`.

A verdict cites a record by the SHA-256 of `record.json`. Signing and committing silicon records is the run procedure's job (record v1).
