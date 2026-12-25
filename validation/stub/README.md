# Batch stub

Firmware that runs a table of cases (the format in [`../format`](../format/README.md), packed by [`vcase/abi.py`](../vcase/abi.py)) and writes one result block per case. It is the batch mode of the WS4 plan: no flash write per case and no debugger round trip per case, so QEMU runs about 5,000 cases a second. The same source runs on QEMU and on the board, so a disagreement between them is about the core, not the harness.

| File | Does |
|---|---|
| `abi.h` | The case table and result layout, and the profile's addresses. Tests check it against `format/profiles/armv8m-main-v0.json` and `vcase/abi.py` |
| `entry.S` | Vectors, `run_case` (loads the state and branches to the slot), `capture` (every exception lands here) and `case_exit` |
| `stub.c` | Sets up the system configuration, then for each case fills the slot, copies the data window, arms the SysTick watchdog, runs it and records the result |
| `platform/` | Where the table and results live, and how the run ends. `qemu-an505` loads the table at `0x38000000` and writes `results.bin` over semihosting |

## How a case runs

1. `run_case` saves the stub's registers on the main stack, sets the process stack to the profile's sp, loads S0 to S31 and FPSCR, switches Thread mode to the process stack, loads APSR, lr and r0 to r12, and branches to the slot.
2. The case runs until it reaches the end marker (`svc #0xee`), lands on the fill (`svc #0xef`), faults, or SysTick fires.
3. `capture`, in Handler mode on the main stack, saves r4 to r11 and S16 to S31 straight from the registers. `capture_frame` takes r0 to r3, r12, lr, pc, xPSR, S0 to S15 and FPSCR from the stacked frame, reads CFSR, HFSR, MMFAR and BFAR, clears them and any pending SVC or fault, and builds a fresh frame on a scratch stack that returns to `case_exit`.
4. `case_exit` switches back to the main stack, clears PRIMASK, FAULTMASK and BASEPRI, and returns to the loop, which copies the data window into the result.

FP state is stacked eagerly (`FPCCR.LSPEN = 0`) and read from the frame, because exception entry may clear S0 to S15 (QEMU does, in Secure state). If stacking itself fails (the case moved sp somewhere unwritable), the result says `frame: false` and leaves out what the frame would have held.

## Platforms

- `qemu-an505`: QEMU `mps2-an505`, Secure state, code in SSRAM1 at `0x10000000`, table and results in SSRAM2. `emu/qemu.py` builds and runs it.
- `h563`: the STM32H563 on the NUCLEO-H563ZI. The bench driver loads the stub at `0x20008000` and the table at `0x20010000` over SWD (OpenOCD, CPU access port AP1) and starts it; nothing is written to flash. The stub sets VTOR, sets `ACTLR.DISDEFWBUF` so bus faults are precise, invalidates ICACHE if it is on, and ends on `bkpt` so the driver can read the result block at `0x20028000`. It runs in Non-secure state (TZEN off); comparisons ignore SFPA for that reason.

First silicon run (20 Dec 2026, revision X, UID `303239333035510400610028`): the self-test matched 23 of 23, and 10,000 random data-processing cases agreed with QEMU on every case.

Build with `make PLATFORM=qemu-an505` (needs `arm-none-eabi-gcc`).
