# Bench records

Run records from the NUCLEO-H563ZI, committed as they came off the bench and never edited. The evidence report (`poc/evidence`) reads them.

| Folder | What ran |
|---|---|
| `replay/` | `run_replay.sh`: the rustc-built MCU firmware, loaded to SRAM, answering the seeded corpus (`vectors/gen.py 42 100000`) over the ST-LINK's virtual COM port, compared with rustc's x86 build of the stripped source |
| `showcase/` | Rattle's image (`chip/`) as it is now, with both modes: flashed to the H563 and answering the same corpus through `replay.py`, compared with the same reference, then the physical mode with PA0 unconnected. `chip.hex` and `chip.verdict.chip` are the files that ran, and the record names the HEX file's SHA-256, which the evidence report compares with the HEX file the build writes |
| `rattle-chip/` | The first Rattle image, replay mode only, kept as it ran |
| `latency/` | Trip latency for SR-046, in physical mode, measured with a logic analyzer on the marker pin and the PWM pin. `2026-12-23-cn7/` is the CN7 bench image (not the proved showcase on main) at the 32 MHz reset clock: the trip latches, but every step's marker is 32-40 µs, so SR-046 fails there |

`replay/2026-12-20-nucleo-h563zi.json` was run from a work-in-progress tree before PR 43 (its `source` says so). Its corpus is the one `vectors/gen.py 42 100000` generates on main (same SHA-256).
