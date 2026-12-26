# Bench records

Run records from the NUCLEO-H563ZI, committed as they came off the bench and never edited. The evidence report (`poc/evidence`) reads them.

| Folder | What ran |
|---|---|
| `replay/` | The rustc-built MCU firmware (`mcu/`), loaded to SRAM, answering the seeded corpus (`vectors/gen.py 42 100000`) over the ST-LINK's virtual COM port, compared with rustc's x86 build of the stripped source |
| `showcase/` | Two of Rattle's images (`chip/`), each flashed to the H563 and answering the same corpus through [`replay.py`](replay.py), compared with the same reference. `run-record-cn7-100mhz.json` is the current image: 100 MHz, with its pins on CN7. Its HEX file and chip verdict are in `latency/next/`. `run-record.json`, `chip.hex` and `chip.verdict.chip` are the image before it, with PWM on PE9 and the ADC on PA0, whose physical mode also ran, with PA0 unconnected. Each record names its HEX file's SHA-256, which the evidence report compares with the HEX file the build writes |
| `rattle-chip/` | The first Rattle image, replay mode only, kept as it ran |
| `latency/` | Trip latency for SR-046, in physical mode, measured with a logic analyzer on the marker pin and the PWM pin. `next/` holds the current image, whose latency isn't measured yet. `2026-12-23-cn7/` is the CN7 bench image (not the proved showcase) at the 32 MHz reset clock: the trip latches, but every step's marker is 32-40 µs, so SR-046 fails there |

`replay/2026-12-20-nucleo-h563zi.json` was run from a work-in-progress tree (its `source` says so). Its corpus is the one `vectors/gen.py 42 100000` generates now (same SHA-256).
