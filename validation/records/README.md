# Run records

The evidence: one folder per run, grouped by target (`h563-revX/` for the NUCLEO-H563ZI at silicon revision X, `qemu-an505/` for QEMU). A folder is named after the run's start date and the first eight characters of its run ID, and holds:

| File | What it is |
|---|---|
| `record.json` | The run record ([`format/record.schema.json`](../format/record.schema.json)). Verdicts cite a run by this file's SHA-256 |
| `results.jsonl.gz` | The results, gzipped. `record.json` holds the SHA-256 of the uncompressed file |
| `cases.jsonl.gz` | The suite the run used, gzipped, when no other folder holds it. Same rule for its hash. For an errata run it is the cell table |
| `run.json` | Example runs only, instead of `record.json`: the bench driver's output, with each image's HEX hash, the registers, the memory read back and each check. The images are beside it |
| `rx.jsonl.gz` | Errata runs only: every received word per cell, as the driver wrote it. The record's `driver.rx` holds the hash of the gzipped file itself |

Records are a trusted path: a run is committed as it came off the bench, never edited. `tests/test_records.py` checks every record against the schema and checks the hashes of its files.

## Runs

| Folder | What ran | Outcome |
|---|---|---|
| `qemu-an505/2026-12-20-34c20522` | The same 10,000 cases on QEMU 10.2.0 | Reference for the silicon run |
| `h563-revX/2026-12-20-6c97157c` | Self-test, 23 cases | 23 of 23 as expected |
| `h563-revX/2026-12-20-d524e40c` | 10,000 random data-processing cases, seed 1, up to four instructions | All agree with QEMU (`qemu-an505/2026-12-20-34c20522`) |
| `h563-revX/2026-12-20-9ae6fc9c` | ES0565 2.16.1 first pass, `mux` wiring: 675 cells of 1,000 frame pairs | Silent corruption in late-stop-bit cells; controls clean ([reproducer README](../errata/es0565-2.16.1/README.md#results-mux-wiring)) |
| `h563-revX/2026-12-20-127c4f5d` | ES0565 2.16.1 confirm pass, `mux` wiring: 25 cells of 10,000 pairs | Reproduced in `mux` mode; controls and filter cells clean. `wired` run pending |
| `h563-revX/2026-12-22-examples` | Rattle's six proved STM32H5 example images (`example`, `example_atomic`, `example_interrupt_h5`, `example_timer`, `hello`, `boost_sram`), flashed from their HEX files, run and read back over SWD. These `hello` and `boost_sram` are earlier versions, which drive PA5; on this board the green LED is PB0, so they lit no LED | Every image reached `rattle::hook` with no fault, and all 29 end-state checks passed. `run.json` is the bench driver's output; the HEX files are the images it ran |
| `h563-revX/2026-12-22-examples-pb0` | `hello` and `boost_sram` rebuilt after their LED moved to PB0, run the same way with the PB0 checks | Both reached `rattle::hook` with no fault, and all 18 checks passed, including GPIOB's clock and PB0 as a high output. With `hello` then left running from flash, LD1 (green) was seen lit. In both runs `hello` sent one byte from USART2, on no pin; it now sends a line from USART3, and hasn't run on the board since. The board's flash was restored and matched its copy from before the day's runs |
