# Validation

Evidence that each chip model matches its silicon: the case format, the generators, and the per-run records (board, part, silicon revision, commit, result). Owned by WS4 ([owners file](../owners/ws4-validation.toml)).

The bench driver that runs these cases on a board isn't part of this repository. This folder holds only what the cases and their records need, so the driver can be replaced without touching a record.

| Folder | What it holds |
|---|---|
| [`format/`](format/README.md) | The case format, results, run records (v0) and profiles, as JSON Schema |
| [`vcase/`](vcase) | Python tools for the format: `python3 -m vcase check` and `compare` |
| [`stub/`](stub/README.md) | The batch stub: firmware that runs a table of cases on a Cortex-M33 and writes back their results. The same source runs on QEMU and on the board |
| [`emu/`](emu) | The QEMU pre-filter: `emu/qemu.py` runs a case file on `mps2-an505` through the stub |
| [`isa/`](isa) | Instruction cases: the self-test suite with hand-checked expected results, and `gen_dp.py`, random data-processing cases for checking the harness |
| [`errata/`](errata) | One reproducer per erratum per revision. [`es0565-2.16.1`](errata/es0565-2.16.1/README.md) is the USART noisy-RX reproducer for revision X (design) |
| `tests/` | Tests of the format, the tools, and the stub on QEMU |

## Checks

CI runs [`ci.sh`](ci.sh) whenever anything in this folder changes. It needs Python 3.11 or later, `qemu-system-arm` and the Arm GNU toolchain (`gcc-arm-none-eabi`; it installs both with apt if they're missing), and installs `requirements.txt` into `.venv/`. There is no board in CI: silicon runs are manual.

```sh
validation/ci.sh                                   # everything CI runs
python3 -m vcase check cases.jsonl                 # from validation/
python3 -m vcase compare a/results.jsonl b/results.jsonl
python3 isa/gen_dp.py --count 10000 --seed 1 > /tmp/dp.jsonl
python3 emu/qemu.py /tmp/dp.jsonl --out /tmp/dp-qemu  # results.jsonl and record.json
```
