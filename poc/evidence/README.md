# Evidence report

Builds a showcase's evidence report from its build and bench outputs: the claim boundary first, then traceability from each requirement to its spec, clause, goal and crate, the English back-translation of each spec definition, the axioms, and the validation record. A result with no file behind it shows as **missing**, never as passed, and the report says what would produce it.

| File | What it is |
|---|---|
| [`h5-monitor.toml`](h5-monitor.toml) | What the H5 monitor's report claims: the statement said first, each claim with the evidence that backs it, the trusted base, the board and silicon revision, and the demo moments. The wording is the claim, so a person reviews changes to it |
| [`collect.sh`](collect.sh) | Runs what this machine can (the proved build, the x86 differential, the demo moments, `reqproof verify`), writes their outputs to a bundle, and then the report |
| [`report.py`](report.py) | Writes `report.md`, `report.html` (self-contained, prints to PDF) and `report.json` from a bundle. It reads files and runs nothing |

## Use

```sh
poc/evidence/collect.sh poc/evidence/h5-monitor.toml evidence-out          # build, then report
python3 -I poc/evidence/report.py poc/evidence/h5-monitor.toml evidence-out # report again, after adding records
```

CI does the same in the Showcase job of every run that touches `poc/`: it prints `report.md` to the log and keeps the bundle and report as the run's `evidence-report` artifact for 30 days.

`collect.sh` passes any further arguments to Bazel, and the report lists them. For a verdict that a report will cite, add `--config=evidence` in a fresh output base, so that every proof is checked again rather than taken from the remote cache. Add `--config=proved-image` too, so that a chip image's HEX file is written by the image tool that its own verdict built; the report says which it was. CI's collection passes both. `COLLECT_MOMENTS=0` skips the demo moments, which rebuild copies of the module. `RATTLE_PROVENANCE=FILE` names the compiler's `provenance.json` when `gcloud` can't fetch it from the store.

## The bundle

| Path | Written by | What the report takes from it |
|---|---|---|
| `meta.json` | `collect.sh` | The commit and whether the tree was clean, and the Rattle compiler's SHA-256, key and provenance (bootstrapped or rebuilt) |
| `proof/build.log`, `proof/build.exit` | `collect.sh`: `bazel build //...` in the showcase | Exit 0 proves every traced goal. Otherwise a requirement whose goal the log names fails |
| `proof/axioms/*` | `collect.sh`: each `NAME.verdict.axioms` that `bazel cquery --output=files` names, after a passing build only | The axioms each verdict lists. A program writes the list only when its build lists `axioms`, so with none, a passing build and `proof/outputs.txt` (cquery's list of what the build wrote), the host verdicts list none. A chip image's list belongs to its chip verdict, not to the host claim |
| `proof/chips/*`, `proof/images.json` | `collect.sh`: each `NAME.verdict.chip`, and the SHA-256 of its HEX file | The chip verdict, and whether the image a replay record ran is byte for byte the one this commit builds |
| `differential/x86.json` | `collect.sh`: the proved host binary and rustc's runner on `vectors/gen.py 42 100000` | Legs (i) and (ii) of the differential |
| `moments/{a,b,c}.log`, `.exit` | `collect.sh`: the `demo/` scripts | Each script checks its own outcome, so exit 0 means it showed what it should |
| `review/verify.json`, `.exit` | `collect.sh`: `reqproof verify`, if the store exists | Whether every sign-off still matches its chain |
| `bench/replay/*.json` | By hand, from the bench host: `replay.py`'s run record | Leg (iii): the H5 against the reference, with board, revision, unique ID and corpus hash. It must be the configured revision and at least `min_steps` steps with no mismatch, and its corpus is compared with the x86 differential's |
| `bench/latency/*.json` | By hand: the SR-046 measurement, with a `result` field | Trip latency |

Bench records can also be committed, and the config's `[bench]` names them by path from the repository's root. The H5 monitor's are in `poc/h5-monitor/bench/`. `replay_chip` names the records of an image that Rattle built: leg (iv), checked as leg (iii) is, and its `image_sha256` against the HEX files the build wrote. The chip replay row uses the newest record of an image this build wrote; with none, a run of an earlier image shows as recorded, not passed, and a latency record counts only when its `image_sha256` is an image this build wrote; the others are listed, not counted. For ES0565 2.16.1, `[bench.erratum]` names WS4's run folders in `validation/records/` and the cell the demo shows. The report checks each run's results against the SHA-256 in its `record.json`, and passes the erratum when that cell corrupts frames without the filter, none with it, and every cell without a glitch is clean.

Sign-offs come from the reqproof store (`.reqproof/signoffs/`) nearest the showcase. The report names the signer, not their address.

The report lists the SHA-256 of every file it read, and flags a bench record whose `commit` or `source` differs from the bundle's commit.

## Checks

`poc/ci.sh` runs `python3 -I -m unittest discover -s evidence/tests`. Python 3.11 or later, standard library only.
