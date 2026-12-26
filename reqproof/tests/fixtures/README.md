# Test fixtures

The requirements in this folder are examples that Embedder wrote, not a real product's specification.

| Fixture | What it is |
|---|---|
| `codebeamer-2.1-swrs.reqifz` | The 800 V BMS example, below |
| `safety-monitor.reqif` | A smaller, hand-written ReqIF file in the same shape as a codebeamer export |
| `monitor/` | A small Rattle crate with named clauses, for the sign-off gate's tests |
| `dev-output.txt`, `dev-pass.txt` | Output in the format of a Rattle trial build, for the output parser's tests |

## The 800 V BMS example

An example software specification for the control unit of an 800 V battery management system (BMS): 23 requirements, `SWR-001` to `SWR-023`, from cell voltage acquisition and overcurrent detection to contactor control, diagnostics and the start-up self-test. Embedder wrote the requirements and entered them in a local codebeamer 2.1.0.3, and this file is codebeamer's own ReqIF export of that tracker.

`reqproof`'s tests use it because a real export has quirks that a hand-written file misses: the requirement's ID is only at the start of its title, items come in reverse order, and empty fields are left out. It is an input for tests, not a specification to build a battery system from, and none of its requirements are proved here.

To try it, from `reqproof/`:

```sh
bun install
cli=$PWD/src/cli.ts fixture=$PWD/tests/fixtures/codebeamer-2.1-swrs.reqifz
cd "$(mktemp -d)"
bun "$cli" init --key ReqIF.Name --key-pattern '^([A-Z]+-\d+)\s'
bun "$cli" import "$fixture"
bun "$cli" show SWR-010
```
