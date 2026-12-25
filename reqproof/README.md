# reqproof

The requirements-to-proof command line tool: ReqIF import and export with codebeamer, triage, the sign-off gate, evidence write-back, and the driver for Rattle's builds. It is a plain, deterministic CLI with no model API of its own, and it ships with a skill for the user's coding agent. Owned by WS6 ([owners file](../owners/ws6-reqs.toml)).

## Status

| Milestone | State |
|---|---|
| M0 package skeleton, CI (`ci.sh`), single-binary build | done |
| M1 ReqIF 1.2 read and write (`.reqif`, `.reqifz`), lossless round trip, content hash per requirement | done |
| M2 store and state model, `init`, `import`, `status`, `show`, `triage set` | done |
| M4 sign-off gate: `signoff`, `verify`, `gate check-edit`, `gate install` | done |
| M3 Rattle runner: `check` (trial with `--only`, open goals by requirement), `check --verdict` (build, axioms) | done |
| M5 agent-facing commands: `next`, `scaffold` | done |
| M8 evidence and write-back: `export`, `evidence`, evidence bundles, `check --verdict` records evidence | done |
| M5 the skill (`skills/reqproof/SKILL.md`), `show --contract-only` for back-translation | done |

## Using it

```sh
bun install
bun src/cli.ts help
bun src/cli.ts inspect export.reqifz --key "Requirement ID"
bun src/cli.ts init --key ReqIF.Name --key-pattern '^([A-Z]+-\d+)\s'
bun src/cli.ts import export.reqifz
bun src/cli.ts status
bun src/cli.ts triage set SR-042 --class provable-now --rationale "A pure threshold check"
bun run build            # dist/reqproof, one binary
```

Every command takes `--json`. Exit status 0 means success, 1 a failed check or error, 2 a usage error.

## ReqIF

`src/reqif/xml.ts` is a small XML parser that keeps every byte it reads: writing back an unchanged document reproduces it exactly, and a changed element is the only one rewritten. That is what keeps codebeamer's round trip safe: `export` will change only reqproof's own attributes and leave identifiers, `LAST-CHANGE`, datatypes and XHTML as codebeamer wrote them.

A requirement's key comes from one attribute (`--key`, default `ReqIF.ForeignID`, codebeamer's item ID), and falls back to the `SPEC-OBJECT`'s `IDENTIFIER`. Its content hash is a SHA-256 over its type and attribute values, and leaves out:

- `LAST-CHANGE`, and attributes that change on every save (by default `Modified at`, `Modified by`, `Version`, and codebeamer 2.1's `ReqIF.ForeignModifiedOn` and `ReqIF.ForeignModifiedBy`, which a re-import of the write-back would otherwise change);
- reqproof's own write-back attributes (`VerificationStatus`, `SpecSignedBy` and the rest), so that writing evidence back doesn't make a requirement stale;
- XHTML namespace prefixes, attribute order and layout whitespace.

`tests/fixtures/codebeamer-2.1-swrs.reqifz` is a real export from a local codebeamer 2.1.0.3 (the SWRS tracker of [Embedder's 800 V BMS example](tests/fixtures/README.md), 23 items). In it, the ID is only at the start of `ReqIF.Name`, which is XHTML, so it needs `init --key ReqIF.Name --key-pattern '^([A-Z]+-\d+)\s'`. `ReqIF.ForeignID` is codebeamer's item number. Empty fields are left out, `SPEC-OBJECT`s come in reverse order (the order is in `SPECIFICATIONS`), and the XHTML prefix is `reqif-xhtml`. `tests/fixtures/safety-monitor.reqif` is a smaller synthetic file in the same shape.

## The store

`reqproof init` makes `.reqproof/` in the project, and every command finds it from the current folder upwards, as git does. It is plain JSON, meant to be committed:

| Path | What |
|---|---|
| `config.json` | Where keys come from (`keyAttribute`, and `keyPattern`, a regex with one group, for IDs written at the start of the name as in "SWR-001 Cell voltage acquisition"), the attributes left out of the hash, and the signers |
| `requirements/KEY.json` | The last imported version of each requirement, with when it was first imported, when its content last changed, and when it was withdrawn |
| `triage/KEY.json` | Its triage class, the rationale, any questions for its owner, and the requirement hash it was triaged against |
| `history.jsonl` | An append-only log of imports (what was added, changed, removed or restored) and triage decisions |
| `source/` | The last imported file, which `export` will patch |
| `signoffs/KEY.json` | The current sign-off: who, when, the requirement's hash, the hash of the source settings, the git commit, and the hash of every protected region in its chain |

An import matches items by `IDENTIFIER`, then by key, and refuses an item whose key changed, since clause names and sign-offs refer to keys.

## States

A requirement's state is derived from the store each time, never stored:

| State | When |
|---|---|
| `untriaged` | Imported, with no triage yet |
| `stale` | Its content hash differs from the one it was triaged against. Re-triage it. |
| `needs-clarification` | Triaged with questions for its owner |
| `needs-chip-model`, `verified-other-way` | Triaged out of proof for now |
| `drafting` | Triaged as provable now, not signed yet |
| `signed` | Signed, and the requirement, the signed regions and the source settings are all as they were signed |
| `signoff-revoked` | Signed, but something it bound changed. `show` and `verify` say what. |
| `withdrawn` | Gone from the latest import. It comes back as it was if it returns. |

`schemas/` holds the JSON Schemas of these files, generated by `bun run schemas`. A test fails if they fall behind the code.

## The sign-off gate

A requirement is tied to code by a named clause: SR-042's is `sr_042`, as in `ensures sr_042 { .. }`, and Rattle names its goal `returns-clause-sr_042`. List the crates that hold such clauses with `reqproof crates add poc/monitor`.

**What a sign-off binds**. For each function with a clause named for the requirement: its signature, its attributes, and every clause it has, including `requires` and the clauses of closures inside it. For each crate that holds one: every `#![..]` attribute and `ghost { .. }` import in its `.rt` files, every file under `specs/`, and its `BUILD.bazel` (so `proved = False`, `unproved` and `axioms` are covered). Also the requirement's content hash and the settings that compute it. Everything else, above all `proofs/` and function bodies, is free.

**Who signs.** `reqproof signers add NAME EMAIL` and `reqproof signoff KEY` run only at an interactive terminal, and refuse when `CI`, `GITHUB_ACTIONS` or `CLAUDECODE` is set. The signer is git's `user.email`, which has to be on the list. `signoff` prints every region it binds and asks the signer to type the key. It refuses a requirement that isn't triaged as provable now against its current text, or that has no clause.

This keeps an agent from signing by accident, not a determined one: an agent that clears those variables and fakes a terminal could still sign. The record that counts is the sign-off file in git, in a commit that a person makes or reviews. Signed git commits are the next step if that's needed.

**Three layers of enforcement:**

1. `reqproof gate check-edit` is a Claude Code `PreToolUse` hook for `Edit`, `MultiEdit`, `Write` and `NotebookEdit`. It works out the file as it would be after the edit, re-extracts the regions, and refuses (exit 2, with the reason for the agent) any edit that changes a signed chain, any edit under `.reqproof/`, and any edit it can't make sense of.
2. `reqproof verify` recomputes every chain and fails if any sign-off no longer matches. This catches what the hook can't see, such as `sed -i` from a shell.
3. A git pre-commit hook and CI run `verify`.

`reqproof gate install` adds the hook to `.claude/settings.json` as `reqproof gate check-edit || exit 2`, and writes the pre-commit hook. Claude Code blocks an edit only when its hook exits with 2, so the `|| exit 2` makes any other failure, such as `reqproof` missing from `PATH`, refuse the edit too. An older hook without it is upgraded. The skill, `skills/reqproof/SKILL.md`, tells the agent to check for the hook and run `gate install` if it is missing.

`reqproof show KEY --contract-only` prints the regions a sign-off would bind, with comments removed (`scaffold` copies the requirement into the spec as comments), so that a fresh agent can back-translate the contract without seeing the requirement.

**The extractor** (`src/gate/rattle.ts`) is lexical: it knows Rust's comments, strings, raw strings, characters and lifetimes, and AnTT's `--` and `{- -}` comments inside clauses. It reads 7,641 of the 7,643 `.rt` files in Rattle's tree (the other two are deliberately broken test inputs) and finds 44,213 `ensures` clauses where a plain search finds 44,274; the difference is clauses inside string literals and `macro_rules!` bodies. A file it can't read fails every sign-off in its crate. Known gaps, to close when Rattle can dump contracts with spans: clauses written by macros, specs reached in other crates, and statics' models in `proofs/Invariants.antt`.

## Driving Rattle

`reqproof check KEY` finds the functions with KEY's clause, works out their Bazel module (the nearest `MODULE.bazel` above the crate) and target (the crate's one `rattle_library` or `rattle_binary`), and runs `bazel run //PKG:NAME.dev -- --only F..`, where `F` is each function's name as Rattle prints it (`threshold_ok`, `impl-Monitor-reset`; with a trait impl it runs the whole crate). It reads each `error:` block and its `    goal NAME, line N : CLAIM` lines, and keeps the goals that belong to KEY: those in its functions, and any whose name holds `clause-sr_042`. It exits 0 only when the trial passes with none left. `check KEY --verdict` runs `bazel build //PKG:NAME` and reads `bazel-bin/PKG/NAME.verdict.axioms`.

The output parser follows the formats in `rattle/compiler/cli/rattle/src/sources.rt` and `compiler/proving/proof-terms/src/terms/text.rt`. Its fixtures (`tests/fixtures/dev-*.txt`) are written from those, not captured, so replace them with real runs once the compiler is built.

`reqproof scaffold KEY` writes `specs/SR042.antt` with the requirement's text as comments, the usual imports and a `sr_042_holds` stub, exports it from `specs/Lib.antt`, and prints the clause to paste. It refuses a crate that already has sign-offs, since a new spec file would revoke them (a sign-off binds all of its crate's `specs/`, so keep one safety function per crate).

`reqproof next [--all]` names what to do next and who does it, in order: re-triage or redraft what changed, prove what's signed, scaffold what has no clause, and ask a person to sign what's drafted.

## Evidence and write-back

`reqproof export` writes the last import back out (`.reqproof/source/`) with reqproof's own attributes filled in on every requirement, for codebeamer to re-import. It patches that file rather than rebuilding it, so every other byte stays as codebeamer wrote it, and it refuses to write anything if the result would change any requirement's own content hash. A `.reqifz` exports as a `.reqifz`, with its attachments kept. An item it changes gets a new `LAST-CHANGE`.

| Attribute | What |
|---|---|
| `VerificationStatus` | One of the statuses below |
| `VerdictId` | The Bazel label of the verdict, and the start of its executable's SHA-256 |
| `Axioms` | The verdict's axioms, one per line, or `none` |
| `Target` | What the verdict holds for, such as `x86_64-linux (host)` |
| `ToolVersions` | Rattle, Bazel and the rest, as the run recorded them |
| `LastVerified` | When that run finished |
| `SpecSignedBy`, `SpecSignedAt` | The current sign-off. Empty once it is revoked. |
| `TriageClass`, `OpenQuestions` | The triage, and its questions for the requirement's owner, one per line |
| `EvidenceURL` | Where the evidence bundle is, from `--evidence-url` |

If codebeamer's export already has a field of that name (an admin made it), `export` uses it: a text, wiki, date or choice field. A choice field needs a choice named like the status, or `export` stops and says which is missing. Otherwise it adds string attribute definitions, which codebeamer maps to fields when it imports. A read-only field stops the export.

**Statuses.** Each says what it rests on, and none claims more than the evidence holds:

| Status | When |
|---|---|
| `Proved` | Signed, and the newest verdict on exactly the signed requirement and chain passed with no axioms |
| `Proved with axioms` | The same, with axioms (listed in `Axioms`) |
| `Proof failed` | Signed, and that verdict failed |
| `Tested` | Signed, with no verdict, and a test run on the signed chain passed (for example the MCU binary in phase 0) |
| `Reviewed` | Signed, with no run on the signed chain yet |
| `Sign-off revoked` | Signed, but the requirement, the contract, a spec or the build rule changed since |
| `Changed since triage` | The requirement changed in codebeamer after it was triaged |
| `Not verified` | Anything else, including requirements triaged as verified another way or needing a chip model: `TriageClass` says which |

A verdict counts only for the requirement hash and the chain hash it ran on, so an edit makes it stale even before anyone signs again.

**Evidence records** are in `.reqproof/evidence/KEY.json`, with the run's own files (the verdict log) in `.reqproof/evidence/KEY/`. `reqproof check KEY --verdict` writes one after its full `bazel build`, taking the result from Bazel's exit status, the axioms from `NAME.verdict.axioms`, the target from the crate's `#![targets(..)]`, and the chain hash from the source as it was when the build started. One record is kept per kind (`proof` or `test`) and target. There is no command that lets an agent write one directly.

**Bundles.** `export --bundles DIR` also writes `KEY-evidence.zip` for each requirement with a run: the requirement, its triage, the sign-off with every region's hash, the run's record and files, and what was written back. The same inputs give the same bytes. `--evidence-url 'https://host/{key}/{file}'` puts each bundle's address in `EvidenceURL`, for wherever you upload them.

`reqproof evidence [KEY]` shows what `export` would write, and why, without writing anything.

**Tested on codebeamer 2.1.0.3** (a local instance, 20 Dec 2026), with its SWRS tracker of 23 items:

- An admin added the 11 fields to the tracker as plain Text fields. Then they had to be added to the ReqIF export's field list by hand.
- codebeamer's ReqIF import matched all 23 items by identifier, updated them and created none. It mapped the 11 attributes to the fields of the same names. It wouldn't start until every attribute in the file had a target, so "Assigned to" (empty everywhere) was set to "Ignore field". This version shows no preview of what an import will update or create.
- `TriageClass`, `OpenQuestions` (one question per line) and `VerificationStatus` arrived as written. Status, Summary and ASIL didn't change. A fresh export from codebeamer then re-imported into reqproof with nothing changed.
- Side effects to expect: codebeamer marks every link from a test case to an updated requirement as *Suspected*, which gives each of those test cases a new revision. A per-field setting (`omitSuspectedWhenChange`) looks meant to prevent that for reqproof's fields, but is untested. Its importer also re-escapes wiki text in descriptions (a `~` before some punctuation). The wording, and the next export, stay the same.
- Not yet tested with real values in `VerdictId`, `Axioms`, `Target`, `ToolVersions`, `LastVerified`, `SpecSignedBy`, `SpecSignedAt` and `EvidenceURL`.

## Checks

`./ci.sh` runs what CI runs: `bun run check` (Biome and `tsc`), `bun test`, and a compiled binary's smoke test.
