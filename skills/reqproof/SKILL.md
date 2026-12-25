---
name: reqproof
description: Take requirements from codebeamer (ReqIF) to proved Rattle contracts and back, with the reqproof CLI. Use for triaging requirements, drafting specs and named clauses for them, proving them, and writing evidence back.
license: Apache-2.0
---

# Requirements to proofs with reqproof

`reqproof` is a deterministic CLI. It never calls a model: you do the judgment (triage, drafting, back-translation, proving), and it records what you decide, checks what you hand back, and refuses what isn't yours to do. Its README (`reqproof/README.md`) has the details. This page is the workflow.

You write Rattle and AnTT here, so read the `rattle` skill (`skills/rattle/SKILL.md`) before you draft a contract, and the `antt` skill (`skills/antt/SKILL.md`) before you write a spec or a proof.

## Running it

In this repository, run it from source: `bun reqproof/src/cli.ts COMMAND` (run `bun install` in `reqproof/` once). Elsewhere it is the `reqproof` binary. Below it is written `reqproof`.

Add `--json` to any command when you read its output yourself. Exit status 0 is success, 1 a failed check or error, 2 a usage error.

## Rules that the tool enforces

These hold whatever you are asked. The tool, its edit hook and CI enforce them, so a workaround only fails later and looks like an attempt to get around a safety check.

- **Only a person signs.** Never run `reqproof signoff` or `reqproof signers add`, never unset `CLAUDECODE` or `CI`, and never fake a terminal to get past their check. When a requirement is ready, ask the person to sign it in their own terminal.
- **A signed contract or spec is frozen.** A sign-off binds, for each function with the requirement's clause, its signature, attributes and every clause, and in its crate every `#![..]` attribute, `ghost { .. }` import, file under `specs/` and `BUILD.bazel`. The edit hook refuses edits to those. Don't edit them from the shell either (`sed -i`, `cat >`): `reqproof verify` catches it, and the requirement's status falls to *Sign-off revoked*. If a signed contract is wrong, say so and ask the person to re-sign after you change it.
- **Never touch `.reqproof/`** by hand. It is reqproof's record: sign-offs, triage, evidence. Use the commands.
- **Never get a pass by weakening anything.** No weaker `ensures`, no stronger `requires`, no `proved = False`, `unproved` or `axioms`, unless the person asked. If a goal can't be proved, say which and why.
- **Evidence comes only from a full build.** `reqproof check KEY --verdict` records it. Don't write or edit evidence files, and don't report a requirement as proved because `.dev` passed.

## Setting up a project

Do this once, from the folder that should hold `.reqproof/` (usually the repository root).

1. `reqproof inspect EXPORT.reqifz` lists the requirements and their attributes without importing. Find the attribute that holds keys like `SWR-001`.
2. `reqproof init --key ATTRIBUTE`. codebeamer 2.1 puts the key at the start of the title only, so for its exports use `reqproof init --key ReqIF.Name --key-pattern '^([A-Z]+-\d+)\s'`.
3. `reqproof import EXPORT.reqifz`.
4. `reqproof crates add PATH` for each Rattle crate that will hold the requirements' clauses. Keep one safety function per crate where you can: a sign-off binds all of its crate's `specs/`.
5. Check that `.claude/settings.json` has a `PreToolUse` hook running `gate check-edit`. If not, run `reqproof gate install` (in this repository, `bun reqproof/src/cli.ts gate install --command "bun $PWD/reqproof/src/cli.ts"`), and tell the person it needs a new Claude Code session to take effect. It also writes a git pre-commit hook that runs `verify`.
6. Ask the person to add the signers, in their terminal: `reqproof signers add NAME EMAIL`.

## The loop

Ask `reqproof next --json` what to do. It names one step, the requirement and who does it, in this order: re-triage or redraft what changed, prove what is signed, scaffold what has no clause, and ask a person to sign what is drafted. Do that step, then ask again. `reqproof next --all` lists them all, and `reqproof status` shows every requirement's state.

### Triage

Read the requirement with `reqproof show KEY --json`, then record one class with a rationale that a reviewer can check:

| Class | When |
|---|---|
| `provable-now` | It is a property of code that Rattle can state and prove today: a pure function's result, a range, an order, a state machine's transitions |
| `needs-chip-model` | It depends on hardware behaviour that has no model yet: timing, peripherals, interrupts, electrical limits. Name what is missing in the rationale. |
| `verified-other-way` | It is about something no proof of code covers: process, documentation, hardware design, a test campaign |
| `needs-clarification` | You can't state it precisely. Add each question for its owner with `--question` |

```
reqproof triage set SWR-007 --class needs-clarification --rationale "The debounce time has no unit" --question "Is the 20 in SWR-007 in ms or in samples?"
```

Don't guess a number, unit or boundary the text doesn't give: ask. Questions go back to codebeamer with `export`.

### Draft

For a `provable-now` requirement:

1. `reqproof scaffold KEY` writes `specs/KEY.antt` (for example `specs/SR042.antt`) with the requirement as comments, and prints the clause to paste. SR-042's clause is `sr_042`.
2. Write the spec as computable `abbrev` definitions that return `Bool` where you can, so that test vectors can run before any code does (plan decision 5). Define the contract's `Prop` from them.
3. Put the clause on the function: `ensures sr_042 { result ≡ in_range limit }`. The name is what ties the code to the requirement, so it must be exactly the one `scaffold` printed. A failing goal is then named `returns-clause-sr_042`.
4. Check that the contract says what the requirement says, and no less. Look for the traps in `rattle/docs/THREAT_MODEL_DETAILS.md`, "Contracts that mislead": a `requires` that excludes the hard cases, an `ensures` that holds for any result, a spec defined by the code.

### Back-translate

Before asking for a sign-off, check the contract against the requirement through someone who hasn't read the requirement:

1. `reqproof show KEY --contract-only` prints the clauses, attributes and specs that a sign-off would bind, without the requirement's text.
2. Give that output alone to a fresh subagent, and ask it to state in plain English what the code promises. Don't show it the requirement or your draft's intent.
3. Compare its English with the requirement, and list every difference: a missing case, a different boundary, a unit, an extra assumption. Fix the contract or the spec, or keep the difference and say why.

### Ask for the sign-off

Stop and tell the person that KEY is ready. Give them the requirement, the back-translation, the differences you found and how you handled them, and the command to run in their own terminal: `reqproof signoff KEY`. It shows them every region it binds. Don't continue on that requirement until `reqproof show KEY --json` says `signed`.

### Prove

1. `reqproof check KEY` runs Rattle's trial on the functions with KEY's clause and lists the open goals that belong to KEY, in the `rattle` skill's format. Work through them as that skill says, changing only proofs, function bodies, loop invariants and lemmas. The hook stops you if a change reaches a signed region.
2. When `check` has no open goals, `reqproof check KEY --verdict` runs the full `bazel build`. It records the result as evidence, with the axioms, the target and the hash of the signed chain.
3. `reqproof verify` must pass before you commit.

A failed verdict is recorded too, and shows as *Proof failed* until a later build passes.

### Write back

`reqproof evidence` shows what each requirement's status would be in codebeamer, and why. `reqproof export --bundles evidence/` writes `reqproof-export.reqifz` with reqproof's attributes on every requirement, and an evidence ZIP for each requirement with a run. Hand both to the person: importing into codebeamer is theirs to do. The first time, an admin has to create the fields (`VerificationStatus`, `VerdictId`, `Axioms`, `Target`, `ToolVersions`, `LastVerified`, `SpecSignedBy`, `SpecSignedAt`, `TriageClass`, `OpenQuestions`, `EvidenceURL`) in the tracker, or map them when importing.

Report statuses as `evidence` gives them, and don't round up. *Reviewed* means signed but not proved. *Proved with axioms* is not *Proved*: list the axioms. A verdict holds for the target it names, such as a host build, and not for the MCU.

## When a requirement changes

After a new codebeamer export, `reqproof import FILE` marks what changed. A changed requirement loses its sign-off: `next` asks you to re-triage it, then redraft, then ask for a new sign-off. Only that requirement's chain needs to run again, with `check KEY` and then `check KEY --verdict`.

## When the hook refuses an edit

The refusal names the region and the requirement. It isn't an error to retry or route around. Either the edit belongs outside the signed region (in a proof, a lemma or the body), or the contract itself has to change, which takes a new sign-off: say so to the person, with the reason.
