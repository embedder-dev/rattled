#!/usr/bin/env python3
"""Builds a showcase's evidence report from its sources and a bundle of build and bench outputs.

    report.py CONFIG BUNDLE [--showcase DIR] [--out DIR]

CONFIG is the showcase's claims file (h5-monitor.toml). BUNDLE is the folder that collect.sh fills,
plus any bench records copied into it (README.md lists the files). The report goes to OUT (default
BUNDLE) as report.md, report.html and report.json.

The report states only what the files show. A result that has no file is "missing", and the report
says what would produce it. Nothing here runs a build or a test.
"""

import argparse
import gzip
import hashlib
import html
import json
import re
import sys
import textwrap
import xml.etree.ElementTree as ET
from datetime import datetime, timezone
from pathlib import Path

import tomllib

PROVED = "proved"
PASSED = "passed"
FAILED = "failed"
MISSING = "missing"
SHOWN = "shown"
SIGNED = "signed"
UNSIGNED = "not signed"
RECORDED = "recorded"
NOTE = "note"

GOOD = {PROVED, PASSED, SHOWN, SIGNED}
BAD = {FAILED}

REQIF_NS = "{http://www.omg.org/spec/ReqIF/20110401/reqif.xsd}"
OPT_OUT = re.compile(r"^\s*(proved\s*=\s*False|unproved\s*=)", re.MULTILINE)


class Inputs:
    """Every file the report read, with its SHA-256, so a reader can check the report against them."""

    def __init__(self, roots):
        self.roots = roots
        self.files = {}

    def read(self, path):
        data = path.read_bytes()
        self.files[self.name(path)] = hashlib.sha256(data).hexdigest()
        return data.decode("utf-8", errors="replace")

    def name(self, path):
        for label, root in self.roots:
            try:
                relative = path.resolve().relative_to(root.resolve()).as_posix()
                return f"{label}/{relative}" if label else relative
            except ValueError:
                continue
        return path.as_posix()

    def json(self, path):
        return json.loads(self.read(path))

    def bytes(self, path):
        data = path.read_bytes()
        self.files[self.name(path)] = hashlib.sha256(data).hexdigest()
        return data


def tail(text, lines=20):
    rows = [row for row in text.rstrip("\n").split("\n")]
    return "\n".join(rows[-lines:])


def read_exit(inputs, path):
    if not path.exists():
        return None
    text = inputs.read(path).strip()
    try:
        return int(text)
    except ValueError:
        return None


# Sources


def read_requirements(inputs, path):
    """The requirements of a ReqIF file, in document order: key, title and text."""
    if not path.exists():
        return []
    root = ET.fromstring(inputs.read(path))
    names = {}
    for definition in root.iter():
        if definition.tag.startswith(REQIF_NS + "ATTRIBUTE-DEFINITION-"):
            names[definition.get("IDENTIFIER")] = definition.get("LONG-NAME")
    requirements = []
    for item in root.iter(REQIF_NS + "SPEC-OBJECT"):
        values = {}
        for value in item.iter():
            if not value.tag.startswith(REQIF_NS + "ATTRIBUTE-VALUE-"):
                continue
            ref = next((r.text for r in value.iter() if r.tag.endswith("-REF") and r.text in names), None)
            name = names.get(ref)
            if name is None:
                continue
            if value.get("THE-VALUE") is not None:
                values[name] = value.get("THE-VALUE")
            else:
                content = value.find(REQIF_NS + "THE-VALUE")
                text = "".join(content.itertext()) if content is not None else ""
                values[name] = " ".join(text.split())
        key = values.get("ReqIF.ForeignID") or item.get("LONG-NAME") or item.get("IDENTIFIER")
        requirements.append({"key": key, "title": values.get("ReqIF.Name", ""), "text": values.get("ReqIF.Text", "")})
    return requirements


def find_definition(text, name):
    """The English reading (the comment lines just above) and the text of an AnTT definition."""
    lines = text.split("\n")
    head = re.compile(r"^(?:(?:abbrev|def|data|record|opaque)\s+)?(?:pub\s+)?«?" + re.escape(name) + r"»?(?:\s|:|$)")
    for index, line in enumerate(lines):
        if not head.match(line):
            continue
        reading = []
        above = index - 1
        while above >= 0 and lines[above].startswith("--"):
            reading.insert(0, lines[above][2:].strip())
            above -= 1
        body = [line]
        below = index + 1
        while below < len(lines) and lines[below].strip() and not lines[below].startswith("--"):
            if re.match(r"^(?:abbrev|def|data|record|opaque)\s", lines[below]):
                break
            body.append(lines[below])
            below += 1
        return " ".join(reading) or None, "\n".join(body)
    return None, None


def balanced(text, start):
    """The text from the brace at START to its closing brace."""
    depth = 0
    for index in range(start, len(text)):
        if text[index] == "{":
            depth += 1
        elif text[index] == "}":
            depth -= 1
            if depth == 0:
                return text[start : index + 1]
    return None


def find_clause(showcase, inputs, crate, path, clause):
    """The text of `ensures CLAUSE { .. }` on the function PATH (crate::..::name) in the crate's src/."""
    function = path.split("::")[-1]
    src = showcase / crate / "src"
    for file in sorted(src.rglob("*.rt")) if src.is_dir() else []:
        text = inputs.read(file)
        for found in re.finditer(r"\bfn\s+" + re.escape(function) + r"\b", text):
            match = re.compile(r"\bensures\s+" + re.escape(clause) + r"\s*\{").search(text, found.end())
            if not match:
                continue
            following = re.compile(r"\bfn\s+\w+").search(text, found.end())
            if following and following.start() < match.start():
                continue
            line_start = text.rfind("\n", 0, match.start()) + 1
            body = text[line_start : match.end() - 1] + balanced(text, match.end() - 1)
            return textwrap.dedent(body), inputs.name(file)
    return None, None


def has_function(showcase, inputs, crate, path):
    function = path.split("::")[-1]
    src = showcase / crate / "src"
    for file in sorted(src.rglob("*.rt")) if src.is_dir() else []:
        if re.search(r"\bfn\s+" + re.escape(function) + r"\b", inputs.read(file)):
            return inputs.name(file)
    return None


def is_total(showcase, inputs, crate):
    lib = showcase / crate / "src" / "lib.rt"
    return lib.exists() and re.search(r"^#!\[total\]", inputs.read(lib), re.MULTILINE) is not None


def read_trace(inputs, showcase, path):
    if not path.exists():
        return {}
    trace = tomllib.loads(inputs.read(path))
    for key, entry in trace.items():
        specs = []
        for ref in entry.get("specs", []):
            file, _, name = ref.partition(":")
            spec_path = showcase / file
            reading = definition = None
            if spec_path.exists():
                reading, definition = find_definition(inputs.read(spec_path), name)
            specs.append({"ref": ref, "file": file, "name": name, "reading": reading, "definition": definition})
        entry["spec_details"] = specs
        clauses = []
        crates = [label.lstrip("/").split(":")[0] for label in entry.get("crates", [])]
        for ref in entry.get("clauses", []):
            parts = ref.split()
            clause = {"ref": ref, "text": None, "where": None, "found": True, "note": None}
            if len(parts) == 2 and "::" in parts[0]:
                text, where = find_clause(showcase, inputs, parts[0].split("::")[0], parts[0], parts[1])
                clause.update(text=text, where=where, found=text is not None)
            elif len(parts) == 1 and "::" in parts[0]:
                where = has_function(showcase, inputs, parts[0].split("::")[0], parts[0])
                clause.update(where=where, found=where is not None, note="its contract, as a whole")
            elif ref.startswith("#![total]"):
                partial = [crate for crate in crates if not is_total(showcase, inputs, crate)]
                clause.update(
                    found=not partial,
                    note="every crate in the chain is #![total]" if not partial else "not #![total]: " + ", ".join(partial),
                )
            clauses.append(clause)
        entry["clause_details"] = clauses
        trace[key] = entry
    return trace


def scan_opt_outs(inputs, showcase):
    hits = []
    for build in sorted(showcase.rglob("BUILD.bazel")):
        if any(part.startswith("bazel-") for part in build.relative_to(showcase).parts):
            continue
        text = inputs.read(build)
        for match in OPT_OUT.finditer(text):
            line = text.count("\n", 0, match.start()) + 1
            hits.append(f"{build.relative_to(showcase).as_posix()}:{line}: {match.group(1).strip()}")
    return hits


def count_lines(showcase, crates):
    sizes = {"code": 0, "specs": 0, "proofs": 0}
    for label in crates:
        crate = showcase / label.lstrip("/").split(":")[0]
        for kind, folder, pattern in (("code", "src", "*.rt"), ("specs", "specs", "*.antt"), ("proofs", "proofs", "*.antt")):
            for file in (crate / folder).rglob(pattern) if (crate / folder).is_dir() else []:
                sizes[kind] += sum(1 for row in file.read_text(errors="replace").split("\n") if row.strip())
    return sizes


def find_signoffs(inputs, showcase):
    for folder in [showcase, *showcase.parents]:
        store = folder / ".reqproof" / "signoffs"
        if store.is_dir():
            return {file.stem: inputs.json(file) for file in sorted(store.glob("*.json"))}
        if (folder / ".git").exists():
            break
    return {}


# Bundle


def json_files(inputs, folder):
    return [(file, inputs.json(file)) for file in sorted(folder.glob("*.json"))] if folder.is_dir() else []


def committed_files(inputs, root, patterns):
    files = sorted({file for pattern in patterns for file in root.glob(pattern) if file.is_file()})
    return [(file, inputs.json(file)) for file in files]


def ws4_run(inputs, folder):
    """One of WS4's run records (validation/records), with its results checked against its hash."""
    run = {"folder": inputs.name(folder), "problems": [], "cells": [], "record": {}}
    if not (folder / "record.json").exists():
        run["problems"].append("no record.json")
        return run
    run["record"] = inputs.json(folder / "record.json")
    results = folder / "results.jsonl.gz"
    if not results.exists():
        run["problems"].append("no results.jsonl.gz")
        return run
    data = gzip.decompress(inputs.bytes(results))
    if hashlib.sha256(data).hexdigest() != run["record"].get("results", {}).get("sha256"):
        run["problems"].append("its results don't match the SHA-256 in record.json")
    run["cells"] = [json.loads(line) for line in data.decode().split("\n") if line.strip()]
    return run


def corrupted(counts):
    return sum(counts.get(name, 0) for name in ("silent", "lost", "extra", "unexplained"))


def clean(cell):
    return cell.get("counts", {}).get("clean") == cell.get("pairs")


def erratum_state(config, runs, demo):
    if not runs:
        return MISSING, "No ES0565 2.16.1 run record", None
    problems = [f"{run['folder']}: {problem}" for run in runs for problem in run["problems"]]
    for run in runs:
        revision = run["record"].get("target", {}).get("revision")
        if config.get("revision") and revision and revision != config["revision"]:
            problems.append(f"{run['folder']} is from revision {revision}, not {config['revision']}")
    if problems:
        return FAILED, "; ".join(problems), None
    for run in reversed(runs):
        cells = run["cells"]
        same = [cell for cell in cells if all(cell.get(key) == value for key, value in demo.items())]
        glitch = [cell for cell in same if not cell.get("filter")]
        filtered = [cell for cell in same if cell.get("filter")]
        if not (glitch and filtered):
            continue
        controls = [cell for cell in cells if cell.get("width") == 0]
        shown = {"run": run["folder"], "glitch": glitch[0], "filtered": filtered[0], "controls": controls}
        bad = corrupted(glitch[0]["counts"])
        summary = (
            f"In {run['folder'].rsplit('/', 1)[-1]}, the demo cell corrupted {bad:,} of {glitch[0]['pairs']:,} frame pairs "
            f"without the filter and {corrupted(filtered[0]['counts']):,} with it; "
            f"{sum(clean(cell) for cell in controls)} of {len(controls)} cells with no glitch were clean"
        )
        if bad and clean(filtered[0]) and all(clean(cell) for cell in controls):
            return PASSED, summary, shown
        return FAILED, summary, shown
    return RECORDED, "No run holds the demo cell both with and without the filter: read the records", None


def proof_state(inputs, bundle):
    build_exit = read_exit(inputs, bundle / "proof" / "build.exit")
    log_path = bundle / "proof" / "build.log"
    log = inputs.read(log_path) if log_path.exists() else ""
    axioms = {}
    folder = bundle / "proof" / "axioms"
    for file in sorted(folder.glob("*")) if folder.is_dir() else []:
        axioms[file.name] = [row for row in inputs.read(file).split("\n") if row.strip()]
    chips = {}
    folder = bundle / "proof" / "chips"
    for file in sorted(folder.glob("*")) if folder.is_dir() else []:
        chips[file.name] = inputs.read(file).rstrip("\n")
    images_path = bundle / "proof" / "images.json"
    images = inputs.json(images_path) if images_path.exists() else {}
    stems = {name.removesuffix(".verdict.chip") for name in chips}
    chip_axioms = {name: rows for name, rows in axioms.items() if name.removesuffix(".verdict.axioms") in stems}
    host_axioms = {name: rows for name, rows in axioms.items() if name not in chip_axioms}
    outputs = bundle / "proof" / "outputs.txt"
    listed = outputs.exists() and bool(inputs.read(outputs).strip())
    return {
        "exit": build_exit,
        "log": log,
        "listed": listed,
        "axioms": host_axioms,
        "chip_axioms": chip_axioms,
        "chips": chips,
        "images": images,
    }


PROVED_IMAGE = "--config=proved-image"


def chip_verdict_state(proof, flags):
    if proof["exit"] is None:
        return MISSING, "No build output in the bundle: run collect.sh"
    if proof["exit"] != 0:
        return FAILED, f"bazel build //... exited {proof['exit']}"
    if not proof["chips"]:
        return MISSING, "The build wrote no NAME.verdict.chip" if proof["listed"] else "No list of the build's outputs"
    bounds = [text.split("\n", 1)[0] for text in proof["chips"].values()]
    why = f"{len(bounds)} chip verdict(s), by the build (exit 0): " + "; ".join(bounds)
    if any(proof["chip_axioms"].values()):
        why += ". A chip verdict that lists axioms holds only if they do: section 4 shows them"
    if PROVED_IMAGE in flags:
        why += f". The HEX files were written by the image tool that its own verdict built ({PROVED_IMAGE})"
    else:
        why += f". The HEX files were written by the same code unproved: build with {PROVED_IMAGE} for an image to cite"
    return PROVED, why


def flat_fields(record, prefix=""):
    for key, value in record.items():
        if isinstance(value, dict):
            yield from flat_fields(value, f"{prefix}{key}.")
        else:
            yield f"{prefix}{key}", value


def image_note(record, images):
    digest = record.get("image_sha256")
    if not digest or not images:
        return None
    built = [name for name, sha in images.items() if sha == digest]
    if built:
        return f"The image on the board is byte for byte the {built[0]} that this commit builds"
    return "The image on the board differs from every image this commit builds"


def goal_state(proof, goals, crates_proved):
    if proof["exit"] is None:
        return MISSING, "No build output in the bundle: run collect.sh"
    if proof["exit"] == 0:
        if not crates_proved:
            return FAILED, "A crate in its chain opts out of proof"
        return PROVED, "bazel build //... exited 0"
    named = [goal for goal in goals if goal.startswith("returns-clause-") and goal in proof["log"]]
    if named:
        return FAILED, "The build failed on " + ", ".join(named)
    return FAILED, f"bazel build //... exited {proof['exit']}"


def replay_state(config, records):
    if not records:
        return MISSING, "No replay run record", None
    path, record = records[-1]
    problems = []
    if record.get("result") != "pass" or record.get("mismatches") != 0:
        problems.append(f"{record.get('mismatches')} mismatches")
    if (record.get("steps") or 0) < config.get("min_steps", 0):
        problems.append(f"only {record.get('steps')} steps, fewer than {config.get('min_steps')}")
    if config.get("revision") and record.get("revision") != config["revision"]:
        problems.append(f"revision {record.get('revision')}, not {config['revision']}")
    if config.get("part") and record.get("part") not in (None, config["part"]):
        problems.append(f"part {record.get('part')}, not {config['part']}")
    if problems:
        return FAILED, "; ".join(problems), path
    summary = f"{record.get('steps'):,} steps, 0 mismatches, revision {record.get('revision')}. {reference_note(record)}"
    return PASSED, summary, path


def reference_note(record):
    reference = record.get("reference") or record.get("expected_from") or ""
    if "rustc" in reference:
        return "The reference was rustc's x86 build of the stripped source, which agrees with the proved binary in leg (ii)"
    if reference:
        return f"Reference: {reference}"
    return "The record doesn't say what it was compared with"


def differential_state(data):
    if data is None:
        return MISSING, "No differential/x86.json: needs the proved host binary and rust/ runner"
    if data.get("mismatches") == 0 and data.get("steps", 0) > 0:
        return PASSED, f"{data['steps']:,} steps, 0 mismatches"
    return FAILED, f"{data.get('mismatches')} mismatches over {data.get('steps')} steps"


def moment_state(inputs, bundle, moment):
    exit_code = read_exit(inputs, bundle / "moments" / f"{moment['id']}.exit")
    log_path = bundle / "moments" / f"{moment['id']}.log"
    log = inputs.read(log_path) if log_path.exists() else ""
    if exit_code is None:
        return MISSING, f"Not run: {moment['script']}", log
    if exit_code == 0:
        return SHOWN, f"{moment['script']} showed what it should", log
    return FAILED, f"{moment['script']} exited {exit_code}", log


def record_state(records, what):
    if not records:
        return MISSING, f"No {what} record"
    results = [r.get("result") for _, r in records if isinstance(r, dict) and r.get("result")]
    if results and all(result == "pass" for result in results):
        return PASSED, f"{len(records)} record(s), all pass"
    if any(result == "fail" for result in results):
        return FAILED, f"{results.count('fail')} of {len(records)} record(s) fail"
    return RECORDED, f"{len(records)} record(s), no pass/fail field: read them"


def for_image(records, images):
    """Splits records into those of an image this build wrote and those of other images."""
    if not images:
        return records, []
    built = set(images.values())
    return [it for it in records if it[1].get("image_sha256") in built], [
        it for it in records if it[1].get("image_sha256") not in built
    ]


def record_target(record):
    target = record.get("target") if isinstance(record.get("target"), dict) else record
    fields = ("board", "part", "revision", "rev_id", "idcode", "uid")
    return ", ".join(f"{field} {target[field]}" for field in fields if target.get(field))


# The report


def build(config_path, bundle, showcase=None):
    config_path = Path(config_path)
    bundle = Path(bundle)
    root = config_path.resolve().parent
    while not (root / ".git").exists() and root != root.parent:
        root = root.parent
    inputs = Inputs([("", root), ("bundle", bundle)])
    config = tomllib.loads(inputs.read(config_path))
    if showcase is None:
        showcase = root / config["showcase"]
    showcase = Path(showcase)

    requirements = read_requirements(inputs, showcase / config["requirements"])
    trace = read_trace(inputs, showcase, showcase / config["trace"])
    opt_outs = scan_opt_outs(inputs, showcase)
    signoffs = find_signoffs(inputs, showcase)
    meta = inputs.json(bundle / "meta.json") if (bundle / "meta.json").exists() else {}
    proof = proof_state(inputs, bundle)
    x86_path = bundle / "differential" / "x86.json"
    x86 = inputs.json(x86_path) if x86_path.exists() else None
    bench = config.get("bench", {})
    replay = json_files(inputs, bundle / "bench" / "replay") + committed_files(inputs, root, bench.get("replay", []))
    replay_chip = committed_files(inputs, root, bench.get("replay_chip", []))
    latency = json_files(inputs, bundle / "bench" / "latency") + committed_files(inputs, root, bench.get("latency", []))
    erratum_config = bench.get("erratum", {})
    erratum_runs = [ws4_run(inputs, root / folder) for folder in erratum_config.get("records", [])]

    opted_out_crates = {hit.split("/")[0] for hit in opt_outs}
    rows = []
    for requirement in requirements or [{"key": key, "title": "", "text": ""} for key in trace]:
        key = requirement["key"]
        entry = trace.get(key, {})
        group = entry.get("group", "not in trace.toml")
        goals = entry.get("goals", [])
        crates = [label.lstrip("/").split(":")[0] for label in entry.get("crates", [])]
        crates_proved = not (set(crates) & opted_out_crates)
        if group in ("provable now", "needs chip model"):
            state, why = goal_state(proof, goals, crates_proved)
            missing = [c["ref"] for c in entry.get("clause_details", []) if not c["found"]]
            if missing:
                state, why = FAILED, "The code doesn't have what trace.toml names: " + ", ".join(missing)
            elif state == PROVED and group == "needs chip model":
                why = "The monitor's part, by the build (exit 0). The rest is tested now and modelled in phase 2"
            elif state == PROVED:
                why = "By the build (exit 0)"
        elif group == "verified another way":
            state, why = (
                record_state(for_image(latency, proof["images"])[0], "bench") if key == "SR-046" else (MISSING, "No record")
            )
        else:
            state, why = MISSING, "Not in trace.toml"
        signoff = signoffs.get(key)
        rows.append(
            {
                "key": key,
                "title": requirement["title"],
                "text": requirement["text"],
                "group": group,
                "goals": goals,
                "crates": entry.get("crates", []),
                "specs": entry.get("spec_details", []),
                "clauses": entry.get("clause_details", []),
                "also": entry.get("also"),
                "state": state,
                "why": why,
                "signoff": {"signer": signoff["signer"].get("name"), "at": signoff.get("at")} if signoff else None,
            }
        )
    unmatched = sorted(set(trace) - {row["key"] for row in rows})

    evidence = {}
    evidence["proof"] = goal_state(proof, [], not opt_outs)
    axiom_count = sum(len(rows_) for rows_ in proof["axioms"].values())
    if not proof["axioms"] and proof["exit"] == 0 and proof["listed"]:
        evidence["axioms"] = (PROVED, "None: no host program lists axioms, so its verdict writes no list")
    elif not proof["axioms"]:
        evidence["axioms"] = (MISSING, "No NAME.verdict.axioms file in the bundle, and no list of the build's outputs")
    elif axiom_count:
        evidence["axioms"] = (FAILED, f"{axiom_count} axiom(s) in the verdicts")
    else:
        evidence["axioms"] = (PROVED, f"None, in {len(proof['axioms'])} verdict(s)")
    evidence["opt-outs"] = (FAILED, "; ".join(opt_outs)) if opt_outs else (PROVED, "No BUILD.bazel opts out of proof")
    signed = [row for row in rows if row["signoff"]]
    provable = [row for row in rows if row["group"] == "provable now"]
    verify_exit = read_exit(inputs, bundle / "review" / "verify.exit")
    if not signed:
        evidence["signoff"] = (UNSIGNED, "No sign-off in .reqproof/signoffs")
    elif verify_exit not in (None, 0):
        evidence["signoff"] = (FAILED, "reqproof verify failed: a signed chain changed")
    else:
        checked = "verified by reqproof verify" if verify_exit == 0 else "not re-verified in this bundle"
        evidence["signoff"] = (
            SIGNED if len(signed) >= len(provable) else UNSIGNED,
            f"{len(signed)} of {len(provable)} provable requirements signed, {checked}",
        )
    evidence["differential-x86"] = differential_state(x86)
    replay_result = replay_state(config, replay)
    evidence["replay"] = replay_result[:2]
    evidence["chip-verdict"] = chip_verdict_state(proof, meta.get("bazel_flags") or [])
    chip_now = for_image(replay_chip, proof["images"])[0] or replay_chip
    chip_state, chip_why, _ = replay_state(config, chip_now)
    chip_image = image_note(chip_now[-1][1], proof["images"]) if chip_now else None
    if chip_image and chip_state == PASSED:
        chip_why += f". {chip_image}"
        if "differs" in chip_image:
            chip_state, chip_why = RECORDED, chip_why + ", so this run is of an earlier image"
    evidence["replay-chip"] = (chip_state, chip_why)
    erratum_result = erratum_state(config, erratum_runs, erratum_config.get("cell", {}))
    evidence["erratum"] = erratum_result[:2]
    latency_now, latency_other = for_image(latency, proof["images"])
    evidence["latency"] = record_state(latency_now, "trip latency")
    if latency_other and not latency_now:
        evidence["latency"] = (
            MISSING,
            f"No trip latency record of the image this commit builds. {len(latency_other)} record(s) of other images, in section 5, don't count",
        )
    moments = []
    for moment in config.get("moment", []):
        state, why, log = moment_state(inputs, bundle, moment)
        evidence[f"moment-{moment['id']}"] = (state, why)
        moments.append({**moment, "state": state, "why": why, "log": tail(log) if log else ""})

    claims = []
    for claim in config.get("claim", []):
        states = [evidence.get(name, (MISSING, f"Unknown evidence {name}")) for name in claim["evidence"]]
        if not states:
            overall = NOTE
        elif any(state in BAD for state, _ in states):
            overall = FAILED
        elif all(state in GOOD for state, _ in states):
            overall = states[0][0]
        elif any(state == MISSING for state, _ in states):
            overall = MISSING
        else:
            overall = states[0][0]
        claims.append(
            {**claim, "state": overall, "details": [f"{name}: {why}" for name, (_, why) in zip(claim["evidence"], states)]}
        )

    commit = meta.get("commit")
    stale = []
    if chip_image and "differs" in chip_image:
        stale.append(chip_image)
    for path, record in replay + replay_chip + latency:
        source = record.get("commit") or record.get("source")
        if commit and source and not commit.startswith(source.split("+")[0]):
            stale.append(f"{inputs.name(path)} was built from {source}, not from {commit[:12]}")
    corpus_note = None
    if replay and x86 and replay[-1][1].get("corpus_sha256"):
        same = replay[-1][1]["corpus_sha256"] == x86.get("corpus_sha256")
        corpus_note = (
            "The board ran the same corpus as the x86 differential (same SHA-256)"
            if same
            else "The board ran a different corpus from the x86 differential's"
        )
        if not same:
            stale.append(corpus_note)

    crates = sorted({label for row in rows for label in row["crates"]})
    report = {
        "title": config["title"],
        "generated": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "meta": meta,
        "config": {k: config.get(k) for k in ("board", "part", "revision", "rev_id", "min_steps", "statement")},
        "claims": claims,
        "trusted": config.get("trusted", []),
        "trusted_mcu": config.get("trusted_mcu", []),
        "requirements": rows,
        "unmatched_trace": unmatched,
        "evidence": {name: {"state": s, "why": w} for name, (s, w) in evidence.items()},
        "axioms": proof["axioms"],
        "chip_axioms": proof["chip_axioms"],
        "opt_outs": opt_outs,
        "proof_log": tail(proof["log"], 30) if proof["exit"] not in (None, 0) else "",
        "differential_x86": x86,
        "replay": [{"file": inputs.name(p), **r} for p, r in replay],
        "replay_note": reference_note(replay[-1][1]) if replay else None,
        "replay_chip": [{"file": inputs.name(p), **r} for p, r in replay_chip],
        "chips": proof["chips"],
        "images": proof["images"],
        "erratum": {
            "runs": [
                {
                    "folder": run["folder"],
                    "record": run["record"],
                    "problems": run["problems"],
                    "cells": run["cells"] if len(run["cells"]) <= 40 else [],
                    "cell_count": len(run["cells"]),
                }
                for run in erratum_runs
            ],
            "demo": erratum_result[2],
            "cell": erratum_config.get("cell", {}),
            "caveats": erratum_config.get("caveats", []),
        },
        "corpus_note": corpus_note,
        "latency": [{"file": inputs.name(p), **r} for p, r in latency],
        "moments": moments,
        "sizes": count_lines(showcase, crates),
        "stale": stale,
        "inputs": dict(sorted(inputs.files.items())),
    }
    report["gaps"] = gaps(report)
    return report


def gaps(report):
    found = []
    for name, item in report["evidence"].items():
        if item["state"] in (MISSING, UNSIGNED, FAILED):
            found.append(f"{name}: {item['state']}. {item['why']}")
    for row in report["requirements"]:
        if row["state"] in (MISSING, FAILED):
            found.append(f"{row['key']}: {row['state']}. {row['why']}")
    for key in report["unmatched_trace"]:
        found.append(f"{key} is in trace.toml but not in the requirements")
    found.extend(report["stale"])
    return found


# Rendering. Each section is a list of blocks, rendered once as Markdown and once as HTML.


def badge(state):
    return f"[[{state}]]"


def section(report):
    blocks = []
    add = blocks.append
    meta = report["meta"]
    config = report["config"]

    add(("h1", f"Evidence report: {report['title']}"))
    facts = [
        (
            "Commit",
            f"`{meta['commit']}`" + (" (with uncommitted changes)" if meta.get("dirty") else "")
            if meta.get("commit")
            else "unknown: no meta.json",
        ),
        ("Generated", report["generated"]),
        ("Bundle collected", meta.get("collected", "unknown")),
        ("Rattle compiler", compiler_line(meta.get("compiler"))),
        ("Bazel flags", " ".join(f"`{flag}`" for flag in meta.get("bazel_flags") or []) or "none"),
        ("Board", f"{config['board']}, {config['part']}, silicon revision {config['revision']} (REV_ID 0x{config['rev_id']})"),
    ]
    add(("table", ["", ""], [[k, v] for k, v in facts]))

    add(("h2", "1. Claim boundary"))
    add(("quote", config["statement"]))
    add(
        (
            "p",
            "Each claim, with the state of the evidence in this bundle. **Proved** means checked by the proof checker under the trusted base below. **Passed** means tested: true of the runs recorded, not of every input.",
        )
    )
    add(
        (
            "table",
            ["Kind", "Claim", "State", "Evidence"],
            [[c["kind"], c["text"], badge(c["state"]), "; ".join(c["details"]) or "–"] for c in report["claims"]],
        )
    )
    add(("h3", "Trusted base of the proved claims"))
    add(("list", report["trusted"]))
    add(("h3", "Added for the STM32H5 images"))
    add(("list", report["trusted_mcu"]))

    add(("h2", "2. Traceability"))
    add(
        (
            "p",
            "From each requirement to the spec definitions that state it, the named clause that claims it, the goal the build proves, and the crates that hold it.",
        )
    )
    add(
        (
            "table",
            ["Requirement", "Triage", "Clauses", "Goals", "Crates", "State"],
            [
                [
                    f"**{r['key']}** {r['title']}",
                    r["group"],
                    ", ".join(f"`{c['ref']}`" for c in r["clauses"]) or "–",
                    ", ".join(f"`{g}`" for g in r["goals"]) or "–",
                    ", ".join(f"`{c}`" for c in r["crates"]) or "–",
                    f"{badge(r['state'])} {r['why']}",
                ]
                for r in report["requirements"]
            ],
        )
    )
    if report["unmatched_trace"]:
        add(("p", "In trace.toml but not in the requirements: " + ", ".join(report["unmatched_trace"])))
    sizes = report["sizes"]
    add(
        (
            "p",
            f"Size of the crates above: {sizes['code']} lines of Rattle, {sizes['specs']} of specs and {sizes['proofs']} of proofs, not counting blank lines.",
        )
    )

    add(("h2", "3. Requirements, specs and back-translations"))
    add(
        (
            "p",
            "The spec is the one link no proof checks: a person reviews it against the requirement, with the English reading beside each definition, and signs it off.",
        )
    )
    for r in report["requirements"]:
        add(("h3", f"{r['key']} {r['title']}"))
        if r["text"]:
            add(("quote", r["text"]))
        signoff = r["signoff"]
        add(
            (
                "p",
                f"Triage: {r['group']}. Sign-off: " + (f"{signoff['signer']}, {signoff['at']}" if signoff else "none yet") + ".",
            )
        )
        if r["also"]:
            add(("p", r["also"]))
        if r["specs"]:
            add(
                (
                    "table",
                    ["Definition", "English reading"],
                    [
                        [
                            f"`{s['ref']}`",
                            s["reading"]
                            if s["reading"]
                            else ("**no English reading above it**" if s["definition"] else "**not found in the file**"),
                        ]
                        for s in r["specs"]
                    ],
                )
            )
        for clause in r["clauses"]:
            if clause["text"]:
                add(("p", f"Clause `{clause['ref']}`, in `{clause['where']}`:"))
                add(("code", clause["text"]))
            elif not clause["found"]:
                add(
                    (
                        "p",
                        f"`{clause['ref']}`: **not found in the code**"
                        + (f" ({clause['note']})" if clause["note"] else "")
                        + ".",
                    )
                )
            elif clause["note"]:
                add(
                    ("p", f"`{clause['ref']}`: {clause['note']}" + (f", in `{clause['where']}`" if clause["where"] else "") + ".")
                )

    add(("h2", "4. Axioms and opt-outs"))
    evidence = report["evidence"]
    add(("p", f"{badge(evidence['axioms']['state'])} Axioms: {evidence['axioms']['why']}."))
    for name, rows_ in report["axioms"].items():
        add(("p", f"`{name}`: " + ("empty" if not rows_ else f"{len(rows_)} axiom(s)")))
        if rows_:
            add(("code", "\n".join(rows_)))
    add(
        (
            "p",
            f"{badge(evidence['opt-outs']['state'])} {evidence['opt-outs']['why']}. A crate opts out with `proved = False` or `unproved` in its BUILD.bazel.",
        )
    )
    add(("p", f"{badge(evidence['proof']['state'])} Build: {evidence['proof']['why']}."))
    add(("p", f"{badge(evidence['chip-verdict']['state'])} Chip images: {evidence['chip-verdict']['why']}."))
    for name, text in report["chips"].items():
        hex_name = name.removesuffix(".verdict.chip").replace("__", "/") + ".hex"
        digest = report["images"].get(hex_name)
        add(("p", f"`{name}`" + (f", and `{hex_name}` with SHA-256 `{digest}`" if digest else "") + ":"))
        add(("code", text))
        listed = report["chip_axioms"].get(name.removesuffix(".verdict.chip") + ".verdict.axioms")
        if listed:
            add(("p", "Its verdict holds only if the axioms that it lists do:"))
            add(("code", "\n".join(listed)))
    if report["proof_log"]:
        add(("code", report["proof_log"]))

    add(("h2", "5. Validation record"))
    add(("p", "Everything here is tested, not proved: it holds for the runs recorded, on the hardware named."))
    x86 = report["differential_x86"]
    add(("h3", "Differential"))
    add(
        (
            "table",
            ["Leg", "Built by", "Runs on", "State"],
            [
                [
                    "(i) Proved",
                    "Rattle, with its proof",
                    "x86-64 host",
                    f"{badge(evidence['proof']['state'])} {evidence['proof']['why']}",
                ],
                [
                    "(ii) Stripped",
                    "rustc, after the contract stripper",
                    "x86-64 host",
                    f"{badge(evidence['differential-x86']['state'])} {evidence['differential-x86']['why']}",
                ],
                [
                    "(iii) Stripped",
                    "rustc for thumbv8m.main-none-eabihf",
                    f"{config['board']}",
                    f"{badge(evidence['replay']['state'])} {evidence['replay']['why']}",
                ],
                [
                    "(iv) Proved MIR",
                    "Rattle for thumbv8m.main-none, from the MIR its verdict proved",
                    f"{config['board']}",
                    f"{badge(evidence['replay-chip']['state'])} {evidence['replay-chip']['why']}",
                ],
            ],
        )
    )
    if x86:
        add(("p", "Legs (i) and (ii): " + ", ".join(f"{k} {v}" for k, v in x86.items())))
    runs = [("rustc's image", record) for record in report["replay"]]
    runs += [("Rattle's image", record) for record in report["replay_chip"]]
    for built, record in runs:
        add(("h3", f"Hardware-in-the-loop replay run: {built}"))
        add(
            (
                "table",
                ["Field", "Value"],
                [
                    [k, f"`{v}`" if k in ("commit", "source", "corpus_sha256", "elf_sha256", "image_sha256", "uid") else str(v)]
                    for k, v in flat_fields(record)
                    if k != "first_mismatches" or v
                ],
            )
        )
        add(("p", reference_note(record) + "."))
    if report["corpus_note"]:
        add(("p", report["corpus_note"] + "."))
    erratum = report["erratum"]
    add(("h3", "ES0565 2.16.1 on revision " + config["revision"]))
    add(("p", f"{badge(evidence['erratum']['state'])} {evidence['erratum']['why']}."))
    demo = erratum["demo"]
    if demo:
        cell = ", ".join(f"{key} {value}" for key, value in erratum["cell"].items())
        add(("p", f"The demo cell ({cell}), from `{demo['run']}`:"))
        add(
            (
                "table",
                ["Leg", "Pairs", "Clean", "Flagged", "Corrupted silently", "Lost or extra"],
                [cell_row(name, row) for name, row in (("Glitch", demo["glitch"]), ("Glitch, filtered", demo["filtered"]))]
                + [cell_row("No glitch", row) for row in demo["controls"]],
            )
        )
    if erratum["caveats"]:
        add(("list", erratum["caveats"]))
    for run in erratum["runs"]:
        record = run["record"]
        add(("h4", f"Run `{run['folder']}`"))
        facts = [
            ("Target", record_target(record) or "not recorded"),
            ("Platform", (record.get("stub") or {}).get("platform", "–")),
            ("Started", record.get("started", "–")),
            ("Cells", f"{run['cell_count']}, {record.get('suite', {}).get('cases', '–')} in the suite"),
            ("Totals", ", ".join(f"{key} {value:,}" for key, value in record.get("counts", {}).items()) or "–"),
            ("Results", "match the record's SHA-256" if not run["problems"] else "; ".join(run["problems"])),
        ]
        add(("table", ["", ""], [[key, value] for key, value in facts]))
        if run["cells"]:
            add(
                (
                    "table",
                    ["Offset", "Width", "Gap", "OVER8", "ONEBIT", "Filter", "Pairs", "Clean", "Flagged", "Silent"],
                    [
                        [str(c.get(k)) for k in ("offset", "width", "gap", "over8", "onebit", "filter")]
                        + [f"{c.get('pairs', 0):,}"]
                        + [f"{c['counts'].get(k, 0):,}" for k in ("clean", "flagged", "silent")]
                        for c in run["cells"]
                    ],
                )
            )
    add(("h3", "Trip latency, SR-046"))
    add(("p", f"{badge(evidence['latency']['state'])} {evidence['latency']['why']}."))
    for record in report["latency"]:
        add(("h4", f"`{record['file']}`"))
        add(("table", ["Field", "Value"], [[k, str(v)] for k, v in flat_fields(record) if k != "file"]))

    add(("h2", "6. Demo moments"))
    for moment in report["moments"]:
        add(("h3", f"({moment['id']}) {moment['title']}"))
        add(("p", f"{badge(moment['state'])} {moment['why']}."))
        if moment["log"]:
            add(("code", moment["log"]))

    add(("h2", "7. Missing and failed"))
    add(("list", report["gaps"] or ["Nothing: every result the claims name is in the bundle and passes."]))
    if report["stale"]:
        add(("p", "Records from another commit are listed above. They still count, but say so when you show them."))

    add(("h2", "8. Inputs"))
    add(("p", "Every file this report read, with its SHA-256."))
    add(("table", ["File", "SHA-256"], [[f"`{name}`", f"`{digest}`"] for name, digest in report["inputs"].items()]))
    return blocks


def cell_row(name, cell):
    counts = cell.get("counts", {})
    return [
        name if cell.get("width") else f"{name} (gap {cell.get('gap')})",
        f"{cell.get('pairs', 0):,}",
        f"{counts.get('clean', 0):,}",
        f"{counts.get('flagged', 0):,}",
        f"{counts.get('silent', 0):,}",
        f"{counts.get('lost', 0) + counts.get('extra', 0):,}",
    ]


def compiler_line(compiler):
    if not compiler:
        return "unknown"
    parts = [
        f"SHA-256 `{compiler['sha256'][:16]}…`" if compiler.get("sha256") else None,
        f"key `{compiler['key'][:16]}…`" if compiler.get("key") else None,
        f"{compiler['source']}" if compiler.get("source") else "provenance unknown",
        f"by commit `{compiler['commit'][:12]}`" if compiler.get("commit") else None,
    ]
    return ", ".join(part for part in parts if part)


def markdown(blocks):
    out = []
    for block in blocks:
        kind = block[0]
        if kind in ("h1", "h2", "h3", "h4"):
            out.append("#" * int(kind[1]) + " " + block[1])
        elif kind == "p":
            out.append(md_inline(block[1]))
        elif kind == "quote":
            out.append("> " + block[1])
        elif kind == "code":
            out.append("```\n" + block[1] + "\n```")
        elif kind == "list":
            out.append("\n".join("- " + md_inline(item) for item in block[1]))
        elif kind == "table":
            headers, rows = block[1], block[2]
            cell = lambda text: md_inline(str(text)).replace("|", "\\|").replace("\n", " ")
            lines = ["| " + " | ".join(headers) + " |", "|" + "---|" * len(headers)]
            lines += ["| " + " | ".join(cell(c) for c in row) + " |" for row in rows]
            out.append("\n".join(lines))
    return "\n\n".join(out) + "\n"


def md_inline(text):
    return re.sub(r"\[\[([a-z ]+)\]\]", lambda m: f"**{m.group(1).upper()}**", text)


def html_inline(text):
    text = html.escape(str(text), quote=False)
    text = re.sub(r"`([^`]+)`", r"<code>\1</code>", text)
    text = re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", text)
    return re.sub(r"\[\[([a-z ]+)\]\]", lambda m: f'<span class="b {m.group(1).replace(" ", "-")}">{m.group(1)}</span>', text)


STYLE = """
body{font:15px/1.5 -apple-system,"Segoe UI",Roboto,Helvetica,Arial,sans-serif;color:#1b1f24;max-width:1100px;margin:2rem auto;padding:0 1.5rem}
h1{font-size:1.7rem;margin-bottom:.5rem}h2{margin-top:2.2rem;border-bottom:1px solid #d0d7de;padding-bottom:.2rem}h3{margin-top:1.4rem}
table{border-collapse:collapse;width:100%;margin:.6rem 0;font-size:.92rem}th,td{border:1px solid #d0d7de;padding:.35rem .5rem;text-align:left;vertical-align:top}
th{background:#f3f5f7}code,pre{font-family:ui-monospace,SFMono-Regular,Menlo,Consolas,monospace;font-size:.86em}
pre{background:#f6f8fa;border:1px solid #d0d7de;padding:.6rem;overflow-x:auto;white-space:pre-wrap}
blockquote{margin:.6rem 0;padding:.5rem .9rem;border-left:4px solid #1b1f24;background:#f6f8fa;font-weight:600}
.b{display:inline-block;padding:0 .45rem;border-radius:.6rem;font-size:.78rem;font-weight:700;text-transform:uppercase;white-space:nowrap;border:1px solid}
.proved,.passed,.shown,.signed{color:#0a5c2b;background:#e6f4ea;border-color:#9ccfab}
.failed{color:#8c1515;background:#fdecea;border-color:#e6a5a1}
.missing,.not-signed,.recorded{color:#6b4e00;background:#fff6db;border-color:#e3c770}
.note{color:#444;background:#eee;border-color:#ccc}
@media print{body{margin:0;max-width:none}h2{break-before:auto}pre,table{break-inside:avoid}}
"""


def render_html(blocks, title):
    out = [
        f'<!DOCTYPE html><html lang="en"><head><meta charset="utf-8"><title>{html.escape(title)}</title><style>{STYLE}</style></head><body>'
    ]
    for block in blocks:
        kind = block[0]
        if kind in ("h1", "h2", "h3", "h4"):
            out.append(f"<{kind}>{html_inline(block[1])}</{kind}>")
        elif kind == "p":
            out.append(f"<p>{html_inline(block[1])}</p>")
        elif kind == "quote":
            out.append(f"<blockquote>{html_inline(block[1])}</blockquote>")
        elif kind == "code":
            out.append(f"<pre>{html.escape(block[1])}</pre>")
        elif kind == "list":
            out.append("<ul>" + "".join(f"<li>{html_inline(item)}</li>" for item in block[1]) + "</ul>")
        elif kind == "table":
            headers, rows = block[1], block[2]
            head = "" if not any(headers) else "<tr>" + "".join(f"<th>{html_inline(h)}</th>" for h in headers) + "</tr>"
            body = "".join("<tr>" + "".join(f"<td>{html_inline(c)}</td>" for c in row) + "</tr>" for row in rows)
            out.append(f"<table>{head}{body}</table>")
    out.append("</body></html>")
    return "\n".join(out) + "\n"


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("config", help="the showcase's claims file, such as poc/evidence/h5-monitor.toml")
    parser.add_argument("bundle", help="the folder collect.sh filled")
    parser.add_argument("--showcase", help="the showcase folder (default: the config's showcase, from the repository root)")
    parser.add_argument("--out", help="where to write the report (default: the bundle)")
    args = parser.parse_args(argv)
    report = build(args.config, args.bundle, args.showcase)
    out = Path(args.out or args.bundle)
    out.mkdir(parents=True, exist_ok=True)
    blocks = section(report)
    (out / "report.md").write_text(markdown(blocks))
    (out / "report.html").write_text(render_html(blocks, f"Evidence report: {report['title']}"))
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"Wrote {out / 'report.html'}, report.md and report.json")
    for gap in report["gaps"]:
        print(f"  {gap}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
