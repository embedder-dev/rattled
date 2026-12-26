"""Translate extracted Armv8-M pseudocode to Lean.

    python3 extract.py DDI0553.pdf -o spec.json
    python3 run.py spec.json --subset subset.txt -o lean/Armv8m/Generated.lean

Writes the Lean module and a report (`<out>.report.md`) of what translated, what failed, and every
hook into `ArmSem` that the hand-written model has to supply.
"""

from __future__ import annotations

import argparse
import json
import re
from pathlib import Path

import asl
import asl2lean


def load_subset(path: Path | None) -> set[str] | None:
    if not path:
        return None
    names = set()
    for ln in path.read_text().splitlines():
        ln = ln.split("#")[0].strip()
        if ln:
            names.add(ln)
    return names


def wanted(insn: dict, enc: dict, subset: set[str] | None) -> bool:
    return subset is None or insn["name"] in subset or f"{insn['name']} {enc['id']}" in subset


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("spec", type=Path)
    ap.add_argument("--subset", type=Path)
    ap.add_argument("-o", "--out", type=Path, default=Path("lean/Armv8m/Generated.lean"))
    ap.add_argument("--module", default="Armv8m.Generated")
    ap.add_argument("--all-functions", action="store_true",
                    help="translate every shared definition, not only those the chosen encodings use")
    args = ap.parse_args(argv)
    spec = json.loads(args.spec.read_text())
    asl.REPAIR = spec.get("source") != "bundle"  # bundle text is clean; only PDF text needs repair
    subset = load_subset(args.subset)

    library, parse_failed, declared, enums = [], {}, [], []
    for f in spec["functions"]:
        try:
            funcs, protos, members = asl.parse_declarations(f["source"])
            library += funcs
            declared += protos
            enums += members
        except asl.ASLError as err:
            parse_failed[f["banner"]] = str(err)

    insns = []
    skipped = []
    for insn in spec["instructions"]:
        encs = []
        for enc in insn["encodings"]:
            if not wanted(insn, enc, subset):
                continue
            if not enc.get("ok"):
                skipped.append(f"{insn['name']} {enc['id']}: {enc.get('why', 'diagram not read')}")
                continue
            encs.append(enc)
        if encs:
            insns.append({**insn, "encodings": encs})

    if subset is not None and not args.all_functions:
        library, used = asl2lean.reachable(library, insns)
        parse_failed = {k: v for k, v in parse_failed.items() if re.sub(r"\W.*", "", k) in used}
    # Top-level variable declarations such as `bits(32) _NextInstrAddr;` are machine state.
    variables = {m.group(1) for d in declared
                 if (m := re.fullmatch(r"[A-Za-z_][\w()]*\s+([A-Za-z_]\w*)\s*;", d.strip()))}
    lean, report = asl2lean.translate(library, insns, args.module, frozenset(variables), frozenset(enums))
    have = {i["name"] for i in spec["instructions"]} | {f"{i['name']} {e['id']}" for i in spec["instructions"] for e in i["encodings"]}
    absent = sorted(subset - have) if subset is not None else []
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(lean)

    rep = [f"# Translation report for {args.out.name}", ""]
    rep.append(f"Translated {len(report.done)} definitions and encodings.")
    unchecked = [f"{i['name']} {e['id']}" for i in insns for e in i["encodings"] if not e.get("confident")]
    sections = [
        ("Shared pseudocode that did not parse", [f"{k}: {v}" for k, v in parse_failed.items()]),
        ("Declared without a body in the manual (the model supplies these)", declared),
        ("Subset entries this source does not have (an alias, or a heading of another issue)", absent),
        ("Definitions or encodings that did not translate", [f"{k}: {v}" for k, v in report.failed.items()]),
        ("Encodings skipped (diagram not read; add to overrides.json)", skipped),
        ("Encodings whose diagram parse needs a check against the manual", unchecked),
    ]
    for kind, names in sorted(report.hooks.items()):
        sections.append((f"Hooks used: `ArmSem.{kind}`", sorted(names)))
    for title, items in sections:
        rep += ["", f"## {title}", ""] + ([f"- {x}" for x in items] or ["None."])
    Path(str(args.out) + ".report.md").write_text("\n".join(rep) + "\n")
    print(f"{len(report.done)} translated, {len(report.failed) + len(parse_failed)} failed, "
          f"{len(skipped)} skipped -> {args.out}")


if __name__ == "__main__":
    main()
