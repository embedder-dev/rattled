"""Read Arm's machine-readable Armv8-M pseudocode into `spec.json`, the format `extract.py` writes.

Since issue B.z of DDI0553, Arm publishes the manual's pseudocode next to the PDF as
`Pseudocode_for_Armv8M_combined_*.tar.gz` (documentation-service.arm.com, document ddi0553). One
file per piece:

- `NAME.asl`: a shared pseudocode definition, with its `// Name()` banner (`common/` holds the
  library functions such as `ZeroExtend`).
- `STEM_Tn.enc`: an encoding. The first line is `T16` or `T32`, then one line per bit range,
  `hi:lo value` or `bit value`, first halfword first, each halfword numbered 15 to 0. A value is
  constant bits, a field name, should-be bits such as `(0)(1)`, or `[0]`.
- `STEM_Tn.dec`: that encoding's decode pseudocode; `STEM.opn`: the instruction's operation.

The bit layouts are exact, so nothing here guesses at a diagram as `extract.py` must.

    python3 bundle.py Pseudocode_for_Armv8M_combined_eac21.tar.gz -o spec.json

The bundle carries the same Proprietary Notice as the PDF: keep it and `spec.json` local.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
import tarfile
from pathlib import Path

# File stems whose manual heading the suffix rules below don't give.
NAMES = {
    "BL_i": "BL",
    "BLX_r": "BLX, BLXNS",
    "BX": "BX, BXNS",
    "CBNZ": "CBNZ, CBZ",
    "CDP": "CDP, CDP2",
    "LDM": "LDM, LDMIA, LDMFD",
    "LDMDB": "LDMDB, LDMEA",
    "MCR": "MCR, MCR2",
    "MCRR": "MCRR, MCRR2",
    "MRC": "MRC, MRC2",
    "MRRC": "MRRC, MRRC2",
    "PKH": "PKHBT, PKHTB",
    "SMLABB": "SMLABB, SMLABT, SMLATB, SMLATT",
    "SMLAD": "SMLAD, SMLADX",
    "SMLALBB": "SMLALBB, SMLALBT, SMLALTB, SMLALTT",
    "SMLALD": "SMLALD, SMLALDX",
    "SMLAWB": "SMLAWB, SMLAWT",
    "SMLSD": "SMLSD, SMLSDX",
    "SMLSLD": "SMLSLD, SMLSLDX",
    "SMMLA": "SMMLA, SMMLAR",
    "SMMLS": "SMMLS, SMMLSR",
    "SMMUL": "SMMUL, SMMULR",
    "SMUAD": "SMUAD, SMUADX",
    "SMULBB": "SMULBB, SMULBT, SMULTB, SMULTT",
    "SMULWB": "SMULWB, SMULWT",
    "SMUSD": "SMUSD, SMUSDX",
    "STC": "STC, STC2",
    "STM": "STM, STMIA, STMEA",
    "STMDB": "STMDB, STMFD",
    "TBB": "TBB, TBH",
    "TT": "TT, TTT, TTA, TTAT",
    "ADD_SP_i": "ADD (SP plus immediate)",
    "ADD_SP_r": "ADD (SP plus register)",
    "SUB_SP_i": "SUB (SP minus immediate)",
    "SUB_SP_r": "SUB (SP minus register)",
}
SUFFIXES = {"i": "immediate", "r": "register", "l": "literal", "rr": "register-shifted register"}

ENC_LINE = re.compile(r"^(?P<hi>\d+)(?::(?P<lo>\d+))?\s+(?P<value>\S+)\s*$")
ENC_STEM = re.compile(r"^(?P<base>.+?)_(?P<id>T\d+)(?P<tail>_[A-Za-z]\w*)?$")


def heading(stem: str) -> str:
    """The manual's heading for a file stem: `ADD_SP_i` is `ADD (SP plus immediate)`."""
    if stem in NAMES:
        return NAMES[stem]
    mnemonic, _, rest = stem.partition("_")
    if rest in SUFFIXES:
        return f"{mnemonic} ({SUFFIXES[rest]})"
    return stem.replace("_", " ")


def read_bundle(path: Path) -> dict[str, str]:
    """{relative path: text} for every file in the tarball or directory."""
    files: dict[str, str] = {}
    if path.is_dir():
        for p in sorted(path.rglob("*")):
            if p.is_file():
                files[p.relative_to(path).as_posix()] = p.read_text(errors="replace")
    else:
        with tarfile.open(path) as tar:
            for m in tar.getmembers():
                if m.isfile():
                    f = tar.extractfile(m)
                    files[m.name] = f.read().decode("utf-8", errors="replace") if f else ""
    # Drop the common top directory, if any.
    tops = {k.split("/", 1)[0] for k in files}
    if len(tops) == 1 and all("/" in k for k in files):
        files = {k.split("/", 1)[1]: v for k, v in files.items()}
    return files


def parse_enc(text: str) -> dict:
    """An encoding file to the pattern and fields `extract.py` produces, plus the should-be bits."""
    lines = [ln.rstrip() for ln in text.splitlines() if ln.strip()]
    if not lines or lines[0].strip() not in ("T16", "T32"):
        return {"ok": False, "why": "no T16/T32 line"}
    nbits = 16 if lines[0].strip() == "T16" else 32
    pattern = ["?"] * nbits  # index 0 = highest bit
    should = ["x"] * nbits
    fields = []
    halfword, prev_lo = 0, None
    for ln in lines[1:]:
        m = ENC_LINE.match(ln.strip())
        if not m:
            return {"ok": False, "why": f"cannot read {ln.strip()!r}"}
        hi = int(m.group("hi"))
        lo = int(m.group("lo")) if m.group("lo") is not None else hi
        if prev_lo is not None and hi >= prev_lo:
            halfword += 1  # numbering restarts at 15 for the second halfword
        prev_lo = lo
        if nbits == 32 and halfword == 0:
            hi, lo = hi + 16, lo + 16
        if halfword > (0 if nbits == 16 else 1) or hi >= nbits or lo > hi:
            return {"ok": False, "why": f"bit range {ln.strip()!r} out of place"}
        width = hi - lo + 1
        a = nbits - 1 - hi  # pattern index of the range's top bit
        value = m.group("value")
        cells = re.findall(r"\(([01])\)|\[([01])\]|([01])", value)
        if re.fullmatch(r"(\([01]\)|\[[01]\]|[01])+", value) and len(cells) == width:
            for k, (sb, br, c) in enumerate(cells):
                if sb:
                    pattern[a + k], should[a + k] = "x", sb
                else:
                    pattern[a + k] = br or c
        elif re.fullmatch(r"[A-Za-z_]\w*", value):
            fields.append({"name": value, "hi": hi, "lo": lo})
            for k in range(width):
                pattern[a + k] = "x"
        else:
            return {"ok": False, "why": f"value {value!r} does not fit bits {m.group('hi')}:{m.group('lo') or m.group('hi')}"}
    if "?" in pattern:
        return {"ok": False, "why": "bits left undefined"}
    pat, sb = "".join(pattern), "".join(should)
    if nbits == 32:
        pat, sb = pat[:16] + " " + pat[16:], sb[:16] + " " + sb[16:]
    return {"ok": True, "confident": True, "pattern": pat, "should_be": sb, "fields": fields}


def build_spec(files: dict[str, str]) -> dict:
    functions = []
    for name, text in sorted(files.items()):
        if not name.endswith(".asl"):
            continue
        banner = re.search(r"^\s*//\s*([A-Za-z_][\w.]*(?:\[\])?(?:\(\))?)\s*$", text, re.M)
        functions.append({"banner": banner.group(1) if banner else Path(name).stem, "source": text, "file": name})

    instructions: dict[str, dict] = {}
    for name, text in sorted(files.items()):
        if "/" in name or not name.endswith(".enc"):
            continue
        stem = name[:-4]
        m = ENC_STEM.match(stem)
        if not m:
            print(f"warning: {name}: no encoding id in the name", file=sys.stderr)
            continue
        base, tail = m.group("base"), m.group("tail") or ""
        op_stem = next((s for s in (base + tail, base) if f"{s}.opn" in files), None)
        key = base + tail
        insn = instructions.setdefault(key, {
            "name": heading(base) + (f" [{tail[1:]}]" if tail else ""),
            "stem": key,
            "encodings": [],
            "operation": files.get(f"{op_stem}.opn", "") if op_stem else "",
        })
        enc = {"id": m.group("id"), "note": "", "decode": files.get(f"{stem}.dec", ""), "file": name}
        enc.update(parse_enc(text))
        insn["encodings"].append(enc)
    for insn in instructions.values():
        insn["encodings"].sort(key=lambda e: int(e["id"][1:]))
    return {"source": "bundle", "functions": functions,
            "instructions": sorted(instructions.values(), key=lambda i: i["name"])}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("bundle", type=Path, help="Pseudocode_for_Armv8M_*.tar.gz, or the directory it unpacks to")
    ap.add_argument("-o", "--out", type=Path, default=Path("spec.json"))
    args = ap.parse_args(argv)
    spec = build_spec(read_bundle(args.bundle))
    args.out.write_text(json.dumps(spec, indent=1))
    encs = [e for i in spec["instructions"] for e in i["encodings"]]
    bad = [f"{e['file']}: {e['why']}" for e in encs if not e.get("ok")]
    for b in bad:
        print(f"warning: {b}", file=sys.stderr)
    print(f"{len(spec['functions'])} shared definitions, {len(spec['instructions'])} instructions, "
          f"{len(encs)} encodings ({len(bad)} unreadable) -> {args.out}", file=sys.stderr)


if __name__ == "__main__":
    main()
