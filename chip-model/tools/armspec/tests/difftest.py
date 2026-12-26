"""Differential tests: each encoding of the subset, with random fields and registers, run on the Lean
code generated from Arm's pseudocode and on QEMU's Cortex-M33, then compared.

    python3 tests/difftest.py spec.json --subset subset.txt --lean lean/.lake/build/bin/diff \
        --cases 50 --seed 1 [--qemu qemu-system-arm] [--only "ADD (register)"] [-o report.md]

The Lean side is `lean/Test/Diff.lean`, built against `Generated.lean` from the same spec.json.
Without `--qemu`, the cases only run in Lean, which still finds faults and unmodelled paths.

A case counts only where both sides finish the instruction: when Lean faults (UNPREDICTABLE,
UNDEFINED, SEE, or a path the test machine doesn't model), the case is reported under that fault and
not run on QEMU. Registers, xPSR flags (N Z C V Q GE), the next PC, the RAM window, and the special
registers MSR writes (CONTROL, PRIMASK, FAULTMASK, BASEPRI, MSPLIM, PSPLIM, PSP) are compared. A
difference in a run where the pseudocode made an UNKNOWN value (the test machine picks zero) is
reported apart from mismatches.
"""

from __future__ import annotations

import argparse
import json
import random
import re
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE))

import asl2lean  # noqa: E402
import run  # noqa: E402
from qemu_m33 import SPECIAL  # noqa: E402

RAM_BASE, RAM_SIZE = 0x38000000, 0x2000
CODE = RAM_BASE + 0x1000  # inside the window, so PC-relative loads land in it
CLREX = bytes.fromhex("bff32f8f")  # runs first on QEMU, so the exclusive monitor starts clear
INSN = CODE + len(CLREX)
FLAGS = 0xF80F0000  # N Z C V Q and GE[3:0]


def ram_byte(k: int) -> int:
    return (k * 167 + 13) % 256


REG_FIELDS = re.compile(r"^R[a-z]*\d?$|^Rd(Lo|Hi)$|^Rdn$|^Rdm$|^Rt2?$")
# Fields where most random values are reserved: the special registers that MRS and MSR name (xPSR
# views, MSP, PSP and their limits, PRIMASK to CONTROL), and MSR's two-bit mask. Keyed by name and
# width, since IT has a four-bit mask too. The Non-secure views (SYSm 0x88 and up) are left to the
# random draws: the test machine has no Security Extension, so they are UNPREDICTABLE there.
SYSM = [*range(0, 4), *range(5, 12), *range(16, 21)]
FIELD_HINTS = {("SYSm", 8): SYSM, ("mask", 2): [0b10, 0b10, 0b10, 0b01, 0b11]}


def fill(enc: dict, rng: random.Random) -> tuple[int, dict[str, int]]:
    """A random instance of the encoding: the instruction word and its field values."""
    pat = enc["pattern"].replace(" ", "")
    sb = enc.get("should_be", "x" * len(pat)).replace(" ", "")
    n = len(pat)
    bits = [0] * n
    values = {}
    for f in enc["fields"]:
        w = f["hi"] - f["lo"] + 1
        if REG_FIELDS.match(f["name"]) and rng.random() < 0.85:
            v = rng.randrange(13) if w == 4 else rng.randrange(8)  # mostly not SP, LR or PC
        elif (f["name"], w) in FIELD_HINTS and rng.random() < 0.85:
            v = rng.choice(FIELD_HINTS[f["name"], w])
        else:
            v = rng.getrandbits(w)
        values[f["name"]] = v
        for k in range(w):
            bits[n - 1 - (f["lo"] + k)] = v >> k & 1
    for i, c in enumerate(pat):
        if c in "01":
            bits[i] = int(c)
        elif sb[i] in "01":
            bits[i] = int(sb[i])
        elif not any(f["lo"] <= n - 1 - i <= f["hi"] for f in enc["fields"]):
            bits[i] = rng.getrandbits(1)
    word = int("".join(map(str, bits)), 2)
    return word, values


def code_bytes(word: int, nbits: int) -> bytes:
    if nbits == 16:
        return word.to_bytes(2, "little")
    return (word >> 16).to_bytes(2, "little") + (word & 0xFFFF).to_bytes(2, "little")


def random_regs(rng: random.Random) -> list[int]:
    """r0-r12: half point into the RAM window, a quarter are small offsets; SP inside it too."""
    regs = []
    for _ in range(13):
        r = rng.random()
        if r < 0.5:
            regs.append(RAM_BASE + 0x800 + rng.randrange(-0x40, 0x40) * 4 + (rng.random() < 0.1))
        elif r < 0.75:
            regs.append(rng.randrange(64))
        elif r < 0.85:
            regs.append(rng.choice([0, 1, 2, 4, 0xFFFFFFFF, 0x7FFFFFFF, 0x80000000, 31, 32, 33]))
        else:
            regs.append(rng.getrandbits(32))
    regs.append(RAM_BASE + 0x800)  # SP (main)
    regs.append(rng.getrandbits(32) | 1)  # LR
    return regs


def lean_line(name: str, nbytes: int, word: int, values: dict[str, int], regs: list[int], xpsr: int) -> str:
    fields = ",".join(f"{k}={v:x}" for k, v in values.items()) or "-"
    nums = " ".join(f"{v:x}" for v in regs + [INSN, xpsr])
    return f"{name} {nbytes:x} {word:x} {fields} {nums}"


def parse_ok(line: str) -> dict:
    parts = line.split(" ")
    regs = [int(x, 16) for x in parts[1:16]]
    out = {f"r{k}": v for k, v in enumerate(regs[:13])}
    out.update(sp=regs[13], lr=regs[14], pc=int(parts[16], 16), xpsr=int(parts[17], 16))
    out["ram"] = {int(k, 16): int(v, 16) for k, v in (kv.split("=") for kv in parts[18].split(",") if kv)}
    out["unknowns"] = int(parts[19], 16)
    out.update(zip(SPECIAL, (int(x, 16) for x in parts[20:])))
    return out


def compare(lean: dict, q: dict) -> list[str]:
    diffs = []
    q = {**q, "sp": q["msp"]}  # Lean's r13 is the main stack pointer, whichever SP is current
    for k in [f"r{i}" for i in range(13)] + ["sp", "lr", "pc"] + SPECIAL:
        if lean[k] != q[k]:
            diffs.append(f"{k}: lean {lean[k]:#x}, qemu {q[k]:#x}")
    if lean["xpsr"] & FLAGS != q["xpsr"] & FLAGS:
        diffs.append(f"flags: lean {lean['xpsr'] & FLAGS:#010x}, qemu {q['xpsr'] & FLAGS:#010x}")
    start = initial_ram(q["code"])
    skip = range(CODE - RAM_BASE, CODE - RAM_BASE + len(CLREX))  # QEMU's CLREX, not in Lean's RAM
    qram = {k: b for k, b in enumerate(q["data"]) if b != start[k] and k not in skip}
    lean = {**lean, "ram": {k: b for k, b in lean["ram"].items() if k not in skip}}
    if qram != lean["ram"]:
        diffs.append(f"ram: lean {sorted(lean['ram'].items())[:8]}, qemu {sorted(qram.items())[:8]}")
    return diffs


def initial_ram(code: bytes) -> bytearray:
    ram = bytearray(ram_byte(k) for k in range(RAM_SIZE))
    ram[INSN - RAM_BASE:INSN - RAM_BASE + len(code)] = code
    return ram


def fault_kind(line: str) -> str:
    m = re.match(r"fault (ASL\.Fault\.)?\.?(\w+)(.*)", line)
    if not m:
        return line
    kind, rest = m.group(2), m.group(3).strip()
    if kind in ("stuck", "typeError"):
        return kind + " " + re.sub(r"0x[0-9a-f]+|\d+", "N", rest)[:80]
    return kind


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("spec", type=Path)
    ap.add_argument("--subset", type=Path)
    ap.add_argument("--lean", type=Path, required=True, help="the built `diff` executable")
    ap.add_argument("--qemu", help="qemu-system-arm to compare with")
    ap.add_argument("--cases", type=int, default=50, help="cases per encoding")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--only", action="append", help="instruction names to test (default: the subset)")
    ap.add_argument("--skip", action="append", default=["WFI", "WFE", "SEV", "BKPT", "SVC"],
                    help="instructions not to run (they wait or trap)")
    ap.add_argument("-o", "--out", type=Path, help="write a Markdown report here")
    args = ap.parse_args(argv)

    spec = json.loads(args.spec.read_text())
    subset = run.load_subset(args.subset)
    rng = random.Random(args.seed)
    cases = []
    for insn in spec["instructions"]:
        if insn["name"] in args.skip:
            continue
        if args.only and insn["name"] not in args.only:
            continue
        for enc in insn["encodings"]:
            if not enc.get("ok") or not run.wanted(insn, enc, subset):
                continue
            name = asl2lean.lean_insn_name(insn["name"], enc["id"])
            nbits = len(enc["pattern"].replace(" ", ""))
            for _ in range(args.cases):
                word, values = fill(enc, rng)
                regs = random_regs(rng)
                xpsr = rng.getrandbits(32) & FLAGS
                cases.append((f"{insn['name']} {enc['id']}", name, nbits, word, values, regs, xpsr))

    inp = "\n".join(lean_line(c[1], c[2] // 8, c[3], c[4], c[5], c[6]) for c in cases) + "\n"
    res = subprocess.run([str(args.lean)], input=inp, capture_output=True, text=True, check=True)
    outs = res.stdout.splitlines()
    assert len(outs) == len(cases), (len(outs), len(cases), res.stderr[-2000:])

    stats: dict[str, Counter] = defaultdict(Counter)
    failures: dict[str, list[str]] = defaultdict(list)
    qemu = None
    if args.qemu:
        from qemu_m33 import QemuM33
        qemu = QemuM33(args.qemu).__enter__()
    try:
        for (label, name, nbits, word, values, regs, xpsr), out in zip(cases, outs):
            if not out.startswith("ok"):
                stats[label][fault_kind(out)] += 1
                continue
            if qemu is None:
                stats[label]["ran"] += 1
                continue
            lean = parse_ok(out)
            code = code_bytes(word, nbits)
            ram = initial_ram(code)
            ram[CODE - RAM_BASE:CODE - RAM_BASE + len(CLREX)] = CLREX
            q = qemu.step(None, regs, xpsr, bytes(ram), steps=2)
            q["code"] = code
            diffs = compare(lean, q)
            if diffs and lean["unknowns"]:
                stats[label]["differs where the pseudocode leaves a value UNKNOWN"] += 1
            elif diffs:
                stats[label]["mismatch"] += 1
                if len(failures[label]) < 3:
                    failures[label].append(f"`{word:0{nbits // 4}x}` {values}: " + "; ".join(diffs))
            else:
                stats[label]["match"] += 1
    finally:
        if qemu:
            qemu.__exit__(None, None, None)
    restarts = f" QEMU restarted {qemu.restarts} times, after steps that left a special register set." if qemu else ""

    lines = ["# Differential test report", "",
             f"{len(cases)} cases, seed {args.seed}, {'compared with ' + args.qemu if args.qemu else 'Lean only'}.{restarts}", "",
             "| Encoding | Match | Mismatch | Not compared (why) |", "|---|---|---|---|"]
    total = Counter()
    for label in sorted(stats):
        c = stats[label]
        total.update(c)
        other = ", ".join(f"{k} {v}" for k, v in sorted(c.items()) if k not in ("match", "mismatch", "ran"))
        lines.append(f"| {label} | {c['match'] or c['ran']} | {c['mismatch']} | {other} |")
    lines += ["", "## Totals", ""] + [f"- {k}: {v}" for k, v in total.most_common()]
    if failures:
        lines += ["", "## First mismatches", ""]
        for label, fs in sorted(failures.items()):
            lines += [f"- {label}"] + [f"  - {f}" for f in fs]
    text = "\n".join(lines) + "\n"
    if args.out:
        args.out.write_text(text)
    print("\n".join(f"{k}: {v}" for k, v in total.most_common()))
    return 0 if not failures else 1


if __name__ == "__main__":
    sys.exit(main())
