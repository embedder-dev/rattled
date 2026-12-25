#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Tests the Thumb machine against QEMU's Cortex-M33, one instruction at a time.

Draws random instructions of the subset with the makers in `thumb/inst/tests/vectors.py`, random
registers and flags, and runs each on QEMU through WS3's `chip-model/tools/armspec/tests/qemu_m33.py`.
Base registers point into the RAM window, so that loads and stores land in it. Then it writes
`tests/src/Cases.antt`: for each case, that `run` (decode, then `execute`) gives what QEMU gave,
checked by `refl`: r0 to r14, the program counter, NZCV, PRIMASK, and each byte that the machine
says it wrote. QEMU must change no byte outside those. A case that faults on QEMU must give `none`.
The cases come in one theorem per maker, one more runs every condition under all 16 flag values,
and one runs pairs of instructions whose first sets PRIMASK, as QEMU's gdb stub can't write it.

    tests/qemu.py --seed 1 --count 20 --out tests/src/Cases.antt

Needs qemu-system-arm (8.2 or later).
"""

import argparse
import random
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(ROOT / "compiler/backend/thumb/inst/tests"))
sys.path.insert(0, str(ROOT.parent / "chip-model/tools/armspec/tests"))

import vectors  # noqa: E402
from qemu_m33 import CODE, DATA, QemuM33  # noqa: E402

WINDOW = 0x2000
REG_NAMES = vectors.REGS
MASK = 0xFFFFFFFF


def ram_byte(k):
    return (k * 167 + 13) % 256


def reg_index(name):
    return REG_NAMES.index(name)


def setup(ast, rng):
    """Registers (r0-r14) and flags for the instruction: random, with bases in the window."""
    regs = [rng.getrandbits(32) for _ in range(15)]
    regs[13] = DATA + 0x800
    words = ast.split()
    kind = words[0]
    if kind in ("load", "store", "load_neg", "store_neg"):
        n = reg_index(words[3])
        offset = int(words[4])
        address = DATA + rng.randrange(0, 0xE00)
        base = (address + offset if kind.endswith("_neg") else address - offset) & MASK
        if n == 13:
            base &= ~3
        regs[n] = base
    if kind in ("bx", "blx"):
        regs[reg_index(words[1])] |= 1
    if kind in ("push", "pop"):
        regs[13] = DATA + 4 * rng.randrange(0x40, 0x300)
    flags = rng.getrandbits(4)
    return regs, flags


def writes(ast, regs):
    """The bytes the instruction writes, as Arm says."""
    words = ast.split()
    kind = words[0]
    size = {"byte": 1, "half": 2, "word": 4}
    if kind in ("store", "store_neg"):
        base = regs[reg_index(words[3])]
        offset = int(words[4])
        address = (base + offset if kind == "store" else base - offset) & MASK
        return [(address + k) & MASK for k in range(size[words[1]])]
    if kind == "push":
        count = bin(int(words[1])).count("1")
        base = (regs[13] - 4 * count) & MASK
        return [base + k for k in range(4 * count)]
    return []


def sp_forms(rng):
    """The uses of sp that `execute` allows and the makers in vectors.py leave out."""
    v = vectors
    kind = rng.choice(["dp_imm", "mov_to", "mov_from", "cmp_reg", "cmp_imm"])
    if kind == "dp_imm":
        op = rng.choice(["add", "sub"])
        s = rng.random() < 0.5
        d = rng.choice(v.GENERAL + [13])
        imm12 = v.modified_imm(rng)
        i, imm3, imm8 = v.split12(imm12)
        hw1 = 0xF000 | i << 10 | v.DP[op] << 5 | s << 4 | 13
        return (f"dp_imm {op}_op {v.b(s)} {v.ast_reg(d)} sp {imm12}", f"{op}{'s' if s else ''}.w {v.r(d)}, sp",
                v.wide(hw1, imm3 << 12 | d << 8 | imm8))
    if kind in ("mov_to", "mov_from"):
        d, m = (13, rng.choice(v.GENERAL)) if kind == "mov_to" else (rng.choice(v.GENERAL), 13)
        return f"mov_reg {v.ast_reg(d)} {v.ast_reg(m)}", f"mov.w {v.r(d)}, {v.r(m)}", v.wide(0xEA4F, d << 8 | m)
    if kind == "cmp_reg":
        m = rng.choice(v.GENERAL)
        return f"cmp_reg sp {v.ast_reg(m)}", f"cmp.w sp, {v.r(m)}", v.wide(0xEBB0 | 13, 0x0F00 | m)
    imm12 = v.modified_imm(rng)
    i, imm3, imm8 = v.split12(imm12)
    return f"cmp_imm sp {imm12}", "cmp.w sp, #imm", v.wide(0xF1B0 | i << 10 | 13, imm3 << 12 | 0x0F00 | imm8)


def sp_plus_register(rng):
    """`add` and `sub` with sp as the first operand, and as the destination half the time."""
    v = vectors
    op = rng.choice(["add", "sub"])
    d, m = 13 if rng.random() < 0.5 else rng.choice(v.GENERAL), rng.choice(v.GENERAL)
    return (f"dp_reg {op}_op false {v.ast_reg(d)} sp {v.ast_reg(m)}", f"{op}.w {v.r(d)}, sp, {v.r(m)}",
            v.wide(0xEA00 | v.DP[op] << 5 | 13, d << 8 | m))


def conditions(rng):
    """Each condition under each of the 16 flag values: a b<c>.w, which runs only if it holds."""
    v = vectors
    for c in range(14):
        for flags in range(16):
            k = rng.randrange(1 << 20)
            s, j2, j1, imm6, imm11 = k >> 19, (k >> 18) & 1, (k >> 17) & 1, (k >> 11) & 63, k & 0x7FF
            code = v.wide(0xF000 | s << 10 | c << 6 | imm6, 0x8000 | j1 << 13 | j2 << 11 | imm11)
            yield f"b_cond {v.COND_AST[c]} {k}", f"b{v.COND[c]}.w #{v.signed(k, 20) * 2}", code, flags, 1


def masking(rng, count):
    """`cpsid i` or `msr primask, n` and then an instruction that reads or writes PRIMASK, run as two
    steps: every step starts with PRIMASK clear."""
    v = vectors
    for _ in range(count):
        first = v.primask(rng, rng.choice(["cpsid", "msr"]))
        second = v.primask(rng)
        yield (f"{first[0]}; {second[0]}", f"{first[1]}; {second[1]}", first[2] + second[2], None, 2)


def drawn(maker, rng, count):
    for _ in range(count):
        ast, asm, code = maker(rng)
        # QEMU's gdb stub runs the instruction after `yield` too, in the same single step, and `wfi`
        # sleeps until an interrupt that never comes.
        if ast.startswith("udf") or ast in ("yield", "wfi"):
            continue
        yield ast, asm, code, None, 1


def run_case(q, rng, ast, asm, code, flags, steps):
    regs, random_flags = setup(ast, rng)
    flags = random_flags if flags is None else flags
    data = bytes(ram_byte(k) for k in range(WINDOW))
    out = q.step(bytes(code), regs, flags << 28, data, steps)
    if out["xpsr"] & 0x1FF:
        return ast, asm, code, regs, flags, steps, None
    after = out["data"]
    expected_writes = writes(ast, regs)
    start = bytearray(data)
    start[CODE - DATA:CODE - DATA + len(code)] = bytes(code)
    changed = [DATA + k for k in range(WINDOW) if after[k] != start[k]]
    stray = [a for a in changed if a not in expected_writes]
    if stray:
        sys.exit(f"{asm}: QEMU changed bytes the instruction shouldn't write: {[hex(a) for a in stray]}")
    values = [out[f"r{k}"] for k in range(13)] + [out["sp"], out["lr"], out["pc"], out["xpsr"] >> 28, out["primask"]]
    for a in expected_writes:
        values += [a, after[a - DATA]]
    return ast, asm, code, regs, flags, steps, values


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int, default=20, help="cases per kind of instruction")
    parser.add_argument("--out")
    parser.add_argument("--qemu", default="qemu-system-arm")
    args = parser.parse_args()
    rng = random.Random(args.seed)
    sources = [(m.__name__, drawn(m, rng, args.count)) for m in list(vectors.MAKERS) + [sp_forms, sp_plus_register]]
    sources.append(("conditions", conditions(rng)))
    sources.append(("masking", masking(rng, args.count)))
    groups = []
    with QemuM33(args.qemu) as q:
        for name, source in sources:
            cases = [run_case(q, rng, *case) for case in source]
            if cases:
                groups.append((name, cases))
    total = sum(len(cases) for _, cases in groups)
    faults = sum(1 for _, cases in groups for c in cases if c[6] is None)
    print(f"{total} cases, {faults} of them fault on QEMU", file=sys.stderr)
    if args.out:
        write_antt(args.out, groups, args.seed, args.count)


def unfoldable(path, module):
    text = (ROOT / path).read_text()
    return [f"{module}.{name}" for name in re.findall(r"^unfoldable pub (\S+)", text, re.M)]


UNFOLD = " ".join(
    unfoldable("compiler/backend/refinement/armv8m/src/State.antt", "RattleThumbMachine.State")
    + unfoldable("compiler/backend/refinement/armv8m/src/Execute.antt", "RattleThumbMachine.Execute")
    + unfoldable("compiler/backend/thumb/inst/src/Encode.antt", "RattleThumb.Encode")
    + unfoldable("compiler/backend/thumb/inst/src/Format.antt", "RattleThumb.Format")
    + unfoldable("compiler/backend/codegen/core/machine/src/Words.antt", "RattleCoreMachine.Words")
    + ["native.Bits.test_bit"]
)


def write_antt(path, groups, seed, count):
    lines = [
        "-- Generated by tests/qemu.py from runs on QEMU's Cortex-M33. Do not edit: run",
        f"-- `tests/qemu.py --seed {seed} --count {count} --out tests/src/Cases.antt` again.",
        "-- Each theorem lists the cases that disagree with QEMU, counted from 0: none.",
        "",
        "from RattleThumbMachineTests.Harness use check, check_steps, failures",
        "from std.List use [], ◌∷◌",
        "from std.Option use " + ("none, some" if any(c[6] is None for _, cs in groups for c in cs) else "some"),
        "from std.Path use refl, ◌≡◌",
        "",
    ]
    for name, cases in groups:
        checks = []
        for ast, asm, code, regs, flags, steps, values in cases:
            expected = "none" if values is None else "(some [ " + ", ".join(str(v) for v in values) + " ])"
            run = "check" if steps == 1 else f"check_steps {steps - 1}"
            checks += [
                f"    -- {asm}",
                f"    {run} [ {', '.join(str(b) for b in code)} ] [ {', '.join(str(r) for r in regs)} ] {CODE} {flags}",
                f"      {expected},",
            ]
        checks[-1] = checks[-1].rstrip(",")
        lines += [
            f"{name} : failures 0",
            "  [",
            *checks,
            "  ]",
            "  ≡ []",
            f"unfolding {UNFOLD}",
            f"{name} = refl",
            "",
        ]
    Path(path).write_text("\n".join(lines))


if __name__ == "__main__":
    main()
