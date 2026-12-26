#!/usr/bin/env python3
"""Test vectors for the Thumb-2 encoder, checked against llvm-mc.

Draws random instructions of the subset in `specs/Inst.antt`, encodes each with the reference
encoder below, assembles the same instruction with llvm-mc, and fails if the bytes differ. Then
it writes `tests/Vectors.antt`: for each case, that the AnTT encoder gives those bytes and that
the decoder gives the instruction back, each proved by `refl`.

    vectors.py [--seed N] [--count N] [--out FILE]

llvm-mc has to be on PATH and know the triple thumbv8m.main-none-eabi (LLVM 14 or later).
"""
import argparse
import random
import re
import subprocess
import sys

REGS = ["r0", "r1", "r2", "r3", "r4", "r5", "r6", "r7", "r8", "r9", "r10", "r11", "r12", "sp", "lr", "pc"]
# The registers that a data-processing operand may be: not sp or pc.
GENERAL = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14]
LOW_GENERAL = list(range(13))
DP = {"and": 0, "orr": 2, "eor": 4, "add": 8, "adc": 10, "sbc": 11, "sub": 13}
SHIFT = {"lsl": 0, "lsr": 1, "asr": 2}
COND = ["eq", "ne", "hs", "lo", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt", "le"]
COND_AST = ["eq", "ne", "cs", "cc", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt", "le"]
WIDTH = {"byte": ("b", 0), "half": ("h", 1), "word": ("", 2)}


def r(n):
    return f"r{n}" if n < 13 else REGS[n]


def ast_reg(n):
    return ["r0", "r1", "r2", "r3", "r4", "r5", "r6", "r7", "r8", "r9", "r10", "r11", "r12", "sp", "lr", "pc"][n]


def b(flag):
    return "true" if flag else "false"


def wide(hw1, hw2):
    return [hw1 & 0xFF, hw1 >> 8, hw2 & 0xFF, hw2 >> 8]


def narrow(hw):
    return [hw & 0xFF, hw >> 8]


def expand_imm(imm12):
    """ThumbExpandImm, from the Armv8-M ARM."""
    if imm12 >> 10 == 0:
        x = imm12 & 0xFF
        kind = (imm12 >> 8) & 3
        return [x, (x << 16) | x, (x << 24) | (x << 8), (x << 24) | (x << 16) | (x << 8) | x][kind]
    unrotated = 0x80 | (imm12 & 0x7F)
    rot = imm12 >> 7
    return ((unrotated >> rot) | (unrotated << (32 - rot))) & 0xFFFFFFFF


def modified_imm(rng):
    kind = rng.randrange(5)
    if kind == 0:
        return rng.randrange(256)
    if kind < 4:
        return (kind << 8) | rng.randrange(1, 256)
    return (rng.randrange(8, 32) << 7) | rng.randrange(128)


def split12(imm12):
    return (imm12 >> 11) & 1, (imm12 >> 8) & 7, imm12 & 0xFF


def split16(imm16):
    return imm16 >> 12, (imm16 >> 11) & 1, (imm16 >> 8) & 7, imm16 & 0xFF


def signed(k, bits):
    return k - (1 << bits) if k >> (bits - 1) else k


# Each maker returns (ast, asm, bytes). Fields are drawn so that the instruction is valid.
def dp_reg(rng):
    op = rng.choice(list(DP))
    s = rng.random() < 0.5 if op in ("add", "sub", "and", "orr", "eor") else False
    d, n, m = rng.choice(GENERAL), rng.choice(LOW_GENERAL), rng.choice(GENERAL)
    if op == "orr":
        n = rng.choice(GENERAL[:-1])
    hw1 = 0xEA00 | DP[op] << 5 | s << 4 | n
    hw2 = d << 8 | m
    name = op + ("s" if s else "")
    return f"dp_reg {op}_op {b(s)} {ast_reg(d)} {ast_reg(n)} {ast_reg(m)}", f"{name}.w {r(d)}, {r(n)}, {r(m)}", wide(hw1, hw2)


def mov_reg(rng):
    d, m = rng.choice(GENERAL), rng.choice(GENERAL)
    return f"mov_reg {ast_reg(d)} {ast_reg(m)}", f"mov.w {r(d)}, {r(m)}", wide(0xEA4F, d << 8 | m)


def cmp_reg(rng):
    n, m = rng.choice(GENERAL), rng.choice(GENERAL)
    return f"cmp_reg {ast_reg(n)} {ast_reg(m)}", f"cmp.w {r(n)}, {r(m)}", wide(0xEBB0 | n, 0x0F00 | m)


def shift_imm(rng):
    kind = rng.choice(list(SHIFT))
    d, m, amount = rng.choice(GENERAL), rng.choice(GENERAL), rng.randrange(1, 32)
    hw2 = (amount >> 2) << 12 | d << 8 | (amount & 3) << 6 | SHIFT[kind] << 4 | m
    return f"shift_imm {kind} {ast_reg(d)} {ast_reg(m)} {amount}", f"{kind}.w {r(d)}, {r(m)}, #{amount}", wide(0xEA4F, hw2)


def dp_imm(rng):
    op = rng.choice(["and", "orr", "eor", "add", "adc", "sbc", "sub"])
    s = rng.random() < 0.5 if op in ("add", "sub") else False
    d, n = rng.choice(GENERAL), rng.choice(LOW_GENERAL)
    imm12 = modified_imm(rng)
    i, imm3, imm8 = split12(imm12)
    hw1 = 0xF000 | i << 10 | DP[op] << 5 | s << 4 | n
    hw2 = imm3 << 12 | d << 8 | imm8
    name = op + ("s" if s else "") + ("" if op in ("adc", "sbc") else ".w")
    return f"dp_imm {op}_op {b(s)} {ast_reg(d)} {ast_reg(n)} {imm12}", f"{name} {r(d)}, {r(n)}, #{expand_imm(imm12)}", wide(hw1, hw2)


def mov_imm(rng):
    d, imm12 = rng.choice(GENERAL), modified_imm(rng)
    i, imm3, imm8 = split12(imm12)
    return f"mov_imm {ast_reg(d)} {imm12}", f"mov.w {r(d)}, #{expand_imm(imm12)}", wide(0xF04F | i << 10, imm3 << 12 | d << 8 | imm8)


def cmp_imm(rng):
    n, imm12 = rng.choice(GENERAL), modified_imm(rng)
    i, imm3, imm8 = split12(imm12)
    return f"cmp_imm {ast_reg(n)} {imm12}", f"cmp.w {r(n)}, #{expand_imm(imm12)}", wide(0xF1B0 | i << 10 | n, imm3 << 12 | 0x0F00 | imm8)


def addw_subw(rng):
    name = rng.choice(["addw", "subw"])
    d, n, imm12 = rng.choice(GENERAL), rng.choice(LOW_GENERAL), rng.randrange(4096)
    if rng.random() < 0.2:
        d, n = 13, 13
    i, imm3, imm8 = split12(imm12)
    op = 0x0 if name == "addw" else 0x5
    hw1 = 0xF200 | i << 10 | op << 5 | n
    return f"{name} {ast_reg(d)} {ast_reg(n)} {imm12}", f"{name} {r(d)}, {r(n)}, #{imm12}", wide(hw1, imm3 << 12 | d << 8 | imm8)


def movw_movt(rng):
    name = rng.choice(["movw", "movt"])
    d, imm16 = rng.choice(GENERAL), rng.randrange(65536)
    imm4, i, imm3, imm8 = split16(imm16)
    hw1 = (0xF240 if name == "movw" else 0xF2C0) | i << 10 | imm4
    return f"{name} {ast_reg(d)} {imm16}", f"{name} {r(d)}, #{imm16}", wide(hw1, imm3 << 12 | d << 8 | imm8)


def shift_reg(rng):
    kind = rng.choice(list(SHIFT))
    d, n, m = rng.choice(GENERAL), rng.choice(GENERAL), rng.choice(GENERAL)
    return f"shift_reg {kind} {ast_reg(d)} {ast_reg(n)} {ast_reg(m)}", f"{kind}.w {r(d)}, {r(n)}, {r(m)}", wide(0xFA00 | SHIFT[kind] << 5 | n, 0xF000 | d << 8 | m)


def multiply(rng):
    d, n, m, a = (rng.choice(GENERAL) for _ in range(4))
    name = rng.choice(["mul", "mls", "udiv", "sdiv"])
    if name == "mul":
        return f"mul {ast_reg(d)} {ast_reg(n)} {ast_reg(m)}", f"mul {r(d)}, {r(n)}, {r(m)}", wide(0xFB00 | n, 0xF000 | d << 8 | m)
    if name == "mls":
        return f"mls {ast_reg(d)} {ast_reg(n)} {ast_reg(m)} {ast_reg(a)}", f"mls {r(d)}, {r(n)}, {r(m)}, {r(a)}", wide(0xFB00 | n, a << 12 | d << 8 | 0x10 | m)
    hw1 = (0xFBB0 if name == "udiv" else 0xFB90) | n
    return f"{name} {ast_reg(d)} {ast_reg(n)} {ast_reg(m)}", f"{name} {r(d)}, {r(n)}, {r(m)}", wide(hw1, 0xF0F0 | d << 8 | m)


def long_multiply(rng):
    name = rng.choice(["umull", "smull"])
    lo, hi = rng.sample(GENERAL, 2)
    n, m = rng.choice(GENERAL), rng.choice(GENERAL)
    hw1 = (0xFBA0 if name == "umull" else 0xFB80) | n
    return f"{name} {ast_reg(lo)} {ast_reg(hi)} {ast_reg(n)} {ast_reg(m)}", f"{name} {r(lo)}, {r(hi)}, {r(n)}, {r(m)}", wide(hw1, lo << 12 | hi << 8 | m)


def bits(rng):
    name = rng.choice(["clz", "rbit"])
    d, m = rng.choice(GENERAL), rng.choice(GENERAL)
    hw1 = (0xFAB0 if name == "clz" else 0xFA90) | m
    hw2 = 0xF000 | d << 8 | (0x80 if name == "clz" else 0xA0) | m
    return f"{name} {ast_reg(d)} {ast_reg(m)}", f"{name} {r(d)}, {r(m)}", wide(hw1, hw2)


def extend(rng):
    sign, width = rng.choice([True, False]), rng.choice(["byte", "half"])
    d, m = rng.choice(GENERAL), rng.choice(GENERAL)
    hw1 = 0xFA0F | (0 if width == "half" else 1) << 4 | (0 if sign else 1) << 4
    hw1 = 0xFA0F | {(True, "half"): 0x00, (False, "half"): 0x10, (True, "byte"): 0x40, (False, "byte"): 0x50}[(sign, width)]
    name = ("s" if sign else "u") + "xt" + width[0]
    return f"extend {b(sign)} {width} {ast_reg(d)} {ast_reg(m)}", f"{name}.w {r(d)}, {r(m)}", wide(hw1, 0xF080 | d << 8 | m)


def memory(rng):
    store = rng.random() < 0.5
    width = rng.choice(list(WIDTH))
    suffix, size = WIDTH[width]
    t, n = rng.choice(LOW_GENERAL), rng.choice(LOW_GENERAL + [13])
    name = ("str" if store else "ldr") + suffix
    if rng.random() < 0.7:
        imm = rng.randrange(4096)
        hw1 = 0xF880 | size << 5 | (0 if store else 1) << 4 | n
        ast = f"{'store' if store else 'load'} {width} {ast_reg(t)} {ast_reg(n)} {imm}"
        return ast, f"{name}.w {r(t)}, [{r(n)}, #{imm}]", wide(hw1, t << 12 | imm)
    imm = rng.randrange(1, 256)
    hw1 = 0xF800 | size << 5 | (0 if store else 1) << 4 | n
    ast = f"{'store' if store else 'load'}_neg {width} {ast_reg(t)} {ast_reg(n)} {imm}"
    return ast, f"{name} {r(t)}, [{r(n)}, #-{imm}]", wide(hw1, t << 12 | 0xC00 | imm)


def branch(rng):
    kind = rng.choice(["b", "bl", "b_cond"])
    if kind == "b_cond":
        k = rng.randrange(1 << 20)
        c = rng.randrange(14)
        s, j2, j1, imm6, imm11 = k >> 19, (k >> 18) & 1, (k >> 17) & 1, (k >> 11) & 63, k & 0x7FF
        hw1 = 0xF000 | s << 10 | c << 6 | imm6
        hw2 = 0x8000 | j1 << 13 | j2 << 11 | imm11
        return f"b_cond {COND_AST[c]} {k}", f"b{COND[c]}.w #{signed(k, 20) * 2}", wide(hw1, hw2)
    k = rng.randrange(1 << 24)
    s, i1, i2, imm10, imm11 = k >> 23, (k >> 22) & 1, (k >> 21) & 1, (k >> 11) & 0x3FF, k & 0x7FF
    j1, j2 = 1 - (i1 ^ s), 1 - (i2 ^ s)
    hw1 = 0xF000 | s << 10 | imm10
    hw2 = (0xD000 if kind == "bl" else 0x9000) | j1 << 13 | j2 << 11 | imm11
    return f"{kind} {k}", f"{'bl' if kind == 'bl' else 'b.w'} #{signed(k, 24) * 2}", wide(hw1, hw2)


def register_branch(rng):
    name = rng.choice(["bx", "blx"])
    m = rng.choice(GENERAL if name == "bx" else LOW_GENERAL)
    return f"{name} {ast_reg(m)}", f"{name} {r(m)}", narrow((0x4700 if name == "bx" else 0x4780) | m << 3)


def misc(rng):
    kind = rng.choice(["udf", "yield", "wfi", "nop"])
    if kind == "udf":
        imm = rng.randrange(65536)
        return f"udf {imm}", f"udf.w #{imm}", wide(0xF7F0 | imm >> 12, 0xA000 | (imm & 0xFFF))
    return kind, f"{kind}.w", wide(0xF3AF, 0x8000 | {"nop": 0, "yield": 1, "wfi": 3}[kind])


def push_pop(rng):
    pop = rng.random() < 0.5
    while True:
        mask = rng.randrange(1 << 13) | rng.choice([0, 1 << 14]) | (rng.choice([0, 1 << 15]) if pop else 0)
        if pop and mask >> 14 == 3:
            continue
        if bin(mask).count("1") >= 2:
            break
    names = [r(i) for i in range(16) if mask >> i & 1]
    hw1 = 0xE8BD if pop else 0xE92D
    return f"{'pop' if pop else 'push'} {mask}", f"{'pop' if pop else 'push'}.w {{{', '.join(names)}}}", wide(hw1, mask)


def primask(rng, kind=None):
    kind = kind or rng.choice(["cpsid", "cpsie", "mrs", "msr"])
    if kind in ("cpsid", "cpsie"):
        return kind, f"{kind} i", narrow(0xB672 if kind == "cpsid" else 0xB662)
    x = rng.choice(GENERAL)
    if kind == "mrs":
        return f"mrs_primask {ast_reg(x)}", f"mrs {r(x)}, primask", wide(0xF3EF, 0x8000 | x << 8 | 0x10)
    return f"msr_primask {ast_reg(x)}", f"msr primask, {r(x)}", wide(0xF380 | x, 0x8810)


MAKERS = [dp_reg, mov_reg, cmp_reg, shift_imm, dp_imm, mov_imm, cmp_imm, addw_subw, movw_movt, shift_reg,
          multiply, long_multiply, bits, extend, memory, branch, register_branch, misc, push_pop, primask]


def assemble(lines):
    out = subprocess.run(["llvm-mc", "-triple", "thumbv8m.main-none-eabi", "-show-encoding"],
                         input="\n".join(lines) + "\n", capture_output=True, text=True)
    if out.returncode != 0:
        sys.exit(out.stderr)
    encodings = re.findall(r"encoding: \[([^\]]*)\]", out.stdout)
    return [[int(x, 16) for x in e.split(",")] for e in encodings]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int, default=20, help="cases per kind of instruction")
    parser.add_argument("--out")
    args = parser.parse_args()
    rng = random.Random(args.seed)
    cases = [maker(rng) for maker in MAKERS for _ in range(args.count)]
    got = assemble([asm for _, asm, _ in cases])
    if len(got) != len(cases):
        sys.exit(f"llvm-mc gave {len(got)} encodings for {len(cases)} lines")
    bad = [(a, asm, mine, theirs) for (a, asm, mine), theirs in zip(cases, got) if mine != theirs]
    for a, asm, mine, theirs in bad:
        print(f"MISMATCH {asm:32} ours {bytes(mine).hex()} llvm {bytes(theirs).hex()}  ({a})", file=sys.stderr)
    print(f"{len(cases) - len(bad)} of {len(cases)} cases agree with llvm-mc", file=sys.stderr)
    if bad:
        sys.exit(1)
    if args.out:
        write_antt(args.out, cases, args.seed, args.count)


UNFOLD_ENCODE = (
    "encode bytes_of entry_of values pack reg_number dp_code shift_code cond_code width_code "
    "dp_reg_entry dp_imm_entry plain_entry register_entry multiply_entry memory_entry branch_entry "
    "push_pop_entry bx_entry cps_entry dp_reg_format dp_imm_format plain_format register_format "
    "multiply_format memory_format branch_format push_pop_format bx_format cps_format"
)
UNFOLD_DECODE = (
    "decode_list decode decode_with unpack table reg_of dp_of shift_of cond_of width_of moved "
    "dp_reg_entry dp_imm_entry plain_entry register_entry multiply_entry memory_entry branch_entry "
    "push_pop_entry bx_entry cps_entry dp_reg_format dp_imm_format plain_format register_format "
    "multiply_format memory_format branch_format push_pop_format bx_format cps_format dp_reg_build "
    "dp_imm_build plain_build register_build multiply_build memory_build branch_build "
    "push_pop_build bx_build cps_build"
)


def write_antt(path, cases, seed, count):
    names = sorted({w for ast, _, _ in cases for w in re.findall(r"[a-z_][a-z0-9_]*", ast)} - {"true", "false"})
    lines = [
        "-- Generated by tests/vectors.py from llvm-mc's encodings. Do not edit: run",
        f"-- `tests/vectors.py --seed {seed} --count {count} --out tests/src/Vectors.antt` again.",
        "",
        "from RattleThumb.Encode use",
        "    " + ", ".join(sorted({"decode_list", "encode", "bytes_of", "entry_of", "values", "reg_number", "dp_code",
                                   "shift_code", "cond_code", "width_code", "decode", "table", "reg_of", "dp_of",
                                   "shift_of", "cond_of", "width_of", "moved"}
                                  | {f"{k}_{s}" for k in ["dp_reg", "dp_imm", "plain", "register", "multiply", "memory",
                                                          "branch", "push_pop", "bx", "cps"] for s in ["entry", "format", "build"]})),
        "from RattleThumb.Format use decode_with, pack, unpack",
        "from RattleThumb.Inst use " + ", ".join(names),
        "from std.Bool use false, true",
        "from std.List use [], ◌∷◌",
        "from std.Option use some",
        "from std.Path use refl, ◌≡◌",
        "",
    ]
    for k, (ast, asm, data) in enumerate(cases):
        listed = "[ " + ", ".join(str(x) for x in data) + " ]"
        lines += [
            f"-- {asm}",
            f"encodes_{k} : encode ({ast}) ≡ {listed}",
            f"unfolding {UNFOLD_ENCODE}",
            f"encodes_{k} = refl",
            "",
            f"decodes_{k} : decode_list {listed} ≡ some ({ast}, {len(data)})",
            f"unfolding {UNFOLD_DECODE}",
            f"decodes_{k} = refl",
            "",
        ]
    open(path, "w").write("\n".join(lines))


if __name__ == "__main__":
    main()
