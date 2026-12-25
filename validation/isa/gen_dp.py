"""Random integer data-processing cases, to check the harness before the model exists (WS4 plan,
week 2, task 8). The encodings are built here, field by field, so the output depends only on the
seed. Registers stay in r0 to r12, which keeps every case clear of UNPREDICTABLE encodings.

    python3 isa/gen_dp.py --count 10000 --seed 1 > cases.jsonl
"""

import argparse
import json
import random
import sys

PROFILE = "armv8m-main/v0"
EDGES = [
    0x00000000, 0x00000001, 0xFFFFFFFF, 0x7FFFFFFF, 0x80000000, 0x80000001, 0xFFFFFFFE,
    0x0000001F, 0x00000020, 0x00000021, 0x000000FF, 0x00000100, 0x0000FFFF, 0x00010000,
]
# T32 data processing opcodes that need no special case for r0 to r12.
T32_DP_OPS = {"and": 0b0000, "bic": 0b0001, "orr": 0b0010, "orn": 0b0011, "eor": 0b0100,
              "add": 0b1000, "adc": 0b1010, "sbc": 0b1011, "sub": 0b1101, "rsb": 0b1110}


def hw(*halfwords: int) -> str:
    return "".join(f"{h:04x}" for h in halfwords)


def lo(rng: random.Random) -> int:
    return rng.randrange(8)


def gp(rng: random.Random) -> int:
    return rng.randrange(13)


def t16_dp_register(rng):
    op = rng.randrange(16)
    return "t16-dp-reg", hw(0x4000 | op << 6 | lo(rng) << 3 | lo(rng))


def t16_shift_immediate(rng):
    op = rng.randrange(3)
    return "t16-shift-imm", hw(op << 11 | rng.randrange(32) << 6 | lo(rng) << 3 | lo(rng))


def t16_add_sub_3(rng):
    opc = rng.randrange(4)
    return "t16-addsub3", hw(0x1800 | opc << 9 | lo(rng) << 6 | lo(rng) << 3 | lo(rng))


def t16_imm8(rng):
    op = rng.randrange(4)
    return "t16-imm8", hw(0x2000 | op << 11 | lo(rng) << 8 | rng.randrange(256))


def modified_immediate(rng) -> int:
    while True:
        imm12 = rng.randrange(1 << 12)
        if imm12 >> 10 == 0 and (imm12 >> 8) & 3 != 0 and imm12 & 0xFF == 0:
            continue  # UNPREDICTABLE in ThumbExpandImm
        return imm12


def t32_dp_immediate(rng):
    op = T32_DP_OPS[rng.choice(sorted(T32_DP_OPS))]
    s = rng.randrange(2)
    imm12 = modified_immediate(rng)
    i, imm3, imm8 = imm12 >> 11, (imm12 >> 8) & 7, imm12 & 0xFF
    return "t32-dp-imm", hw(0xF000 | i << 10 | op << 5 | s << 4 | gp(rng), imm3 << 12 | gp(rng) << 8 | imm8)


def t32_dp_shifted(rng):
    op = T32_DP_OPS[rng.choice(sorted(T32_DP_OPS))]
    s = rng.randrange(2)
    imm5 = rng.randrange(32)
    shift = rng.randrange(4)
    return "t32-dp-shift", hw(0xEA00 | op << 5 | s << 4 | gp(rng), (imm5 >> 2) << 12 | gp(rng) << 8 | (imm5 & 3) << 6 | shift << 4 | gp(rng))


def t32_multiply(rng):
    kind = rng.choice(["mul", "mla", "mls", "sdiv", "udiv", "umull", "smull"])
    rn, rm, rd = gp(rng), gp(rng), gp(rng)
    if kind == "mul":
        return "t32-mul", hw(0xFB00 | rn, 0xF000 | rd << 8 | rm)
    if kind in ("mla", "mls"):
        return f"t32-{kind}", hw(0xFB00 | rn, gp(rng) << 12 | rd << 8 | (0x10 if kind == "mls" else 0) | rm)
    if kind in ("sdiv", "udiv"):
        return f"t32-{kind}", hw((0xFB90 if kind == "sdiv" else 0xFBB0) | rn, 0xF0F0 | rd << 8 | rm)
    lo_reg = gp(rng)
    hi_reg = rng.choice([r for r in range(13) if r != lo_reg])
    return f"t32-{kind}", hw((0xFBA0 if kind == "umull" else 0xFB80) | rn, lo_reg << 12 | hi_reg << 8 | rm)


FORMS = [t16_dp_register, t16_shift_immediate, t16_add_sub_3, t16_imm8, t32_dp_immediate, t32_dp_shifted, t32_multiply]


def operand(rng: random.Random) -> int:
    return rng.choice(EDGES) if rng.random() < 0.5 else rng.getrandbits(32)


def generate(count: int, seed: int, max_instructions: int = 1) -> list[dict]:
    rng = random.Random(seed)
    cases = []
    for n in range(count):
        tags, code = [], []
        for _ in range(rng.randint(1, max_instructions)):
            tag, text = rng.choice(FORMS)(rng)
            tags.append(tag)
            code.append(text)
        cases.append({
            "id": f"dp-s{seed}-{n:06d}",
            "profile": PROFILE,
            "code": code,
            "regs": {f"r{i}": f"0x{operand(rng):08x}" for i in range(13)} | {"lr": f"0x{rng.getrandbits(32):08x}"},
            "apsr": f"0x{(rng.getrandbits(5) << 27) | (rng.getrandbits(4) << 16):08x}",
            "tags": sorted(set(tags)),
            "gen": {"name": "isa/gen_dp.py", "seed": seed},
        })
    return cases


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--count", type=int, default=1000)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--max-instructions", type=int, default=1, choices=range(1, 5))
    args = ap.parse_args()
    for c in generate(args.count, args.seed, args.max_instructions):
        sys.stdout.write(json.dumps(c, separators=(",", ":")) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
