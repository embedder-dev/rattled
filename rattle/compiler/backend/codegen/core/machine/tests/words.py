#!/usr/bin/env python3
"""Test cases for the Core Machine's word arithmetic in `src/Words.antt`.

Computes each case with Python's own integers, where a signed word is a negative number rather than
a two's complement, and writes `tests/src/Words.antt`: for each case, that the AnTT definition gives
the same number, proved by `refl`.

    words.py [--seed N] [--count N] [--out FILE]
"""
import argparse
import random

WORDS = {"word32": 32, "word64": 64}
WIDTHS = {"bits8": 8, "bits16": 16, "bits32": 32, "bits64": 64}
UNFOLD = (
    "unfolding modulus half wrap negate is_negative biased magnitude alu pair alu_pair high eqb_bool "
    "multiply_wide shift signed_divides divides divide leading_zeros trailing_zeros ones count compare "
    "width_bits extend read write test_bit"
)


def signed(bits, a):
    a %= 1 << bits
    return a - (1 << bits) if a >> (bits - 1) else a


def alu(bits, op, a, b):
    m = 1 << bits
    a, b = a % m, b % m
    return {"add": a + b, "sub": a - b, "and": a & b, "or": a | b, "xor": a ^ b, "mul": a * b}[op] % m


def alu_pair(bits, op, ah, al, bh, bl):
    m = 1 << bits
    x = (ah % m) * m + al % m
    y = (bh % m) * m + bl % m
    return (x + y if op == "add_pair" else x - y) % (m * m)


def multiply_wide(bits, sign, a, b):
    m = 1 << bits
    if sign:
        return signed(bits, a) * signed(bits, b) % (m * m)
    return (a % m) * (b % m)


def shift(bits, op, a, k):
    m = 1 << bits
    k %= bits
    if op == "shl":
        return ((a % m) << k) % m
    if op == "shr":
        return (a % m) >> k
    return (signed(bits, a) >> k) % m


def truncating(x, y):
    q = abs(x) // abs(y)
    return q if (x < 0) == (y < 0) else -q


def divides(bits, op, a, b):
    m = 1 << bits
    if b % m == 0:
        return False
    if op in ("sdiv", "srem"):
        return not (signed(bits, a) == -(m >> 1) and signed(bits, b) == -1)
    return True


def divide(bits, op, a, b):
    m = 1 << bits
    if op == "udiv":
        return (a % m) // (b % m)
    if op == "urem":
        return (a % m) % (b % m)
    x, y = signed(bits, a), signed(bits, b)
    q = truncating(x, y)
    return (q if op == "sdiv" else x - q * y) % m


def count(bits, op, a):
    a %= 1 << bits
    if op == "clz":
        return bits - a.bit_length()
    if op == "ctz":
        return bits if a == 0 else (a & -a).bit_length() - 1
    return bin(a).count("1")


def compare(bits, c, a, b):
    m = 1 << bits
    ua, ub = a % m, b % m
    sa, sb = signed(bits, a), signed(bits, b)
    return {
        "eq": ua == ub, "ne": ua != ub,
        "ult": ua < ub, "ule": ua <= ub, "ugt": ua > ub, "uge": ua >= ub,
        "slt": sa < sb, "sle": sa <= sb, "sgt": sa > sb, "sge": sa >= sb,
    }[c]


def extend(bits, sign, width, a):
    m = 1 << bits
    low = a % (1 << width)
    if sign and low >> (width - 1):
        low -= 1 << width
    return low % m if sign else (a % m) % (1 << width)


def memory(i):
    """The bytes that the read and write cases start from: `λ i. (i * 37 + 11) % 256`."""
    return (i * 37 + 11) % 256


def read(address, size):
    return sum(memory(address + i) << (8 * i) for i in range(size))


def write(address, size, value, at):
    if address <= at < address + size:
        return (value >> (8 * (at - address))) & 255
    return memory(at)


def word_cases(rng, bits, count_):
    m = 1 << bits
    edges = [0, 1, 2, m - 1, m - 2, m >> 1, (m >> 1) - 1, (m >> 1) + 1, 0x7F, 0x80, 0xFF, 0xFFFF]
    out = []
    for _ in range(count_):
        pick = lambda: rng.choice(edges) if rng.random() < 0.4 else rng.randrange(m)
        out.append((pick(), pick()))
    return out


def boolean(b):
    return "true" if b else "false"


def generate(seed, count_):
    rng = random.Random(seed)
    cases = []  # (comment, lhs, rhs)
    for word, bits in WORDS.items():
        pairs = word_cases(rng, bits, count_)
        for op in ["add", "sub", "and", "or", "xor", "mul"]:
            for a, b in pairs:
                cases.append((f"alu {word} {op}", f"alu {word} {op} {a} {b}", str(alu(bits, op, a, b))))
        for op in ["add_pair", "sub_pair"]:
            for (a, b), (c, d) in zip(pairs, pairs[1:] + pairs[:1]):
                cases.append((f"pair {word} {op}", f"alu_pair {word} {op} {a} {b} {c} {d}",
                              str(alu_pair(bits, op, a, b, c, d))))
        for sign in [False, True]:
            for a, b in pairs:
                cases.append((f"wide {word}", f"multiply_wide {word} {boolean(sign)} {a} {b}",
                              str(multiply_wide(bits, sign, a, b))))
        for op in ["shl", "shr", "sar"]:
            for a, b in pairs:
                k = b % (2 * bits) if rng.random() < 0.7 else b
                cases.append((f"shift {word} {op}", f"shift {word} {op} {a} {k}", str(shift(bits, op, a, k))))
        for op in ["udiv", "urem", "sdiv", "srem"]:
            for a, b in pairs + [((1 << bits) >> 1, (1 << bits) - 1), (5, 0)]:
                ok = divides(bits, op, a, b)
                cases.append((f"divides {word} {op}", f"divides {word} {op} {a} {b}", boolean(ok)))
                if ok:
                    cases.append((f"divide {word} {op}", f"divide {word} {op} {a} {b}",
                                  str(divide(bits, op, a, b))))
        for op in ["clz", "ctz", "popcount"]:
            for a, _ in pairs:
                cases.append((f"count {word} {op}", f"count {word} {op} {a}", str(count(bits, op, a))))
        for c in ["eq", "ne", "ult", "ule", "ugt", "uge", "slt", "sle", "sgt", "sge"]:
            for a, b in pairs + [(pairs[0][0], pairs[0][0])]:
                cases.append((f"compare {word} {c}", f"compare {word} {c} {a} {b}",
                              boolean(compare(bits, c, a, b))))
        for width, wbits in WIDTHS.items():
            if wbits > bits:
                continue
            for sign in [False, True]:
                for a, _ in pairs:
                    cases.append((f"extend {word} {width}", f"extend {word} {boolean(sign)} {width} {a}",
                                  str(extend(bits, sign, wbits, a))))
    for size in [1, 2, 4, 8]:
        for _ in range(count_):
            address = rng.randrange(1 << 16)
            cases.append(("read", f"read (λ i. (i * 37 + 11) % 256) {address} {size}", str(read(address, size))))
            value = rng.randrange(1 << (8 * size))
            for at in [address - 1, address, address + size - 1, address + size]:
                cases.append(("write", f"write (λ i. (i * 37 + 11) % 256) {address} {size} {value} {at}",
                              str(write(address, size, value, at))))
    return cases


def render(cases, seed, count_):
    lines = [
        "-- Generated by tests/words.py, which computes each case with Python's integers. Do not edit:",
        f"-- run `tests/words.py --seed {seed} --count {count_} --out tests/src/Words.antt` again.",
        "",
        "from Prim.Native.Nat use ◌*◌, ◌+◌, ◌%◌",
        "from RattleCoreMachine.Ops use",
        "    add, add_pair, and, bits16, bits32, bits64, bits8, clz, ctz, eq, mul, ne, or, popcount, sar,",
        "    sdiv, sge, sgt, shl, shr, sle, slt, srem, sub, sub_pair, udiv, uge, ugt, ule, ult, urem, word32,",
        "    word64, xor",
        "from RattleCoreMachine.Words use",
        "    alu, alu_pair, biased, compare, count, divide, divides, eqb_bool, extend, half, high,",
        "    is_negative, leading_zeros, magnitude, modulus, multiply_wide, negate, ones, pair, read, shift,",
        "    signed_divides, trailing_zeros, width_bits, wrap, write",
        "from native.Bits use test_bit",
        "from std.Bool use false, true",
        "from std.Path use refl, ◌≡◌",
    ]
    for k, (comment, lhs, rhs) in enumerate(cases):
        lines += ["", f"-- {comment}", f"case_{k} : {lhs} ≡ {rhs}", UNFOLD, f"case_{k} = refl"]
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int, default=6)
    parser.add_argument("--out")
    args = parser.parse_args()
    cases = generate(args.seed, args.count)
    text = render(cases, args.seed, args.count)
    if args.out:
        with open(args.out, "w") as f:
            f.write(text)
    else:
        print(text, end="")
    print(f"{len(cases)} cases")


if __name__ == "__main__":
    main()
