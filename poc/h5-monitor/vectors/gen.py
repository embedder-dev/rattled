#!/usr/bin/env python3
"""Writes the fixed vector corpus of the differential: gen.py SEED STEPS > corpus.txt

Each block starts with `config OFFSET GAIN I_MAX`, then one `COUNTS VALID RESET` per step. The same
seed and count always give the same file. The corpus covers each configuration's trip boundary
(the magnitudes just below, at and above it, in both directions), counts at 0, 4095, 4096 and
65535, invalid flags, resets in every mode, and runs of random samples.
"""

import random
import sys

CONFIGS = [
    (2048, 3200, 20000),  # midscale offset, 12.5 mA per count, 20 A
    (0, 256, 1000),  # one-sided, 1 mA per count
    (4095, 65535, 8388607),  # largest gain and I_max: never trips on current
    (2000, 1, 0),  # smallest gain, I_max 0: trips at a magnitude of 256
    (1234, 777, 4321),
]


def current(offset, gain, counts):
    return (abs(counts - offset) * gain) >> 8


def boundary(offset, gain, i_max):
    """The magnitudes just below, at and above the first one whose current exceeds I_max. It
    searches by the requirement's formula, not by the code's threshold."""
    first = next((m for m in range(70000) if current(0, gain, m) > i_max), None)
    return [] if first is None else [first - 1, first, first + 1]


def blocks(rng, steps):
    per = steps // len(CONFIGS)
    for offset, gain, i_max in CONFIGS:
        yield f"config {offset} {gain} {i_max}"
        edges = []
        for m in boundary(offset, gain, i_max):
            edges += [offset + m, offset - m]
        edges += [0, 1, 4094, 4095, 4096, 65535, offset]
        edges = [c for c in edges if 0 <= c <= 65535]
        written = 0
        while written < per:
            kind = rng.random()
            if kind < 0.05:
                line = (rng.choice(edges), 1, 1)  # arm or reset at an edge
            elif kind < 0.35:
                line = (rng.choice(edges), 1 if rng.random() < 0.9 else 0, 1 if rng.random() < 0.1 else 0)
            elif kind < 0.40:
                line = (rng.randrange(65536), rng.randrange(2), rng.randrange(2))
            else:
                near = offset + rng.randint(-200, 200)
                line = (min(4095, max(0, near)), 1, 1 if rng.random() < 0.02 else 0)
            yield "%d %d %d" % line
            written += 1


def main():
    seed, steps = int(sys.argv[1]), int(sys.argv[2])
    rng = random.Random(seed)
    out = sys.stdout
    for line in blocks(rng, steps):
        out.write(line + "\n")


if __name__ == "__main__":
    main()
