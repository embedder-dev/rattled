"""The ES0565 2.16.1 sweep: builds the cell table the reproducer firmware reads, decodes its result
block, and classifies every frame pair (README.md, "Classifying each pair").

    python3 sweep.py plan --pass first > cells.jsonl
    python3 sweep.py table cells.jsonl --wiring mux > table.bin
    python3 sweep.py decode cells.jsonl results.bin > cells-results.jsonl
"""

import argparse
import json
import struct
import sys
from collections import Counter
from dataclasses import dataclass

TABLE_MAGIC = 0x31314731
RESULT_MAGIC = 0x31314752
CELL_MAGIC = 0x4C4C4543
TICKS_PER_BIT = 32
IDLE_BITS_BEFORE_PAIR = 2
PAIRS_PER_BLOCK = 20
BLOCK_FIELD = 64
FRAME_TICKS = 10 * TICKS_PER_BIT
CLOCKS_PER_TICK = 9
CELL_OVER8, CELL_ONEBIT, CELL_FILTER = 1, 2, 4
RX_PE, RX_FE, RX_NE, RX_ORE = 1 << 8, 1 << 9, 1 << 10, 1 << 11
WIRINGS = {"wired": 0, "mux": 2}
CELL_FORMAT = "<4BHHI"
TABLE_HEADER = "<5I"
RESULTS_HEADER = "<8I"
CELL_OUT = "<6I"
PATTERNS = [0x55, 0xAA, 0x00, 0xFF, 0x80, 0x01]
CLASSES = ["clean", "flagged", "silent", "lost", "extra", "unexplained"]


@dataclass(frozen=True)
class Cell:
    offset: int
    width: int
    gap: int
    over8: bool = False
    onebit: bool = False
    filter: int = 0
    pairs: int = 1000
    seed: int = 1

    @property
    def flags(self) -> int:
        return (CELL_OVER8 if self.over8 else 0) | (CELL_ONEBIT if self.onebit else 0) | (CELL_FILTER if self.filter else 0)

    def to_json(self) -> dict:
        return self.__dict__.copy()


def data_bytes(seed: int, count: int) -> list[int]:
    """The firmware's data_byte(): six fixed patterns, then xorshift32 from the seed."""
    state = seed or 1
    out = []
    for i in range(count):
        if i < len(PATTERNS):
            out.append(PATTERNS[i])
            continue
        state ^= (state << 13) & 0xFFFFFFFF
        state ^= state >> 17
        state ^= (state << 5) & 0xFFFFFFFF
        out.append(state & 0xFF)
    return out


def pair_ticks(cell: Cell) -> int:
    return IDLE_BITS_BEFORE_PAIR * TICKS_PER_BIT + FRAME_TICKS + cell.gap + FRAME_TICKS


def expected_rx(cell: Cell, pair_in_block: int) -> tuple[int, int]:
    """Word indices in the block where frames A and B finish their stop bit's middle."""
    a = pair_in_block * pair_ticks(cell) + IDLE_BITS_BEFORE_PAIR * TICKS_PER_BIT
    b = a + FRAME_TICKS + cell.gap
    mid_stop = 9 * TICKS_PER_BIT + TICKS_PER_BIT // 2
    return a + mid_stop, b + mid_stop


def glitch_hits_sample_point(cell: Cell) -> bool:
    """Whether the glitch overlaps the stop bit's sampling window (samples 8 to 10 of 16, or
    their equivalent with OVER8), where NE or FE is the documented behaviour."""
    if not cell.width or (cell.filter and cell.width < cell.filter):
        return False
    lo, hi = (7 * TICKS_PER_BIT) // 16, (10 * TICKS_PER_BIT) // 16
    return cell.offset < hi and cell.offset + cell.width > lo


def plan(which: str) -> list[Cell]:
    cells = []
    if which == "first":
        for gap in (0, 16, 64):
            cells.append(Cell(offset=0, width=0, gap=gap))
            for width in range(2, 16, 2):
                for offset in range(0, 32):
                    cells.append(Cell(offset=offset, width=width, gap=gap))
    elif which == "confirm":
        n = 10000
        for gap in (0, 16, 64):
            cells.append(Cell(0, 0, gap, pairs=n))
        corrupting = [Cell(24, 4, 64, pairs=n), Cell(20, 2, 16, pairs=n), Cell(22, 8, 16, pairs=n), Cell(28, 2, 64, pairs=n), Cell(26, 6, 64, pairs=n)]
        cells += corrupting
        cells += [Cell(c.offset, c.width, c.gap, filter=16, pairs=n) for c in corrupting]
        cells += [Cell(24, 4, 64, over8=True, pairs=n), Cell(24, 4, 64, onebit=True, pairs=n), Cell(24, 4, 64, over8=True, onebit=True, pairs=n)]
        cells += [Cell(22, w, 64, pairs=n) for w in (8, 9, 10)]
        cells += [Cell(24, 4, g, pairs=n) for g in (10, 11, 12, 13)]
        cells += [Cell(16, 2, 64, pairs=n), Cell(24, 4, 0, pairs=n)]
    elif which == "smoke":
        cells = [Cell(0, 0, 0, pairs=100), Cell(4, 4, 0, pairs=100), Cell(20, 6, 0, pairs=100), Cell(20, 6, 0, filter=16, pairs=100)]
    else:
        raise ValueError(which)
    return cells


def pack_table(cells: list[Cell], wiring: str) -> bytes:
    body = b"".join(struct.pack(CELL_FORMAT, c.offset, c.width, c.gap, c.flags, c.pairs, c.filter, c.seed) for c in cells)
    return struct.pack(TABLE_HEADER, TABLE_MAGIC, 0, len(cells), struct.calcsize(CELL_FORMAT), WIRINGS[wiring]) + body


def unpack_results(blob: bytes) -> tuple[dict, list[dict]]:
    magic, _version, count, size, _hint, rcc_cr, rcc_cfgr2, rcc_ccipr1 = struct.unpack_from(RESULTS_HEADER, blob)
    if magic != RESULT_MAGIC:
        raise ValueError(f"the result block has magic {magic:#x}; the firmware did not finish")
    header = {"cells": count, "bytes": size, "rcc_cr": f"0x{rcc_cr:08x}", "rcc_cfgr2": f"0x{rcc_cfgr2:08x}", "rcc_ccipr1": f"0x{rcc_ccipr1:08x}"}
    off = struct.calcsize(RESULTS_HEADER)
    out = []
    for _ in range(count):
        cmagic, index, nbytes, edges, overflow, dma_errors = struct.unpack_from(CELL_OUT, blob, off)
        if cmagic != CELL_MAGIC:
            raise ValueError(f"cell record at {off:#x} has magic {cmagic:#x}")
        off += struct.calcsize(CELL_OUT)
        rx = list(struct.unpack_from(f"<{nbytes}I", blob, off))
        off += 4 * nbytes
        edge_times = list(struct.unpack_from(f"<{edges}H", blob, off))
        off += (2 * edges + 3) & ~3
        out.append({"index": index, "rx": rx, "edges": edge_times, "overflow": overflow, "dma_errors": dma_errors})
    return header, out


def classify(cell: Cell, rx: list[int]) -> Counter:
    """Counts pairs by class. Each received byte goes to the pair whose expected receive time is
    nearest, within its block. The firmware keeps only six bits of the block number, and blocks
    play in order, so the count is unwrapped: a smaller block field than the last one means 64
    more blocks. That fails only if 64 blocks in a row (1,280 pairs) receive nothing."""
    sent = data_bytes(cell.seed, 2 * cell.pairs)
    by_pair: dict[int, list[tuple[int, int, int]]] = {p: [] for p in range(cell.pairs)}
    base, last = 0, 0
    for word in rx:
        data, flags, pos, field = word & 0xFF, word & 0xF00, (word >> 12) & 0x3FFF, word >> 26
        if field < last:
            base += BLOCK_FIELD
        last = field
        block = base + field
        first = block * PAIRS_PER_BLOCK
        n = min(PAIRS_PER_BLOCK, cell.pairs - first)
        if n <= 0:
            continue
        best = min(range(n), key=lambda p: min(abs(pos - t) for t in expected_rx(cell, p)))
        by_pair[first + best].append((pos, data, flags))
    counts: Counter = Counter()
    sample_hit = glitch_hits_sample_point(cell)
    for p in range(cell.pairs):
        got = by_pair[p]
        want = sent[2 * p : 2 * p + 2]
        if len(got) < 2:
            counts["lost"] += 1
        elif len(got) > 2:
            counts["extra"] += 1
        else:
            data = [g[1] for g in got]
            flags = got[0][2] | got[1][2]
            ne_onebit = cell.onebit and flags == RX_NE
            if data == want and not flags:
                counts["clean"] += 1
            elif data != want and not flags:
                counts["silent"] += 1
            elif sample_hit or ne_onebit:
                counts["flagged"] += 1
            else:
                counts["unexplained"] += 1
    return counts


def expected_edges(cell: Cell) -> list[int]:
    """Edge times of the first pair in clock cycles, relative to its first edge."""
    sent = data_bytes(cell.seed, 2)
    levels: list[int] = []

    def level(n: int, v: int) -> None:
        levels.extend([v] * n)

    def frame(byte: int, glitch: bool) -> None:
        level(TICKS_PER_BIT, 0)
        for b in range(8):
            level(TICKS_PER_BIT, (byte >> b) & 1)
        start = len(levels)
        level(TICKS_PER_BIT, 1)
        if glitch and cell.width and not (cell.filter and cell.width < cell.filter):
            for i in range(cell.width):
                if start + cell.offset + i < len(levels):
                    levels[start + cell.offset + i] = 0

    level(IDLE_BITS_BEFORE_PAIR * TICKS_PER_BIT, 1)
    frame(sent[0], True)
    level(cell.gap, 1)
    frame(sent[1], False)
    level(IDLE_BITS_BEFORE_PAIR * TICKS_PER_BIT, 1)
    edges = [i for i in range(1, len(levels)) if levels[i] != levels[i - 1]]
    return [(e - edges[0]) * CLOCKS_PER_TICK for e in edges]


def stimulus_ok(cell: Cell, captured: list[int]) -> bool | None:
    """Whether the captured edges of the first pair match the table to within one tick. None
    when nothing was captured (mux wiring)."""
    if not captured:
        return None
    want = expected_edges(cell)
    got = [(t - captured[0]) & 0xFFFF for t in captured[: len(want)]]
    return len(got) == len(want) and all(abs(g - w) <= CLOCKS_PER_TICK for g, w in zip(got, want))


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("plan")
    p.add_argument("--pass", dest="which", default="first", choices=["first", "smoke", "confirm"])
    p = sub.add_parser("table")
    p.add_argument("cells")
    p.add_argument("--wiring", choices=sorted(WIRINGS), required=True)
    p = sub.add_parser("decode")
    p.add_argument("cells")
    p.add_argument("results")
    args = ap.parse_args()
    if args.cmd == "plan":
        for c in plan(args.which):
            print(json.dumps(c.to_json(), separators=(",", ":")))
    elif args.cmd == "table":
        cells = [Cell(**json.loads(line)) for line in open(args.cells) if line.strip()]
        sys.stdout.buffer.write(pack_table(cells, args.wiring))
    else:
        cells = [Cell(**json.loads(line)) for line in open(args.cells) if line.strip()]
        header, outs = unpack_results(open(args.results, "rb").read())
        print(json.dumps({"header": header}), file=sys.stderr)
        for o in outs:
            c = cells[o["index"]]
            counts = classify(c, o["rx"])
            row = c.to_json() | {"counts": {k: counts.get(k, 0) for k in CLASSES}, "overflow": o["overflow"], "dma_errors": o["dma_errors"], "stimulus_ok": stimulus_ok(c, o["edges"])}
            print(json.dumps(row, separators=(",", ":")))
    return 0


if __name__ == "__main__":
    sys.exit(main())
