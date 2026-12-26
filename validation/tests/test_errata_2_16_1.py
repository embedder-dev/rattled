import re
import shutil
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
HERE = ROOT / "errata" / "es0565-2.16.1"
sys.path.insert(0, str(HERE))

import sweep  # noqa: E402


def encode(data: int, flags: int, pos: int, block: int = 0) -> int:
    return data | flags | (pos << 12) | ((block % sweep.BLOCK_FIELD) << 26)


class SweepTests(unittest.TestCase):
    def test_layout_matches_firmware(self):
        defines = dict(re.findall(r"#define (\w+) (0x[0-9a-f]+|\d+)", (HERE / "firmware" / "layout.h").read_text()))
        self.assertEqual(int(defines["TABLE_MAGIC"], 0), sweep.TABLE_MAGIC)
        self.assertEqual(int(defines["RESULT_MAGIC"], 0), sweep.RESULT_MAGIC)
        self.assertEqual(int(defines["CELL_MAGIC"], 0), sweep.CELL_MAGIC)
        self.assertEqual(int(defines["TICKS_PER_BIT"], 0), sweep.TICKS_PER_BIT)
        self.assertEqual(int(defines["CLOCKS_PER_TICK"], 0), sweep.CLOCKS_PER_TICK)
        self.assertEqual(int(defines["PAIRS_PER_BLOCK"], 0), sweep.PAIRS_PER_BLOCK)
        self.assertEqual(int(defines["IDLE_BITS_BEFORE_PAIR"], 0), sweep.IDLE_BITS_BEFORE_PAIR)
        shifts = dict(re.findall(r"#define (RX_\w+) \(1u << (\d+)\)", (HERE / "firmware" / "layout.h").read_text()))
        self.assertEqual({k: 1 << int(v) for k, v in shifts.items()}, {"RX_PE": sweep.RX_PE, "RX_FE": sweep.RX_FE, "RX_NE": sweep.RX_NE, "RX_ORE": sweep.RX_ORE})

    def test_block_fits_the_waveform_buffer(self):
        worst = max((c for which in ("smoke", "first", "confirm") for c in sweep.plan(which)), key=sweep.pair_ticks)
        words = sweep.PAIRS_PER_BLOCK * sweep.pair_ticks(worst) + sweep.IDLE_BITS_BEFORE_PAIR * sweep.TICKS_PER_BIT
        self.assertLessEqual(words, 16383)

    def test_data_bytes_match_the_firmware_sequence(self):
        self.assertEqual(sweep.data_bytes(1, 10), [0x55, 0xAA, 0x00, 0xFF, 0x80, 0x01, 33, 1, 197, 79])

    def test_classify(self):
        cell = sweep.Cell(offset=20, width=6, gap=0, pairs=3)
        sent = sweep.data_bytes(cell.seed, 6)
        rx = []
        for p in range(3):
            a, b = sweep.expected_rx(cell, p)
            rx.append(encode(sent[2 * p], 0, a))
            if p == 1:
                rx.append(encode(sent[2 * p + 1] ^ 0x10, 0, b))
            elif p == 2:
                pass
            else:
                rx.append(encode(sent[2 * p + 1], 0, b))
        counts = sweep.classify(cell, rx)
        self.assertEqual(counts, {"clean": 1, "silent": 1, "lost": 1})

    def test_block_numbers_wrap(self):
        cell = sweep.Cell(offset=24, width=4, gap=64, pairs=1500)
        sent = sweep.data_bytes(cell.seed, 2 * cell.pairs)
        rx = []
        for p in range(cell.pairs):
            block, within = divmod(p, sweep.PAIRS_PER_BLOCK)
            a, b = sweep.expected_rx(cell, within)
            rx += [encode(sent[2 * p], 0, a, block), encode(sent[2 * p + 1] ^ (p == 1400), 0, b, block)]
        self.assertEqual(sweep.classify(cell, rx), {"clean": 1499, "silent": 1})

    def test_flags_at_the_sampling_point_are_explained(self):
        at_sample = sweep.Cell(offset=14, width=4, gap=0, pairs=1)
        late = sweep.Cell(offset=24, width=4, gap=0, pairs=1)
        for cell, want in ((at_sample, "flagged"), (late, "unexplained")):
            a, b = sweep.expected_rx(cell, 0)
            sent = sweep.data_bytes(cell.seed, 2)
            counts = sweep.classify(cell, [encode(sent[0], sweep.RX_NE, a), encode(sent[1], 0, b)])
            self.assertEqual(counts, {want: 1})

    def test_expected_edges_include_the_glitch(self):
        plain = sweep.expected_edges(sweep.Cell(offset=0, width=0, gap=0))
        glitch = sweep.expected_edges(sweep.Cell(offset=20, width=6, gap=0))
        self.assertEqual(len(glitch), len(plain) + 2)
        self.assertTrue(sweep.stimulus_ok(sweep.Cell(offset=20, width=6, gap=0), [(t + 1000) & 0xFFFF for t in glitch]))
        self.assertIsNone(sweep.stimulus_ok(sweep.Cell(offset=20, width=6, gap=0), []))

    def test_table_roundtrip_size(self):
        cells = sweep.plan("smoke")
        self.assertEqual(len(sweep.pack_table(cells, "mux")), 20 + 12 * len(cells))

    @unittest.skipUnless(shutil.which("arm-none-eabi-gcc"), "needs arm-none-eabi-gcc")
    def test_firmware_builds(self):
        subprocess.run(["make", "-s", "-C", str(HERE / "firmware")], check=True)


if __name__ == "__main__":
    unittest.main()
