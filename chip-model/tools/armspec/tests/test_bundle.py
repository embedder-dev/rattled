"""bundle.py and the clean-text paths of asl.py and asl2lean.py, on the synthetic fixture_bundle/.

    python3 tests/test_bundle.py
"""

from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))

import asl  # noqa: E402
import bundle  # noqa: E402
import run  # noqa: E402

FIXTURE = HERE / "fixture_bundle"


class BundleTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.spec = bundle.build_spec(bundle.read_bundle(FIXTURE))
        cls.encs = {f"{i['name']} {e['id']}": e for i in cls.spec["instructions"] for e in i["encodings"]}

    def test_headings(self):
        self.assertEqual(bundle.heading("ADD_SP_i"), "ADD (SP plus immediate)")
        self.assertEqual(bundle.heading("MOV_rr"), "MOV (register-shifted register)")
        self.assertEqual(bundle.heading("LDRB_l"), "LDRB (literal)")
        self.assertEqual(bundle.heading("CBNZ"), "CBNZ, CBZ")
        self.assertEqual(sorted(self.encs), ["ADD (immediate) T1", "PUTB T1"])

    def test_t16_layout(self):
        e = self.encs["ADD (immediate) T1"]
        self.assertTrue(e["ok"])
        self.assertEqual(e["pattern"], "0001110xxxxxxxxx")
        self.assertEqual(e["fields"], [{"name": "imm3", "hi": 8, "lo": 6},
                                       {"name": "Rn", "hi": 5, "lo": 3},
                                       {"name": "Rd", "hi": 2, "lo": 0}])

    def test_t32_layout_and_should_be_bits(self):
        e = self.encs["PUTB T1"]
        self.assertTrue(e["ok"])
        # (0)/(1) are should-be bits: any value decodes, so the pattern has x. [0] must be 0.
        self.assertEqual(e["pattern"], "1111001011x0xxxx 10xxxxxxxxxxxxxx")
        self.assertEqual(e["should_be"], "xxxxxxxxxx0xxxxx xx10xx00xxxxxxxx")
        self.assertIn({"name": "Rn", "hi": 19, "lo": 16}, e["fields"])
        self.assertIn({"name": "lane", "hi": 11, "lo": 10}, e["fields"])

    def test_bad_layouts(self):
        self.assertFalse(bundle.parse_enc("T16\n15:12 0001\n")["ok"])  # bits 11:0 missing
        self.assertFalse(bundle.parse_enc("T16\n15:12 001\n11:0 imm12\n")["ok"])  # 3 bits for 4

    def test_clean_parsing(self):
        asl.REPAIR = False
        try:
            stmts = asl.parse_stmts("x = a &&\n    b;\nif c\n   then y = 1;\n")
            self.assertEqual(len(stmts), 2)
            (s,) = asl.parse_stmts("ok = UInt(v) IN {0..3, 7};")
            self.assertIsInstance(s.rhs.items[0], asl.Range)
            funcs, protos, members = asl.parse_declarations((FIXTURE / "Kinds.asl").read_text())
            self.assertEqual(members, ["Plain", "Kind_Other"])
            self.assertEqual([f.name for f in funcs], ["NoKind"])
            (f,), _ = asl.parse_definitions((FIXTURE / "Field.asl").read_text())
            self.assertTrue(f.params[0].ref and f.params[0].name == "word")
        finally:
            asl.REPAIR = True

    def test_translation(self):
        with tempfile.TemporaryDirectory() as tmp:
            spec = Path(tmp, "spec.json")
            spec.write_text(json.dumps(self.spec))
            out = Path(tmp, "Generated.lean")
            run.main([str(spec), "-o", str(out)])
            lean = out.read_text()
            report = Path(str(out) + ".report.md").read_text()
        for section in ("did not parse", "did not translate", "Encodings skipped"):
            body = report.split(section, 1)[1].split("##", 1)[0]
            self.assertIn("None.", body, section)
        # The reference parameter's new value comes back to the caller's variable.
        self.assertRegex(lean, r"let (t\d+) ← asl_set_Field_3 v_word .*\n\s+v_word := \1")
        # Zeros() takes its width from the declaration.
        self.assertIn("ASL.prim_Zeros (ASL.Val.int 32)", lean)
        # A declared global and a register field are state, not locals.
        self.assertIn('ASL.ArmSem.setVar "_Next"', lean)
        self.assertIn('ASL.ArmSem.setFld "STATUS" "J"', lean)
        self.assertIn('(ASL.Val.enum "Plain")', lean)
        self.assertIn("ASL.inRanges", lean)


if __name__ == "__main__":
    unittest.main()
