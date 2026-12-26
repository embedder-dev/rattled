import json
import re
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

import jsonschema  # noqa: E402

from vcase import case, compare, expect, profile  # noqa: E402

FORMAT = ROOT / "format"


def schema(name: str) -> jsonschema.Draft202012Validator:
    s = json.loads((FORMAT / f"{name}.schema.json").read_text())
    jsonschema.Draft202012Validator.check_schema(s)
    return jsonschema.Draft202012Validator(s, format_checker=jsonschema.FormatChecker())


GOOD = {"id": "c1", "profile": "armv8m-main/v0", "code": ["1840", "fb90f2f1"], "regs": {"r0": "0x00000001"}}


class CaseTests(unittest.TestCase):
    def test_good_case(self):
        schema("case").validate(GOOD)
        c = case.parse(GOOD)
        self.assertEqual(c.code, [0x1840, 0xFB90, 0xF2F1])
        self.assertEqual(c.regs["r0"], 1)
        self.assertEqual(c.regs["lr"], 0)

    def bad(self, change: dict, message: str, schema_too: bool = True):
        raw = GOOD | change
        with self.assertRaisesRegex(case.CaseError, message):
            case.parse(raw)
        if schema_too:
            self.assertFalse(schema("case").is_valid(raw))

    def test_rejects(self):
        self.bad({"code": ["fb90"]}, "starts a 32-bit encoding", schema_too=False)
        self.bad({"code": ["18401840"]}, "split it", schema_too=False)
        self.bad({"code": []}, "one to four")
        self.bad({"code": ["1840"] * 5}, "one to four")
        self.bad({"code": ["1840", "f1000001", "f1000001", "f1000001", "f1000001"]}, "one to four")
        self.bad({"regs": {"sp": "0x00000000"}}, "regs may name only")
        self.bad({"regs": {"r0": "0x1"}}, "8 lower-case hex digits")
        self.bad({"apsr": "0x00000100"}, "outside", schema_too=False)
        self.bad({"mem": "00" * 257}, "longer than")
        self.bad({"profile": "armv7m/v0"}, "unknown profile")
        self.bad({"surprise": 1}, "unknown fields")

    def test_duplicate_ids(self):
        path = Path(self.id().replace(".", "_") + ".jsonl")
        tmp = ROOT / "tests" / path
        try:
            tmp.write_text(json.dumps(GOOD) + "\n" + json.dumps(GOOD) + "\n")
            with self.assertRaisesRegex(case.CaseError, "appears twice"):
                case.load_cases(tmp)
        finally:
            tmp.unlink(missing_ok=True)

    def test_committed_case_files(self):
        v = schema("case")
        files = sorted(ROOT.glob("**/*.jsonl"))
        files = [f for f in files if not f.name.endswith(".expected.jsonl") and ".venv" not in f.parts]
        for path in files:
            for raw in case.read_jsonl(path):
                v.validate(raw)
            case.load_cases(path)


class ProfileTests(unittest.TestCase):
    def test_profile_matches_stub_header(self):
        header = ROOT / "stub" / "abi.h"
        if not header.exists():
            self.skipTest("no stub yet")
        defines = dict(re.findall(r"#define (\w+) (0x[0-9a-f]+|\d+)", header.read_text()))
        p = profile.load()
        self.assertEqual(int(defines["CODE_SLOT_BASE"], 0), p.code_slot_base)
        self.assertEqual(int(defines["CODE_SLOT_SIZE"], 0), p.code_slot_size)
        self.assertEqual(int(defines["CODE_BASE"], 0), p.code_base)
        self.assertEqual(int(defines["DATA_BASE"], 0), p.data_base)
        self.assertEqual(int(defines["DATA_SIZE"], 0), p.data_size)
        self.assertEqual(int(defines["CASE_SP"], 0), p.sp)
        self.assertEqual(int(defines["MAX_CODE_HALFWORDS"], 0), p.max_code_halfwords)
        self.assertEqual(int(defines["FILL_HALFWORD"], 0), p.fill)
        self.assertEqual(int(defines["END_HALFWORD"], 0), p.end_marker)
        self.assertEqual(int(defines["WATCHDOG_CYCLES"], 0), p.watchdog_cycles)


RESULT = {
    "id": "c1", "target": "qemu", "stop": "end", "exception": 11,
    "regs": {"r0": "0x80000000", "sp": "0x20006000", "pc": "0x20004104"},
    "xpsr": "0x91100000", "mem": "00" * 256,
}


class CompareTests(unittest.TestCase):
    def test_result_schema(self):
        schema("result").validate(RESULT)

    def test_same(self):
        self.assertEqual(compare.differences(RESULT, dict(RESULT)), [])

    def test_sfpa_is_ignored(self):
        self.assertEqual(compare.differences(RESULT, RESULT | {"xpsr": "0x91000000"}), [])

    def test_flags_differ(self):
        self.assertEqual(compare.differences(RESULT, RESULT | {"xpsr": "0x81100000"}), ["xpsr: 0x91000000 != 0x81000000"])

    def test_register_differs_unless_free(self):
        other = RESULT | {"regs": RESULT["regs"] | {"r0": "0x00000000"}}
        self.assertEqual(compare.differences(RESULT, other), ["r0: 0x80000000 != 0x00000000"])
        self.assertEqual(compare.differences(RESULT, other | {"free": ["r0"]}), [])

    def test_fault_addresses_only_when_valid(self):
        a = RESULT | {"stop": "fault", "exception": 5, "fault": {"cfsr": "0x00000200", "hfsr": "0x00000000", "mmfar": "0x00000000", "bfar": "0x00000001"}}
        b = a | {"fault": a["fault"] | {"bfar": "0x00000002"}}
        self.assertEqual(compare.differences(a, b), [])
        a["fault"]["cfsr"] = b["fault"]["cfsr"] = "0x00008200"
        self.assertEqual(compare.differences(a, b), ["bfar: 0x00000001 != 0x00000002"])

    def test_set_aside_stops_compare_only_stop(self):
        self.assertEqual(compare.differences(RESULT | {"stop": "stuck"}, RESULT | {"stop": "stuck", "regs": {}}), [])

    def test_expect(self):
        self.assertEqual(expect.mismatches(RESULT, {"id": "c1", "stop": "end", "regs": {"r0": "0x80000000"}, "xpsr": "0x91000000"}), [])
        self.assertEqual(expect.mismatches(RESULT, {"id": "c1", "regs": {"r1": "0x00000000"}}), ["r1: want 0x00000000, got None"])
        self.assertEqual(expect.mismatches(RESULT, {"id": "c1", "mem_at": {"255": "01"}}), ["mem[255:]: want 01, got 00"])


class RecordTests(unittest.TestCase):
    def test_record_schema(self):
        silicon = {
            "schema": "ws4-record/v0", "run_id": "r1", "started": "2026-12-20T00:00:00Z", "finished": "2026-12-20T00:01:00Z",
            "suite": {"file": "cases.jsonl", "sha256": "0" * 64, "cases": 1},
            "results": {"file": "results.jsonl", "sha256": "1" * 64},
            "target": {"kind": "silicon", "board": "NUCLEO-H563ZI", "part": "STM32H563ZI", "idcode": "0x10076484", "revision": "X", "uid": "0" * 24, "security": "non-secure"},
            "stub": {"platform": "h563", "sha256": "2" * 64, "commit": None},
            "driver": {"name": "embedder-bench", "openocd": "0123abc"},
            "model": {"commit": None},
            "counts": {"end": 1},
        }
        v = schema("record")
        v.validate(silicon)
        self.assertFalse(v.is_valid(silicon | {"target": silicon["target"] | {"uid": "short"}}))


if __name__ == "__main__":
    unittest.main()
