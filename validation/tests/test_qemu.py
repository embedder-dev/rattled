import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "emu"))
sys.path.insert(0, str(ROOT / "isa"))

import jsonschema  # noqa: E402

import gen_dp  # noqa: E402
from vcase import case, expect  # noqa: E402

REQUIRED = os.environ.get("WS4_REQUIRE_QEMU") == "1"
HAVE = all(shutil.which(t) for t in ("qemu-system-arm", "arm-none-eabi-gcc", "make"))


def validator(name):
    return jsonschema.Draft202012Validator(json.loads((ROOT / "format" / f"{name}.schema.json").read_text()))


def run_qemu(cases_path: Path, out: Path) -> list[dict]:
    subprocess.run([sys.executable, str(ROOT / "emu" / "qemu.py"), str(cases_path), "--out", str(out)], check=True, capture_output=True)
    results = case.read_jsonl(out / "results.jsonl")
    for r in results:
        validator("result").validate(r)
    validator("record").validate(json.loads((out / "record.json").read_text()))
    return results


@unittest.skipUnless(HAVE or REQUIRED, "needs qemu-system-arm and arm-none-eabi-gcc")
class QemuTests(unittest.TestCase):
    def test_selftest(self):
        with tempfile.TemporaryDirectory() as tmp:
            results = {r["id"]: r for r in run_qemu(ROOT / "isa" / "selftest.jsonl", Path(tmp))}
        failures = []
        for e in case.read_jsonl(ROOT / "isa" / "selftest.expected.jsonl"):
            for m in expect.mismatches(results[e["id"]], e):
                failures.append(f"{e['id']}: {m}")
        self.assertEqual(failures, [])

    def test_random_data_processing(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "dp.jsonl"
            case.write_jsonl(path, gen_dp.generate(2000, seed=7, max_instructions=4))
            results = run_qemu(path, Path(tmp) / "out")
        self.assertEqual({r["stop"] for r in results}, {"end"})


class GeneratorTests(unittest.TestCase):
    def test_deterministic_and_valid(self):
        a = gen_dp.generate(500, seed=3, max_instructions=4)
        self.assertEqual(a, gen_dp.generate(500, seed=3, max_instructions=4))
        v = validator("case")
        for raw in a:
            v.validate(raw)
            case.parse(raw)

    @unittest.skipUnless(shutil.which("arm-none-eabi-objdump") or REQUIRED, "needs arm-none-eabi-objdump")
    def test_encodings_are_defined(self):
        blob = bytearray()
        for raw in gen_dp.generate(5000, seed=11, max_instructions=1):
            for h in case.code_halfwords(raw["code"]):
                blob += h.to_bytes(2, "little")
        with tempfile.NamedTemporaryFile(suffix=".bin") as f:
            f.write(blob)
            f.flush()
            out = subprocess.run(
                ["arm-none-eabi-objdump", "-D", "-b", "binary", "-marm", "-Mforce-thumb", "--architecture=armv8-m.main", f.name],
                capture_output=True, text=True, check=True,
            ).stdout
        bad = [line for line in out.splitlines() if any(w in line for w in ("UNPREDICTABLE", "undefined", ".word", ".short"))]
        self.assertEqual(bad[:5], [])


if __name__ == "__main__":
    unittest.main()
