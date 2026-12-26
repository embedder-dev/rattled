import gzip
import hashlib
import json
import sys
import tempfile
import unittest
from pathlib import Path

import tomllib

HERE = Path(__file__).resolve().parent
EVIDENCE = HERE.parent
REPO = EVIDENCE.parent.parent
sys.path.insert(0, str(EVIDENCE))

import report

SPECS = """-- What the trip means.

from RattleGenerated.Prelude use ℕ

-- The measured current exceeds I_max (strictly).
abbrev pub over : ℕ → ℕ → Type 0
over i_max current = i_max < current

abbrev pub unread : ℕ → ℕ
unread n = n
"""

LIB = """//! The monitor.

#![total]

pub fn step(state: &mut State, sample: Sample) -> Actions
    ensures sr_042 {
        specs.over state.old.i_max sample.current
        → result.pwm_enable ≡ false
    }
    ensures { state.new.i_max ≡ state.old.i_max }
{
    body()
}

pub fn other() -> u8
    ensures sr_043 { result ≡ 0 }
{
    0
}
"""

TRACE = """[SR-042]
group = "provable now"
specs = ["monitor/specs/Lib.antt:over", "monitor/specs/Lib.antt:unread"]
clauses = ["monitor::step sr_042"]
goals = ["returns-clause-sr_042"]
crates = ["//monitor"]

[SR-041]
group = "provable now"
specs = []
clauses = ["#![total] in monitor"]
goals = []
crates = ["//monitor"]

[SR-046]
group = "verified another way"
specs = []
clauses = []
goals = []
crates = []
"""

REQIF = """<?xml version="1.0" encoding="UTF-8"?>
<REQ-IF xmlns="http://www.omg.org/spec/ReqIF/20110401/reqif.xsd" xmlns:xhtml="http://www.w3.org/1999/xhtml">
  <CORE-CONTENT><REQ-IF-CONTENT>
    <SPEC-TYPES><SPEC-OBJECT-TYPE IDENTIFIER="t"><SPEC-ATTRIBUTES>
      <ATTRIBUTE-DEFINITION-STRING IDENTIFIER="id" LONG-NAME="ReqIF.ForeignID"/>
      <ATTRIBUTE-DEFINITION-STRING IDENTIFIER="name" LONG-NAME="ReqIF.Name"/>
      <ATTRIBUTE-DEFINITION-XHTML IDENTIFIER="text" LONG-NAME="ReqIF.Text"/>
    </SPEC-ATTRIBUTES></SPEC-OBJECT-TYPE></SPEC-TYPES>
    <SPEC-OBJECTS>
      {objects}
    </SPEC-OBJECTS>
  </REQ-IF-CONTENT></CORE-CONTENT>
</REQ-IF>
"""

OBJECT = """<SPEC-OBJECT IDENTIFIER="o{key}"><VALUES>
  <ATTRIBUTE-VALUE-STRING THE-VALUE="{key}"><DEFINITION><ATTRIBUTE-DEFINITION-STRING-REF>id</ATTRIBUTE-DEFINITION-STRING-REF></DEFINITION></ATTRIBUTE-VALUE-STRING>
  <ATTRIBUTE-VALUE-STRING THE-VALUE="{title}"><DEFINITION><ATTRIBUTE-DEFINITION-STRING-REF>name</ATTRIBUTE-DEFINITION-STRING-REF></DEFINITION></ATTRIBUTE-VALUE-STRING>
  <ATTRIBUTE-VALUE-XHTML><DEFINITION><ATTRIBUTE-DEFINITION-XHTML-REF>text</ATTRIBUTE-DEFINITION-XHTML-REF></DEFINITION>
    <THE-VALUE><xhtml:div><xhtml:p>{text}</xhtml:p></xhtml:div></THE-VALUE></ATTRIBUTE-VALUE-XHTML>
</VALUES></SPEC-OBJECT>"""

CONFIG = """title = "Test monitor"
showcase = "show"
requirements = "reqs.reqif"
trace = "trace.toml"
board = "NUCLEO-H563ZI"
part = "STM32H563ZI"
revision = "X"
rev_id = "1007"
min_steps = 100
statement = "The logic is proved. The MCU binary is tested, not proved."
trusted = ["AnTT"]
trusted_mcu = ["rustc"]

[bench]
replay = ["records/replay/*.json"]
replay_chip = ["records/chip/*.json"]

[bench.erratum]
records = ["records/bench/run"]
cell = { offset = 24, width = 4, gap = 64 }
caveats = ["No wire"]

[[claim]]
kind = "proved"
text = "The contracts"
evidence = ["proof", "axioms", "opt-outs"]

[[claim]]
kind = "tested"
text = "The MCU binary"
evidence = ["replay"]

[[claim]]
kind = "not claimed"
text = "Timing"
evidence = []

[[moment]]
id = "a"
title = "Delete the check"
script = "demo/no_check.sh"
"""

RECORD = {
    "board": "NUCLEO-H563ZI",
    "part": "STM32H563ZI",
    "revision": "X",
    "rev_id": "1007",
    "uid": "006100283035510430323933",
    "expected_from": "expected-rustc-x86.txt",
    "steps": 100,
    "mismatches": 0,
    "result": "pass",
}


def cell(offset, width, gap, filter, clean, silent=0, flagged=0):
    counts = {"clean": clean, "flagged": flagged, "silent": silent, "lost": 0, "extra": 0, "unexplained": 0}
    return {"offset": offset, "width": width, "gap": gap, "filter": filter, "pairs": 100, "counts": counts}


ERRATUM_CELLS = [cell(0, 0, 64, 0, 100), cell(24, 4, 64, 0, 4, silent=96), cell(24, 4, 64, 16, 100)]


class Fixture:
    def __init__(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        (self.root / ".git").mkdir()
        self.show = self.root / "show"
        self.bundle = self.root / "bundle"
        self.write("show/monitor/specs/Lib.antt", SPECS)
        self.write("show/monitor/src/lib.rt", LIB)
        self.write("show/monitor/BUILD.bazel", 'rattle_library(name = "monitor")\n')
        self.write("show/trace.toml", TRACE)
        objects = "".join(
            OBJECT.format(key=key, title=title, text=text)
            for key, title, text in [
                ("SR-041", "No failure", "Never panics."),
                ("SR-042", "Overcurrent trip", "If I &gt; I_max, PWM off &lt;now&gt;."),
                ("SR-046", "Trip latency", "Within 20 µs."),
            ]
        )
        self.write("show/reqs.reqif", REQIF.format(objects=objects))
        self.write("config.toml", CONFIG)
        self.bundle.mkdir()

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        return path

    def passing_build(self):
        self.write("bundle/proof/build.exit", "0\n")
        self.write("bundle/proof/build.log", "")
        self.write("bundle/proof/axioms/host__host.verdict.axioms", "")
        self.write("bundle/proof/outputs.txt", "bazel-out/k8-fastbuild/bin/host/host\n")

    def build(self):
        return report.build(self.root / "config.toml", self.bundle)

    def erratum_run(self, cells, revision="X", digest=None):
        data = "".join(json.dumps(c) + "\n" for c in cells).encode()
        folder = self.root / "records/bench/run"
        folder.mkdir(parents=True, exist_ok=True)
        (folder / "results.jsonl.gz").write_bytes(gzip.compress(data))
        record = {
            "schema": "ws4-record/v0",
            "target": {"board": "NUCLEO-H563ZI", "part": "STM32H563ZI", "revision": revision},
            "stub": {"platform": "es0565-2.16.1/mux"},
            "results": {"file": "results.jsonl", "sha256": digest or hashlib.sha256(data).hexdigest()},
            "counts": {"clean": 1},
        }
        (folder / "record.json").write_text(json.dumps(record))

    def close(self):
        self.tmp.cleanup()


def row(result, key):
    return next(r for r in result["requirements"] if r["key"] == key)


def claim(result, text):
    return next(c for c in result["claims"] if c["text"] == text)


class ReportTest(unittest.TestCase):
    def setUp(self):
        self.f = Fixture()

    def tearDown(self):
        self.f.close()

    def test_nothing_collected_is_missing_not_passed(self):
        result = self.f.build()
        self.assertEqual(row(result, "SR-042")["state"], report.MISSING)
        self.assertEqual(claim(result, "The contracts")["state"], report.MISSING)
        self.assertEqual(claim(result, "The MCU binary")["state"], report.MISSING)
        self.assertEqual(claim(result, "Timing")["state"], report.NOTE)
        self.assertTrue(any(gap.startswith("replay: missing") for gap in result["gaps"]))

    def test_passing_build_proves_the_traced_requirements(self):
        self.f.passing_build()
        result = self.f.build()
        self.assertEqual(row(result, "SR-042")["state"], report.PROVED)
        self.assertEqual(row(result, "SR-041")["state"], report.PROVED)
        self.assertEqual(row(result, "SR-046")["state"], report.MISSING)
        self.assertEqual(claim(result, "The contracts")["state"], report.PROVED)
        self.assertEqual(result["evidence"]["axioms"]["state"], report.PROVED)

    def test_failing_build_names_the_goal(self):
        self.f.write("bundle/proof/build.exit", "1\n")
        self.f.write("bundle/proof/build.log", "error: returns-clause-sr_042 is not proved\n")
        result = self.f.build()
        self.assertEqual(row(result, "SR-042")["state"], report.FAILED)
        self.assertIn("returns-clause-sr_042", row(result, "SR-042")["why"])
        self.assertIn("returns-clause-sr_042", result["proof_log"])

    def test_clause_and_reading_are_extracted(self):
        result = self.f.build()
        sr042 = row(result, "SR-042")
        clause = sr042["clauses"][0]
        self.assertTrue(clause["found"])
        self.assertTrue(clause["text"].startswith("ensures sr_042 {\n    specs.over"))
        self.assertTrue(clause["text"].endswith("}"))
        self.assertNotIn("sr_043", clause["text"])
        over, unread = sr042["specs"]
        self.assertEqual(over["reading"], "The measured current exceeds I_max (strictly).")
        self.assertIsNone(unread["reading"])
        self.assertIsNotNone(unread["definition"])
        self.assertIn("Overcurrent trip", sr042["title"])
        self.assertIn("I > I_max, PWM off <now>.", sr042["text"])

    def test_a_clause_on_another_function_does_not_count(self):
        self.f.write("show/trace.toml", TRACE.replace("monitor::step sr_042", "monitor::step sr_043"))
        self.f.passing_build()
        result = self.f.build()
        self.assertEqual(row(result, "SR-042")["state"], report.FAILED)
        self.assertIn("monitor::step sr_043", row(result, "SR-042")["why"])

    def test_a_crate_that_is_not_total_fails_sr041(self):
        self.f.write("show/monitor/src/lib.rt", LIB.replace("#![total]\n", ""))
        self.f.passing_build()
        self.assertEqual(row(self.f.build(), "SR-041")["state"], report.FAILED)

    def test_opt_out_fails_the_proof(self):
        self.f.write("show/monitor/BUILD.bazel", 'rattle_library(\n    name = "monitor",\n    proved = False,\n)\n')
        self.f.passing_build()
        result = self.f.build()
        self.assertEqual(result["evidence"]["opt-outs"]["state"], report.FAILED)
        self.assertEqual(row(result, "SR-042")["state"], report.FAILED)
        self.assertEqual(claim(result, "The contracts")["state"], report.FAILED)
        self.assertEqual(result["opt_outs"], ["monitor/BUILD.bazel:3: proved = False"])

    def test_no_axioms_list_when_nothing_declares_axioms(self):
        self.f.passing_build()
        (self.f.root / "bundle/proof/axioms/host__host.verdict.axioms").unlink()
        result = self.f.build()
        self.assertEqual(result["evidence"]["axioms"]["state"], report.PROVED)
        self.assertIn("no host program lists axioms", result["evidence"]["axioms"]["why"])
        (self.f.root / "bundle/proof/outputs.txt").unlink()
        self.assertEqual(self.f.build()["evidence"]["axioms"]["state"], report.MISSING)
        self.f.write("bundle/proof/build.exit", "1\n")
        self.assertEqual(self.f.build()["evidence"]["axioms"]["state"], report.MISSING)

    def test_listing_axioms_is_not_an_opt_out(self):
        self.f.write("show/monitor/BUILD.bazel", 'rattle_library(\n    name = "monitor",\n    axioms = ["Prim.Axiom.lem"],\n)\n')
        self.f.passing_build()
        self.assertEqual(self.f.build()["evidence"]["opt-outs"]["state"], report.PROVED)

    def test_axioms_fail_the_claim(self):
        self.f.passing_build()
        self.f.write("bundle/proof/axioms/host__host.verdict.axioms", "Prim.Axiom.lem : ...\n")
        result = self.f.build()
        self.assertEqual(result["evidence"]["axioms"]["state"], report.FAILED)
        self.assertEqual(claim(result, "The contracts")["state"], report.FAILED)

    def test_replay_record(self):
        self.f.write("bundle/bench/replay/run-record.json", json.dumps(RECORD))
        result = self.f.build()
        self.assertEqual(result["evidence"]["replay"]["state"], report.PASSED)
        self.assertIn("rustc's x86 build", result["evidence"]["replay"]["why"])

    def test_replay_must_match_revision_steps_and_results(self):
        for change in ({"revision": "Z"}, {"steps": 99}, {"mismatches": 2, "result": "fail"}):
            self.f.write("bundle/bench/replay/run-record.json", json.dumps({**RECORD, **change}))
            result = self.f.build()
            self.assertEqual(result["evidence"]["replay"]["state"], report.FAILED, change)

    def test_record_from_another_commit_is_flagged(self):
        self.f.write("bundle/meta.json", json.dumps({"commit": "a" * 40}))
        self.f.write("bundle/bench/replay/run-record.json", json.dumps({**RECORD, "commit": "b" * 40}))
        result = self.f.build()
        self.assertTrue(any("bbbbbbbbbbbb" in gap for gap in result["gaps"]))

    def test_committed_replay_record_counts(self):
        self.f.write("records/replay/2026-12-20.json", json.dumps(RECORD))
        result = self.f.build()
        self.assertEqual(result["evidence"]["replay"]["state"], report.PASSED)
        self.assertIn("records/replay/2026-12-20.json", result["inputs"])

    def test_replay_from_a_work_in_progress_tree_is_flagged(self):
        self.f.write("bundle/meta.json", json.dumps({"commit": "a" * 40}))
        self.f.write("records/replay/2026-12-20.json", json.dumps({**RECORD, "source": "ae6426bdb+wip-c51b"}))
        self.assertTrue(any("ae6426bdb+wip" in gap for gap in self.f.build()["gaps"]))

    def test_replay_corpus_is_compared_with_the_differential(self):
        self.f.write("bundle/differential/x86.json", json.dumps({"steps": 100, "mismatches": 0, "corpus_sha256": "c1"}))
        self.f.write("records/replay/r.json", json.dumps({**RECORD, "corpus_sha256": "c1"}))
        self.assertIn("same corpus", self.f.build()["corpus_note"])
        self.f.write("records/replay/r.json", json.dumps({**RECORD, "corpus_sha256": "c2"}))
        self.assertTrue(any("different corpus" in gap for gap in self.f.build()["gaps"]))

    def test_erratum_reproduces_and_the_filter_removes_it(self):
        self.f.erratum_run(ERRATUM_CELLS)
        result = self.f.build()
        self.assertEqual(result["evidence"]["erratum"]["state"], report.PASSED)
        self.assertIn("96 of 100", result["evidence"]["erratum"]["why"])
        self.assertEqual(result["erratum"]["caveats"], ["No wire"])

    def test_erratum_fails_when_the_filter_leaves_corruption_or_a_control_is_dirty(self):
        for cells in (
            [ERRATUM_CELLS[0], ERRATUM_CELLS[1], cell(24, 4, 64, 16, 99, silent=1)],
            [cell(0, 0, 64, 0, 99, flagged=1), ERRATUM_CELLS[1], ERRATUM_CELLS[2]],
            [ERRATUM_CELLS[0], cell(24, 4, 64, 0, 100), ERRATUM_CELLS[2]],
        ):
            self.f.erratum_run(cells)
            self.assertEqual(self.f.build()["evidence"]["erratum"]["state"], report.FAILED, cells)

    def test_erratum_record_must_match_its_hash_and_revision(self):
        self.f.erratum_run(ERRATUM_CELLS, digest="0" * 64)
        self.assertIn("SHA-256", self.f.build()["evidence"]["erratum"]["why"])
        self.f.erratum_run(ERRATUM_CELLS, revision="Z")
        self.assertEqual(self.f.build()["evidence"]["erratum"]["state"], report.FAILED)

    def test_chip_verdict_and_the_image_on_the_board(self):
        self.assertEqual(self.f.build()["evidence"]["chip-verdict"]["state"], report.MISSING)
        self.f.passing_build()
        self.f.write(
            "bundle/proof/chips/chip__chip.verdict.chip", "stack 988 bytes at most, below 0x2003fff8\ntarget thumbv8m.main-none\n"
        )
        self.f.write("bundle/proof/images.json", json.dumps({"chip/chip.hex": "d1"}))
        self.f.write("records/chip/run.json", json.dumps({**RECORD, "built_by": "rattle", "image_sha256": "d1"}))
        result = self.f.build()
        self.assertEqual(result["evidence"]["chip-verdict"]["state"], report.PROVED)
        self.assertIn("stack 988 bytes", result["evidence"]["chip-verdict"]["why"])
        self.assertNotIn("section 4", result["evidence"]["chip-verdict"]["why"])
        self.assertIn("same code unproved", result["evidence"]["chip-verdict"]["why"])
        self.f.write("bundle/meta.json", json.dumps({"bazel_flags": ["--config=evidence", "--config=proved-image"]}))
        self.assertIn("its own verdict built", self.f.build()["evidence"]["chip-verdict"]["why"])
        self.f.write("bundle/proof/axioms/chip__chip.verdict.axioms", "axiom Prim.Axiom.lem\n")
        result = self.f.build()
        self.assertEqual(result["evidence"]["axioms"]["state"], report.PROVED)
        self.assertEqual(result["evidence"]["chip-verdict"]["state"], report.PROVED)
        self.assertIn("section 4", result["evidence"]["chip-verdict"]["why"])
        self.assertIn("axiom Prim.Axiom.lem", report.markdown(report.section(result)))
        self.assertEqual(result["evidence"]["replay-chip"]["state"], report.PASSED)
        self.assertIn("byte for byte the chip/chip.hex", result["evidence"]["replay-chip"]["why"])
        self.assertIn("chip/chip.hex", report.markdown(report.section(result)))
        self.f.write(
            "records/chip/run.json",
            json.dumps({**RECORD, "built_by": "rattle", "image_sha256": "d1", "physical": {"pa0": "open"}}),
        )
        self.assertIn("| physical.pa0 | open |", report.markdown(report.section(self.f.build())))
        self.f.write("records/chip/run.json", json.dumps({**RECORD, "built_by": "rattle", "image_sha256": "d2"}))
        result = self.f.build()
        self.assertTrue(any("differs" in gap for gap in result["gaps"]))
        self.assertEqual(result["evidence"]["replay-chip"]["state"], report.RECORDED)
        self.assertIn("earlier image", result["evidence"]["replay-chip"]["why"])
        self.f.write("records/chip/z-old.json", json.dumps({**RECORD, "built_by": "rattle", "image_sha256": "d2"}))
        self.f.write("records/chip/run.json", json.dumps({**RECORD, "built_by": "rattle", "image_sha256": "d1"}))
        result = self.f.build()
        self.assertEqual(result["evidence"]["replay-chip"]["state"], report.PASSED)
        self.assertFalse(any("differs" in gap for gap in result["gaps"]))

    def test_latency_counts_only_the_built_image(self):
        self.f.passing_build()
        self.f.write("bundle/proof/images.json", json.dumps({"chip/chip.hex": "d1"}))
        self.f.write("bundle/bench/latency/old.json", json.dumps({"image_sha256": "d0", "result": "fail"}))
        result = self.f.build()
        self.assertEqual(result["evidence"]["latency"]["state"], report.MISSING)
        self.assertIn("other images", result["evidence"]["latency"]["why"])
        self.assertEqual(row(result, "SR-046")["state"], report.MISSING)
        self.assertIn("| image_sha256 | d0 |", report.markdown(report.section(result)))
        self.f.write("bundle/bench/latency/new.json", json.dumps({"image_sha256": "d1", "result": "pass"}))
        result = self.f.build()
        self.assertEqual(result["evidence"]["latency"]["state"], report.PASSED)
        self.assertEqual(row(result, "SR-046")["state"], report.PASSED)

    def test_moments(self):
        self.f.write("bundle/moments/a.exit", "0\n")
        self.f.write("bundle/moments/a.log", "error: returns-clause-sr_042\n")
        self.assertEqual(self.f.build()["evidence"]["moment-a"]["state"], report.SHOWN)
        self.f.write("bundle/moments/a.exit", "1\n")
        self.assertEqual(self.f.build()["evidence"]["moment-a"]["state"], report.FAILED)

    def test_signoffs_name_the_signer_without_the_address(self):
        self.f.write(
            "show/.reqproof/signoffs/SR-042.json",
            json.dumps(
                {"key": "SR-042", "signer": {"name": "A Person", "email": "person@example.com"}, "at": "2026-12-20T00:00:00Z"}
            ),
        )
        result = self.f.build()
        self.assertEqual(row(result, "SR-042")["signoff"]["signer"], "A Person")
        self.assertNotIn("person@example.com", json.dumps(result))

    def test_inputs_are_hashed(self):
        self.f.passing_build()
        result = self.f.build()
        self.assertIn("show/trace.toml", result["inputs"])
        self.assertIn("bundle/proof/build.exit", result["inputs"])
        self.assertEqual(len(result["inputs"]["show/trace.toml"]), 64)

    def test_main_writes_markdown_html_and_json(self):
        self.f.passing_build()
        out = self.f.root / "out"
        with open(self.f.root / "stdout", "w") as sink:
            stdout, sys.stdout = sys.stdout, sink
            try:
                report.main([str(self.f.root / "config.toml"), str(self.f.bundle), "--out", str(out)])
            finally:
                sys.stdout = stdout
        page = (out / "report.html").read_text()
        self.assertIn("I &gt; I_max, PWM off &lt;now&gt;.", page)
        self.assertNotIn("<now>", page)
        self.assertIn('<span class="b proved">proved</span>', page)
        text = (out / "report.md").read_text()
        self.assertTrue(text.startswith("# Evidence report: Test monitor"))
        self.assertLess(text.index("## 1. Claim boundary"), text.index("## 2. Traceability"))
        self.assertEqual(json.loads((out / "report.json").read_text())["title"], "Test monitor")


class ShowcaseConfigTest(unittest.TestCase):
    def test_h5_monitor_config(self):
        config = tomllib.loads((EVIDENCE / "h5-monitor.toml").read_text())
        self.assertTrue(config["trusted"], "trusted must sit above the first [[claim]], or TOML puts it in that claim")
        self.assertTrue(config["trusted_mcu"])
        known = {"proof", "axioms", "opt-outs", "chip-verdict", "signoff", "differential-x86", "replay", "replay-chip"}
        known |= {"erratum", "latency"}
        known |= {f"moment-{m['id']}" for m in config["moment"]}
        for item in config["claim"]:
            self.assertLessEqual(set(item["evidence"]), known, item["text"])
            self.assertIn(item["kind"], ("proved", "tested", "reviewed", "not claimed"))
        self.assertIn("tested against the reference, not proved", config["statement"].replace("\n", " "))

    def test_h5_monitor_bench_records(self):
        with tempfile.TemporaryDirectory() as bundle:
            result = report.build(EVIDENCE / "h5-monitor.toml", Path(bundle))
        self.assertEqual(result["evidence"]["erratum"]["state"], report.PASSED)
        self.assertEqual(result["evidence"]["replay"]["state"], report.PASSED)

    def test_h5_monitor_requirements(self):
        path = REPO / "poc" / "h5-monitor" / "reqs" / "h5-monitor.reqif"
        if not path.exists():
            self.skipTest("no ReqIF file")
        requirements = report.read_requirements(report.Inputs([("", REPO)]), path)
        self.assertEqual([r["key"] for r in requirements], [f"SR-04{n}" for n in range(7)])
        self.assertEqual(requirements[2]["title"], "Overcurrent trip")
        self.assertTrue(requirements[2]["text"].startswith("If the measured current"))


if __name__ == "__main__":
    unittest.main()
