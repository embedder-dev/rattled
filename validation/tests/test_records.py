import gzip
import hashlib
import json
import unittest
from pathlib import Path

import jsonschema

ROOT = Path(__file__).resolve().parent.parent
RECORDS = ROOT / "records"


def sha256_of(path: Path) -> str:
    data = gzip.decompress(path.read_bytes()) if path.suffix == ".gz" else path.read_bytes()
    return hashlib.sha256(data).hexdigest()


class RecordTests(unittest.TestCase):
    def test_every_record(self):
        schema = json.loads((ROOT / "format" / "record.schema.json").read_text())
        validator = jsonschema.Draft202012Validator(schema)
        suites = {}
        for path in RECORDS.glob("*/*/cases.jsonl.gz"):
            suites[sha256_of(path)] = path
        for record_path in sorted(RECORDS.glob("*/*/record.json")):
            with self.subTest(record=str(record_path.relative_to(RECORDS))):
                record = json.loads(record_path.read_text())
                validator.validate(record)
                folder = record_path.parent
                self.assertEqual(sha256_of(folder / "results.jsonl.gz"), record["results"]["sha256"])
                self.assertIn(record["suite"]["sha256"], suites, "no folder holds this run's suite")
                results = gzip.decompress((folder / "results.jsonl.gz").read_bytes()).decode().splitlines()
                self.assertEqual(len(results), record["suite"]["cases"])
                self.assertTrue(folder.name.endswith(record["run_id"][:8]))


if __name__ == "__main__":
    unittest.main()
