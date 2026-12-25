"""Runs a case file on QEMU's mps2-an505 (Cortex-M33) through the batch stub, the same stub the
board runs. Writes a results file and a run record.

    python3 emu/qemu.py CASES.jsonl --out DIR
"""

import argparse
import shutil
import subprocess
import sys
import tempfile
import uuid
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))

from vcase import abi, record  # noqa: E402
from vcase.case import Case, load_cases, write_jsonl  # noqa: E402

MACHINE = "mps2-an505"
TABLE_ADDR = 0x38000000
MAX_BATCH = 1500


def build_stub() -> Path:
    subprocess.run(["make", "-s", "-C", str(ROOT / "stub"), "PLATFORM=qemu-an505"], check=True)
    return ROOT / "stub" / "build" / "qemu-an505" / "stub.elf"


def qemu_version(qemu: str) -> str:
    out = subprocess.run([qemu, "--version"], capture_output=True, text=True, check=True).stdout
    return out.splitlines()[0].removeprefix("QEMU emulator version ").strip()


class QemuRunner:
    def __init__(self, qemu: str, stub: Path, timeout: float):
        self.qemu = qemu
        self.stub = stub
        self.timeout = timeout

    def run_batch(self, cases: list[Case]) -> list[dict] | None:
        """Results for the batch, or None if QEMU didn't finish in time (a case ran away)."""
        with tempfile.TemporaryDirectory(prefix="ws4-qemu-") as tmp:
            work = Path(tmp)
            (work / "table.bin").write_bytes(abi.pack_table(cases))
            cmd = [
                self.qemu, "-M", MACHINE, "-nographic", "-monitor", "none", "-serial", "none",
                "-semihosting-config", "enable=on,target=native",
                "-kernel", str(self.stub),
                "-device", f"loader,file={work / 'table.bin'},addr={TABLE_ADDR:#x}",
            ]
            try:
                subprocess.run(cmd, cwd=work, capture_output=True, timeout=self.timeout, check=True)
            except subprocess.TimeoutExpired:
                return None
            blob = (work / "results.bin").read_bytes()
        return abi.unpack_results(blob, cases, "qemu")

    def run(self, cases: list[Case]) -> list[dict]:
        out = []
        for i in range(0, len(cases), MAX_BATCH):
            out += self._run_split(cases[i : i + MAX_BATCH])
        return out

    def _run_split(self, cases: list[Case]) -> list[dict]:
        results = self.run_batch(cases)
        if results is not None:
            return results
        if len(cases) == 1:
            return [{"id": cases[0].id, "target": "qemu", "stop": "timeout"}]
        half = len(cases) // 2
        return self._run_split(cases[:half]) + self._run_split(cases[half:])


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cases", type=Path)
    ap.add_argument("--out", type=Path, required=True, help="folder for results.jsonl and record.json")
    ap.add_argument("--qemu", default="qemu-system-arm")
    ap.add_argument("--stub", type=Path, help="a prebuilt stub ELF (default: build it)")
    ap.add_argument("--timeout", type=float, default=20.0, help="seconds per batch")
    args = ap.parse_args()

    qemu = shutil.which(args.qemu)
    if qemu is None:
        print(f"error: {args.qemu} is not installed", file=sys.stderr)
        return 2
    cases = load_cases(args.cases)
    stub = args.stub or build_stub()
    started = record.now()
    results = QemuRunner(qemu, stub, args.timeout).run(cases)
    finished = record.now()

    args.out.mkdir(parents=True, exist_ok=True)
    results_path = args.out / "results.jsonl"
    write_jsonl(results_path, results)
    rec = record.summary(
        run_id=str(uuid.uuid4()),
        started=started,
        finished=finished,
        cases_path=args.cases,
        results_path=results_path,
        results=results,
        target={"kind": "emulator", "name": "qemu", "version": qemu_version(qemu), "machine": MACHINE, "security": "secure"},
        stub={"platform": "qemu-an505", "sha256": record.sha256(stub), "commit": record.repo_commit(ROOT)},
        driver={"name": "validation/emu/qemu.py", "commit": record.repo_commit(ROOT)},
        model_commit=None,
    )
    record.write(args.out / "record.json", rec)
    print(f"{len(results)} cases: " + ", ".join(f"{k} {v}" for k, v in rec["counts"].items()))
    return 0


if __name__ == "__main__":
    sys.exit(main())
