"""Run records (format/README.md, record schema v0): one summary per run beside its results file."""

import hashlib
import json
import subprocess
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path

SCHEMA = "ws4-record/v0"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def now() -> str:
    return datetime.now(timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")


def repo_commit(path: Path) -> str | None:
    try:
        out = subprocess.run(["git", "-C", str(path), "rev-parse", "HEAD"], capture_output=True, text=True, check=True)
    except (OSError, subprocess.CalledProcessError):
        return None
    return out.stdout.strip()


def summary(
    *,
    run_id: str,
    started: str,
    finished: str,
    cases_path: Path,
    results_path: Path,
    results: list[dict],
    target: dict,
    stub: dict,
    driver: dict,
    model_commit: str | None,
) -> dict:
    return {
        "schema": SCHEMA,
        "run_id": run_id,
        "started": started,
        "finished": finished,
        "suite": {"file": cases_path.name, "sha256": sha256(cases_path), "cases": len(results)},
        "results": {"file": results_path.name, "sha256": sha256(results_path)},
        "target": target,
        "stub": stub,
        "driver": driver,
        "model": {"commit": model_commit},
        "counts": dict(sorted(Counter(r["stop"] for r in results).items())),
    }


def write(path: Path, record: dict) -> None:
    path.write_text(json.dumps(record, indent=2) + "\n")
