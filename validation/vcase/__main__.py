"""vcase: check case files and compare result files.

    python3 -m vcase check CASES.jsonl...
    python3 -m vcase compare A.jsonl B.jsonl [--limit N]
"""

import argparse
import sys
from pathlib import Path

from .case import CaseError, load_cases, read_jsonl
from .compare import differences


def check(paths: list[Path]) -> int:
    bad = 0
    for path in paths:
        try:
            cases = load_cases(path)
        except CaseError as e:
            print(f"error: {e}", file=sys.stderr)
            bad += 1
            continue
        print(f"{path}: {len(cases)} cases")
    return 1 if bad else 0


def compare(a_path: Path, b_path: Path, limit: int) -> int:
    a = {r["id"]: r for r in read_jsonl(a_path)}
    b = {r["id"]: r for r in read_jsonl(b_path)}
    missing = sorted(set(a) ^ set(b))
    disagree = 0
    for cid in [i for i in a if i in b]:
        diffs = differences(a[cid], b[cid])
        if diffs:
            disagree += 1
            if disagree <= limit:
                print(f"{cid}: " + "; ".join(diffs))
    print(f"{len(set(a) & set(b))} compared, {disagree} disagree, {len(missing)} in only one file")
    return 1 if disagree or missing else 0


def main() -> int:
    ap = argparse.ArgumentParser(prog="vcase", description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("check", help="check case files against the format")
    p.add_argument("paths", type=Path, nargs="+")
    p = sub.add_parser("compare", help="compare two result files case by case")
    p.add_argument("a", type=Path)
    p.add_argument("b", type=Path)
    p.add_argument("--limit", type=int, default=50, help="disagreements to print")
    args = ap.parse_args()
    if args.cmd == "check":
        return check(args.paths)
    return compare(args.a, args.b, args.limit)


if __name__ == "__main__":
    sys.exit(main())
