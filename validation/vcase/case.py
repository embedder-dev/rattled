"""Cases and results as JSON objects (format/README.md), with the checks a JSON Schema can't express."""

import json
import re
from dataclasses import dataclass, field
from pathlib import Path

from . import profile as profiles

CORE_REGS = [f"r{i}" for i in range(13)] + ["lr"]
WORD = re.compile(r"^0x[0-9a-f]{8}$")
HALFWORD_32_FIRST = (0b11101, 0b11110, 0b11111)


class CaseError(ValueError):
    pass


def word(text: str, what: str) -> int:
    if not isinstance(text, str) or not WORD.match(text):
        raise CaseError(f"{what} must be a word written as 0x and 8 lower-case hex digits, not {text!r}")
    return int(text, 16)


def hex_word(value: int) -> str:
    return f"0x{value & 0xFFFFFFFF:08x}"


def is_32bit_first(halfword: int) -> bool:
    return (halfword >> 11) in HALFWORD_32_FIRST


def code_halfwords(code: list[str]) -> list[int]:
    """Each entry is one instruction: 4 hex digits (16-bit) or 8 (32-bit, first halfword first)."""
    out = []
    for i, text in enumerate(code):
        if not isinstance(text, str) or not re.fullmatch(r"[0-9a-f]{4}|[0-9a-f]{8}", text):
            raise CaseError(f"code[{i}] must be 4 or 8 lower-case hex digits, not {text!r}")
        first = int(text[:4], 16)
        if len(text) == 4 and is_32bit_first(first):
            raise CaseError(f"code[{i}] {text} starts a 32-bit encoding, so it needs 8 hex digits")
        if len(text) == 8 and not is_32bit_first(first):
            raise CaseError(f"code[{i}] {text} is a 16-bit encoding followed by another, so split it")
        out.append(first)
        if len(text) == 8:
            out.append(int(text[4:], 16))
    return out


@dataclass
class Case:
    id: str
    profile: profiles.Profile
    code: list[int]
    regs: dict[str, int]
    apsr: int
    fpscr: int
    s: list[int]
    mem: bytes
    raw: dict = field(repr=False)


def parse(raw: dict) -> Case:
    if not isinstance(raw, dict):
        raise CaseError("a case is a JSON object")
    known = {"id", "profile", "code", "regs", "apsr", "fp", "mem", "tags", "gen", "note"}
    extra = set(raw) - known
    if extra:
        raise CaseError(f"unknown fields {sorted(extra)}")
    cid = raw.get("id")
    if not isinstance(cid, str) or not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._:-]{0,127}", cid):
        raise CaseError(f"id must be 1 to 128 characters of letters, digits and ._:-, not {cid!r}")
    try:
        prof = profiles.load(raw.get("profile", ""))
    except (FileNotFoundError, KeyError, ValueError) as e:
        raise CaseError(f"{cid}: unknown profile {raw.get('profile')!r}") from e
    code_list = raw.get("code")
    if not isinstance(code_list, list) or not 1 <= len(code_list) <= 4:
        raise CaseError(f"{cid}: code is a list of one to four instructions")
    code = code_halfwords(code_list)
    if len(code) > prof.max_code_halfwords:
        raise CaseError(f"{cid}: code is longer than {prof.max_code_halfwords} halfwords")
    regs_raw = raw.get("regs", {})
    if not isinstance(regs_raw, dict) or set(regs_raw) - set(CORE_REGS):
        raise CaseError(f"{cid}: regs may name only {', '.join(CORE_REGS)}")
    regs = {r: word(regs_raw[r], f"{cid}: regs.{r}") if r in regs_raw else 0 for r in CORE_REGS}
    apsr = word(raw.get("apsr", "0x00000000"), f"{cid}: apsr")
    if apsr & ~prof.apsr_mask:
        raise CaseError(f"{cid}: apsr sets bits outside {hex_word(prof.apsr_mask)} (N Z C V Q and GE)")
    fp = raw.get("fp", {})
    if not isinstance(fp, dict) or set(fp) - {"fpscr", "s"}:
        raise CaseError(f"{cid}: fp has only fpscr and s")
    fpscr = word(fp.get("fpscr", "0x00000000"), f"{cid}: fp.fpscr")
    s_raw = fp.get("s", ["0x00000000"] * 32)
    if not isinstance(s_raw, list) or len(s_raw) != 32:
        raise CaseError(f"{cid}: fp.s lists all 32 single-precision registers")
    s = [word(v, f"{cid}: fp.s[{i}]") for i, v in enumerate(s_raw)]
    mem_text = raw.get("mem", "")
    if not isinstance(mem_text, str) or not re.fullmatch(r"(?:[0-9a-f]{2})*", mem_text):
        raise CaseError(f"{cid}: mem is lower-case hex bytes")
    mem = bytes.fromhex(mem_text)
    if len(mem) > prof.data_size:
        raise CaseError(f"{cid}: mem is longer than the {prof.data_size}-byte data window")
    return Case(cid, prof, code, regs, apsr, fpscr, s, mem, raw)


def read_jsonl(path: Path) -> list[dict]:
    rows = []
    for n, line in enumerate(path.read_text().splitlines(), 1):
        if not line.strip():
            continue
        try:
            rows.append(json.loads(line))
        except json.JSONDecodeError as e:
            raise CaseError(f"{path}:{n}: {e}") from e
    return rows


def load_cases(path: Path) -> list[Case]:
    cases, seen = [], set()
    for n, raw in enumerate(read_jsonl(path), 1):
        try:
            c = parse(raw)
        except CaseError as e:
            raise CaseError(f"{path}:{n}: {e}") from e
        if c.id in seen:
            raise CaseError(f"{path}:{n}: the id {c.id} appears twice")
        seen.add(c.id)
        cases.append(c)
    return cases


def write_jsonl(path: Path, rows: list[dict]) -> None:
    path.write_text("".join(json.dumps(r, separators=(",", ":")) + "\n" for r in rows))
