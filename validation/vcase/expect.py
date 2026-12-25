"""Partial expected results, as in isa/selftest.expected.jsonl. Each row names only the fields it
checks: stop, exception, a subset of regs, xpsr (compared under compare.XPSR_MASK), fp.fpscr,
fp.s by index, fault fields, and mem_at (hex bytes at decimal offsets into the data window)."""

from .compare import XPSR_MASK


def mismatches(result: dict, expected: dict) -> list[str]:
    out = []

    def check(name, want, got):
        if want != got:
            out.append(f"{name}: want {want}, got {got}")

    for key in ("stop", "exception"):
        if key in expected:
            check(key, expected[key], result.get(key))
    for reg, want in expected.get("regs", {}).items():
        check(reg, want, result.get("regs", {}).get(reg))
    if "xpsr" in expected:
        got = result.get("xpsr")
        got = None if got is None else f"0x{int(got, 16) & XPSR_MASK:08x}"
        check("xpsr", f"0x{int(expected['xpsr'], 16) & XPSR_MASK:08x}", got)
    fp, got_fp = expected.get("fp", {}), result.get("fp") or {}
    if "fpscr" in fp:
        check("fpscr", fp["fpscr"], got_fp.get("fpscr"))
    for index, want in fp.get("s", {}).items():
        s = got_fp.get("s")
        check(f"s{index}", want, s[int(index)] if s else None)
    for key, want in expected.get("fault", {}).items():
        check(key, want, result.get("fault", {}).get(key))
    mem = result.get("mem", "")
    for offset, want in expected.get("mem_at", {}).items():
        start = 2 * int(offset)
        check(f"mem[{offset}:]", want, mem[start : start + len(want)])
    return out
