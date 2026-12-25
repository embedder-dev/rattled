"""What counts as equal (format/README.md, "Comparing results")."""

from .case import CORE_REGS

# N Z C V Q, the IT/ICI bits, T and GE. Leaves out SFPA (bit 20), which depends on the security
# state the harness runs in, the stack-alignment bit 9 and the exception number.
XPSR_MASK = 0xFF0FFC00
CFSR_MMARVALID = 1 << 7
CFSR_BFARVALID = 1 << 15


def _word(text: str) -> int:
    return int(text, 16)


def differences(a: dict, b: dict) -> list[str]:
    """The fields where two results for the same case disagree. Empty means they agree."""
    if a["id"] != b["id"]:
        raise ValueError(f"comparing results of different cases: {a['id']} and {b['id']}")
    free = set(a.get("free", [])) | set(b.get("free", []))
    out = []

    def check(name: str, x, y) -> None:
        if name in free or x == y:
            return
        out.append(f"{name}: {x} != {y}")

    check("stop", a["stop"], b["stop"])
    if a["stop"] in ("error", "stuck") or b["stop"] in ("error", "stuck"):
        return out
    check("exception", a.get("exception"), b.get("exception"))
    if a.get("frame", True) and b.get("frame", True):
        ra, rb = a.get("regs", {}), b.get("regs", {})
        for reg in CORE_REGS + ["sp", "pc"]:
            if reg in ra and reg in rb:
                check(reg, ra[reg], rb[reg])
        if "xpsr" in a and "xpsr" in b:
            check("xpsr", f"0x{_word(a['xpsr']) & XPSR_MASK:08x}", f"0x{_word(b['xpsr']) & XPSR_MASK:08x}")
        fa, fb = a.get("fp"), b.get("fp")
        if fa and fb:
            check("fpscr", fa["fpscr"], fb["fpscr"])
            for i, (x, y) in enumerate(zip(fa["s"], fb["s"])):
                check(f"s{i}", x, y)
    if "mem" in a and "mem" in b:
        check("mem", a["mem"], b["mem"])
    if a["stop"] == "fault" and b["stop"] == "fault":
        fa, fb = a["fault"], b["fault"]
        check("cfsr", fa["cfsr"], fb["cfsr"])
        check("hfsr", fa["hfsr"], fb["hfsr"])
        if _word(fa["cfsr"]) & _word(fb["cfsr"]) & CFSR_MMARVALID:
            check("mmfar", fa["mmfar"], fb["mmfar"])
        if _word(fa["cfsr"]) & _word(fb["cfsr"]) & CFSR_BFARVALID:
            check("bfar", fa["bfar"], fb["bfar"])
    return out
