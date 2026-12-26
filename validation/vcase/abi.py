"""The binary case table and result block that the batch stub reads and writes (stub/abi.h)."""

import struct

from .case import CORE_REGS, Case, hex_word

TABLE_MAGIC = 0x31425443
CASE_MAGIC = 0x45534143
RESULT_MAGIC = 0x544C5352
MAX_CODE_HALFWORDS = 8
DATA_SIZE = 256

CASE_FORMAT = "<2I13I3I32I I8H I256s"
OUT_FORMAT = "<3I13I5I32I7I256s"
CASE_SIZE = struct.calcsize(CASE_FORMAT)
OUT_SIZE = struct.calcsize(OUT_FORMAT)
HEADER = "<4I"

STOPS = {1: "end", 2: "escape", 3: "svc", 4: "fault", 5: "timeout"}
STACKING_ERRORS = (1 << 4) | (1 << 5) | (1 << 12) | (1 << 13)


def pack_case(c: Case) -> bytes:
    code = c.code + [0] * (MAX_CODE_HALFWORDS - len(c.code))
    return struct.pack(
        CASE_FORMAT,
        CASE_MAGIC,
        0,
        *[c.regs[f"r{i}"] for i in range(13)],
        c.regs["lr"],
        c.apsr,
        c.fpscr,
        *c.s,
        len(c.code),
        *code,
        len(c.mem),
        c.mem.ljust(DATA_SIZE, b"\0"),
    )


def pack_table(cases: list[Case]) -> bytes:
    return struct.pack(HEADER, TABLE_MAGIC, 0, len(cases), CASE_SIZE) + b"".join(pack_case(c) for c in cases)


class AbiError(ValueError):
    pass


def unpack_results(blob: bytes, cases: list[Case], target: str) -> list[dict]:
    if len(blob) < struct.calcsize(HEADER):
        raise AbiError("the result block is shorter than its header")
    magic, _version, count, size = struct.unpack_from(HEADER, blob)
    if magic != RESULT_MAGIC:
        raise AbiError(f"the result block has magic {magic:#x}; the stub stopped before the end")
    if size != OUT_SIZE:
        raise AbiError(f"the stub's results are {size} bytes each, but this tool expects {OUT_SIZE}")
    if count != len(cases):
        raise AbiError(f"the stub returned {count} results for {len(cases)} cases")
    out = []
    for i, c in enumerate(cases):
        fields = struct.unpack_from(OUT_FORMAT, blob, struct.calcsize(HEADER) + i * OUT_SIZE)
        out.append(decode(fields, c, target))
    return out


def decode(fields: tuple, c: Case, target: str) -> dict:
    magic, stop, exception = fields[0:3]
    r = fields[3:16]
    lr, sp, pc, xpsr, fpscr = fields[16:21]
    s = fields[21:53]
    cfsr, hfsr, mmfar, bfar, frame_valid, _exc_return, fp_from_frame = fields[53:60]
    mem = fields[60]
    if magic != RESULT_MAGIC:
        return {"id": c.id, "target": target, "stop": "error", "error": "the stub did not run this case"}
    result: dict = {"id": c.id, "target": target, "stop": STOPS.get(stop, "error"), "exception": exception}
    regs = {f"r{i}": hex_word(r[i]) for i in range(4, 12)}
    if frame_valid:
        for i in (0, 1, 2, 3, 12):
            regs[f"r{i}"] = hex_word(r[i])
        regs["lr"] = hex_word(lr)
        regs["sp"] = hex_word(sp)
        regs["pc"] = hex_word(pc)
        result["xpsr"] = hex_word(xpsr)
    result["regs"] = {k: regs[k] for k in CORE_REGS + ["sp", "pc"] if k in regs}
    if fp_from_frame:
        result["fp"] = {"fpscr": hex_word(fpscr), "s": [hex_word(v) for v in s]}
    if result["stop"] == "fault":
        result["fault"] = {"cfsr": hex_word(cfsr), "hfsr": hex_word(hfsr), "mmfar": hex_word(mmfar), "bfar": hex_word(bfar)}
    if not frame_valid:
        result["frame"] = False
    result["mem"] = mem.hex()
    return result
