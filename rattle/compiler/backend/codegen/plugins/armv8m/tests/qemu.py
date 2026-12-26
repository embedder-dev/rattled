#!/usr/bin/env python3
"""Runs the Cortex-M plug-in's expansions on QEMU's Cortex-M33 and checks them against the Core
Machine's meaning of each op.

Draws random ops and starting states, writes each op's expansion as assembly (a mirror of
`src/Expand.antt`), assembles them all into one bare-metal image for `mps2-an505`, runs it, and
compares the registers, memory and the path taken with what `Words` says, computed by the core
machine's `tests/words.py`. Then it writes `tests/src/Expansions.antt`: for each case, that the AnTT
`expansion_bytes` gives the bytes that ran, proved by `refl`.

    qemu.py [--seed N] [--count N] [--out FILE] [--keep DIR]

Needs clang and ld.lld (LLVM 14 or later), llvm-objcopy and qemu-system-arm (7.0 or later).
"""
import argparse
import random
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parents[2] / "core" / "machine" / "tests"))
import words as W  # noqa: E402

BITS = 32
M = 1 << BITS
CODE = 0x10000000
SLOTS = CODE + 0x2000
SLOT = 0x100
EXPANSION = 0x40
FALL = 0x70
TARGET = 0xB0
RAM = 0x38000000
WINDOW = 64
OUTS = 0x38100000
OUT = 40
SENTINEL = 0xDEADBEEF
STACK_TOP = 0x38200000
# What each case pushes on entry: r4 to r11 and lr.
SAVED = 36

VIEW = ["r0", "r1", "r2", "r3", "r4", "r5", "fp"]
ARM = {"r0": "r0", "r1": "r1", "r2": "r2", "r3": "r3", "r4": "r4", "r5": "r5", "fp": "r7", "sp": "sp"}
COND = {"eq": "eq", "ne": "ne", "ult": "lo", "ule": "ls", "ugt": "hi", "uge": "hs",
        "slt": "lt", "sle": "le", "sgt": "gt", "sge": "ge"}
OPPOSITE = {"eq": "ne", "ne": "eq", "ult": "hs", "ule": "hi", "ugt": "ls", "uge": "lo",
            "slt": "ge", "sle": "gt", "sgt": "le", "sge": "lt"}
ALU = {"add": "add.w", "sub": "sub.w", "and": "and.w", "or": "orr.w", "xor": "eor.w", "mul": "mul"}
WIDTH = {"bits8": ("b", 1), "bits16": ("h", 2), "bits32": ("", 4)}
EXTEND = {("bits8", False): "uxtb.w", ("bits8", True): "sxtb.w", ("bits16", False): "uxth.w",
          ("bits16", True): "sxth.w"}
SHIFT = {"shl": "lsl.w", "shr": "lsr.w", "sar": "asr.w"}


# ## The expansions, as `src/Expand.antt` writes them

def constant_into(d, n):
    n %= M
    lines = [f"movw {d}, #{n & 0xFFFF}"]
    if n >= 0x10000:
        lines.append(f"movt {d}, #{n >> 16}")
    return lines


def with_offset(b, offset, positive, negative, far):
    offset %= M
    if offset < 4096:
        return [positive(ARM[b], offset)]
    if offset >= M - 255:
        return [negative(ARM[b], M - offset)]
    return constant_into("ip", offset) + far


def expand(op):
    """The assembly for an op, with its targets as labels. None where `expand` gives `none`."""
    kind, *a = op
    sp = lambda *rs: any(r == "sp" for r in rs)
    if kind == "mov":
        d, s = a
        return ["nop.w"] if d == s else [f"mov.w {ARM[d]}, {ARM[s]}"]
    if kind == "constant":
        d, n = a
        return None if sp(d) else constant_into(ARM[d], n)
    if kind == "address":
        d, b, k = a
        if sp(d) and not sp(b):
            return None
        return with_offset(b, k, lambda r, o: f"addw {ARM[d]}, {r}, #{o}", lambda r, o: f"subw {ARM[d]}, {r}, #{o}",
                           [f"add.w {ARM[d]}, {ARM[b]}, ip"])
    if kind in ("load", "store"):
        width, d, b, k = a if kind == "load" else (a[0], a[3], a[1], a[2])
        if width == "bits64" or sp(d):
            return None
        suffix, _ = WIDTH[width]
        m = "ldr" if kind == "load" else "str"
        return with_offset(b, k, lambda r, o: f"{m}{suffix}.w {ARM[d]}, [{r}, #{o}]",
                           lambda r, o: f"{m}{suffix} {ARM[d]}, [{r}, #-{o}]",
                           [f"add.w ip, {ARM[b]}, ip", f"{m}{suffix}.w {ARM[d]}, [ip, #0]"])
    if kind == "extend":
        signed, width, d = a
        if sp(d) or width == "bits64":
            return None
        if width == "bits32":
            return ["nop.w"]
        return [f"{EXTEND[(width, signed)]} {ARM[d]}, {ARM[d]}"]
    if kind == "alu":
        o, d, s = a
        return None if sp(d, s) else [f"{ALU[o]} {ARM[d]}, {ARM[d]}, {ARM[s]}"]
    if kind == "alu_imm":
        o, d, n = a
        return None if sp(d) and o not in ("add", "sub") else constant_into("ip", n) + [f"{ALU[o]} {ARM[d]}, {ARM[d]}, ip"]
    if kind == "alu_pair":
        o, dh, dl, sh, sl = a
        if sp(dh, dl, sh, sl) or dh == dl:
            return None
        low, high = ("adds.w", "adc.w") if o == "add_pair" else ("subs.w", "sbc.w")
        copy = dl == sh
        lines = [f"mov.w ip, {ARM[sh]}"] if copy else []
        return lines + [f"{low} {ARM[dl]}, {ARM[dl]}, {ARM[sl]}",
                        f"{high} {ARM[dh]}, {ARM[dh]}, {'ip' if copy else ARM[sh]}"]
    if kind == "multiply_wide":
        signed, dh, dl, s = a
        if sp(dh, dl, s) or dh == dl:
            return None
        return [f"{'smull' if signed else 'umull'} {ARM[dl]}, {ARM[dh]}, {ARM[dl]}, {ARM[s]}"]
    if kind == "shift":
        o, d, s = a
        return None if sp(d, s) else [f"and.w ip, {ARM[s]}, #31", f"{SHIFT[o]} {ARM[d]}, {ARM[d]}, ip"]
    if kind == "shift_imm":
        o, d, n = a
        if sp(d):
            return None
        return ["nop.w"] if n % 32 == 0 else [f"{SHIFT[o]} {ARM[d]}, {ARM[d]}, #{n % 32}"]
    if kind == "divide":
        o, d, s = a
        if sp(d, s):
            return None
        if o in ("udiv", "sdiv"):
            return [f"{o} {ARM[d]}, {ARM[d]}, {ARM[s]}"]
        div = "udiv" if o == "urem" else "sdiv"
        return [f"{div} ip, {ARM[d]}, {ARM[s]}", f"mls {ARM[d]}, ip, {ARM[s]}, {ARM[d]}"]
    if kind == "count":
        o, d = a
        if sp(d) or o == "popcount":
            return None
        return [f"clz {ARM[d]}, {ARM[d]}"] if o == "clz" else ["rbit ip, " + ARM[d], f"clz {ARM[d]}, ip"]
    if kind == "set":
        c, d, x, y = a
        if sp(d, x, y):
            return None
        return [f"cmp.w {ARM[x]}, {ARM[y]}", f"mov.w {ARM[d]}, #0", f"b{OPPOSITE[c]}.w 1f",
                f"mov.w {ARM[d]}, #1", "1:"]
    if kind == "select":
        c, d, s, x, y = a
        if sp(d, s, x, y):
            return None
        return [f"cmp.w {ARM[x]}, {ARM[y]}", f"b{OPPOSITE[c]}.w 1f", f"mov.w {ARM[d]}, {ARM[s]}", "1:"]
    if kind == "jump":
        return ["b.w {target}"]
    if kind == "branch_if":
        c, x, y, _ = a
        return None if sp(x, y) else [f"cmp.w {ARM[x]}, {ARM[y]}", f"b{COND[c]}.w {{target}}"]
    # A call pushes its link, the address after it with the Thumb bit, and a return pops it.
    push_link = ["sub.w sp, sp, #4", "movw ip, #{link_low}", "movt ip, #{link_high}", "str.w ip, [sp, #0]"]
    if kind == "jump_register":
        return None if sp(a[0]) else [f"orr.w ip, {ARM[a[0]]}, #1", "bx ip"]
    if kind == "call_register":
        return None if sp(a[0]) else push_link + [f"orr.w ip, {ARM[a[0]]}, #1", "bx ip"]
    if kind == "call":
        return push_link + ["b.w {target}"]
    if kind == "return":
        return ["ldr.w ip, [sp, #0]", "add.w sp, sp, #4", "orr.w ip, ip, #1", "bx ip"]
    if kind == "hint":
        return ["yield.w"]
    if kind == "wfi":
        return ["wfi.w"]
    raise ValueError(kind)


# ## What the op means, as `src/Machine.antt` of the core machine says

def view_after(op, v, mem):
    """The view after a plain op, and the memory: `registers_after` and `memory_after`."""
    kind, *a = op
    v = dict(v)
    mem = dict(mem)
    if kind == "mov":
        v[a[0]] = v[a[1]]
    elif kind == "constant":
        v[a[0]] = a[1] % M
    elif kind == "address":
        v[a[0]] = (v[a[1]] + a[2]) % M
    elif kind == "load":
        width, d, b, k = a
        at = (v[b] + k) % M
        v[d] = sum(mem[at + i] << (8 * i) for i in range(WIDTH[width][1]))
    elif kind == "store":
        width, b, k, s = a
        at = (v[b] + k) % M
        for i in range(WIDTH[width][1]):
            mem[at + i] = (v[s] >> (8 * i)) & 0xFF
    elif kind == "extend":
        signed, width, d = a
        v[d] = W.extend(BITS, signed, W.WIDTHS[width], v[d])
    elif kind == "alu":
        v[a[1]] = W.alu(BITS, a[0], v[a[1]], v[a[2]])
    elif kind == "alu_imm":
        v[a[1]] = W.alu(BITS, a[0], v[a[1]], a[2])
    elif kind == "alu_pair":
        o, dh, dl, sh, sl = a
        r = W.alu_pair(BITS, o, v[dh], v[dl], v[sh], v[sl])
        v[dl], v[dh] = r % M, r // M % M
    elif kind == "multiply_wide":
        signed, dh, dl, s = a
        r = W.multiply_wide(BITS, signed, v[dl], v[s])
        v[dl], v[dh] = r % M, r // M % M
    elif kind == "shift":
        v[a[1]] = W.shift(BITS, a[0], v[a[1]], v[a[2]])
    elif kind == "shift_imm":
        v[a[1]] = W.shift(BITS, a[0], v[a[1]], a[2])
    elif kind == "divide":
        v[a[1]] = W.divide(BITS, a[0], v[a[1]], v[a[2]])
    elif kind == "count":
        v[a[1]] = W.count(BITS, a[0], v[a[1]])
    elif kind == "set":
        c, d, x, y = a
        v[d] = 1 if W.compare(BITS, c, v[x], v[y]) else 0
    elif kind == "select":
        c, d, s, x, y = a
        if W.compare(BITS, c, v[x], v[y]):
            v[d] = v[s]
    return v, mem


def taken(op, v):
    """Whether the op goes to its target (1) or to the code after it (0): `counter_after`."""
    kind, *a = op
    if kind in ("jump", "jump_register", "call", "call_register", "return"):
        return 1
    if kind == "branch_if":
        return 1 if W.compare(BITS, a[0], v[a[1]], v[a[2]]) else 0
    return 0


# ## Random cases

def draw(rng, k):
    """An op for slot `k`, and the view it starts from. Bases point into the slot's window."""
    window = RAM + k * WINDOW
    target = SLOTS + k * SLOT + TARGET
    pick = lambda: rng.choice(VIEW)
    edges = [0, 1, 2, 31, 32, 33, M - 1, M - 2, M >> 1, (M >> 1) - 1, 0xFF, 0x80, 0xFFFF, 0x8000]
    word = lambda: rng.choice(edges) if rng.random() < 0.3 else rng.randrange(M)
    v = {r: word() for r in VIEW}
    kind = rng.choice(["mov", "constant", "address", "load", "store", "extend", "alu", "alu_imm", "alu_pair",
                       "multiply_wide", "shift", "shift_imm", "divide", "count", "set", "select", "jump",
                       "branch_if", "jump_register", "call", "call_register", "return", "hint", "wfi"])
    offset = lambda: rng.choice([rng.randrange(4096), M - rng.randrange(1, 256), rng.randrange(M)])
    if kind == "mov":
        op = (kind, pick(), pick())
    elif kind == "constant":
        op = (kind, pick(), rng.choice([rng.randrange(0x10000), word(), word() + M]))
    elif kind == "address":
        op = (kind, pick(), pick(), offset())
    elif kind in ("load", "store"):
        width = rng.choice(list(WIDTH))
        d, b = pick(), pick()
        k_ = offset()
        place = rng.randrange(0, WINDOW - 8)
        v[b] = (window + place - k_) % M
        op = (kind, width, d, b, k_) if kind == "load" else (kind, width, b, k_, d)
    elif kind == "extend":
        op = (kind, rng.random() < 0.5, rng.choice(["bits8", "bits16", "bits32"]), pick())
    elif kind == "alu":
        op = (kind, rng.choice(list(ALU)), pick(), pick())
    elif kind == "alu_imm":
        op = (kind, rng.choice(list(ALU)), pick(), word())
    elif kind == "alu_pair":
        dh, dl = rng.sample(VIEW, 2)
        op = (kind, rng.choice(["add_pair", "sub_pair"]), dh, dl, pick(), pick())
    elif kind == "multiply_wide":
        dh, dl = rng.sample(VIEW, 2)
        op = (kind, rng.random() < 0.5, dh, dl, pick())
    elif kind == "shift":
        op = (kind, rng.choice(list(SHIFT)), pick(), pick())
    elif kind == "shift_imm":
        op = (kind, rng.choice(list(SHIFT)), pick(), rng.randrange(70))
    elif kind == "divide":
        d, s = rng.sample(VIEW, 2)
        o = rng.choice(["udiv", "sdiv", "urem", "srem"])
        while not W.divides(BITS, o, v[d], v[s]):
            v[s] = word()
        op = (kind, o, d, s)
    elif kind == "count":
        op = (kind, rng.choice(["clz", "ctz"]), pick())
    elif kind == "set":
        op = (kind, rng.choice(list(COND)), pick(), pick(), pick())
    elif kind == "select":
        op = (kind, rng.choice(list(COND)), pick(), pick(), pick(), pick())
    elif kind == "jump":
        op = (kind, target)
    elif kind == "branch_if":
        op = (kind, rng.choice(list(COND)), pick(), pick(), target)
        if rng.random() < 0.3:
            v[op[3]] = v[op[2]]
    elif kind in ("jump_register", "call_register"):
        r = pick()
        v[r] = target | rng.randrange(2)
        op = (kind, r)
    elif kind == "call":
        op = (kind, target)
    else:
        op = (kind,)
    return op, v


def window_bytes(rng):
    return [rng.randrange(256) for _ in range(WINDOW)]


# ## The image

def image_source(cases):
    lines = [
        ".syntax unified", ".cpu cortex-m33", ".thumb",
        '.section .vectors, "ax"',
        f".word {STACK_TOP:#x}", ".word reset", ".word fault", ".word fault", ".word fault",
        ".word fault", ".word fault", ".word fault",
        ".global reset", ".thumb_func", "reset:",
        # PendSV pending under PRIMASK: it is never taken, but it wakes every `wfi` at once.
        "cpsid i", "movw r0, #0xED04", "movt r0, #0xE000", "mov.w r1, #0x10000000", "str r1, [r0]",
    ]
    lines += [f"bl case_{k}" for k in range(len(cases))]
    lines += [
        "movs r0, #0", "b finish",
        ".thumb_func", "fault:", "movs r0, #1",
        "finish:",
        # SYS_OPEN("out.bin", "wb"), SYS_WRITE the windows and the outputs, SYS_EXIT.
        "mov r6, r0",
        "adr r1, open_args", "movs r0, #1", "bkpt 0xab", "mov r5, r0",
        "ldr r1, =write_args", "str r5, [r1]", "movs r0, #5", "bkpt 0xab",
        "ldr r1, =write_outs", "str r5, [r1]", "movs r0, #5", "bkpt 0xab",
        "ldr r1, =close_args", "str r5, [r1]", "movs r0, #2", "bkpt 0xab",
        "ldr r1, =exit_args", "str r6, [r1, #4]", "movs r0, #0x20", "bkpt 0xab",
        "1: b 1b",
        ".align 2",
        "open_args: .word name, 5, 7",
        "name: .asciz \"out.bin\"",
        ".align 2",
        ".ltorg",
    ]
    for k, case in enumerate(cases):
        slot = SLOTS + k * SLOT
        out = OUTS + k * OUT
        link = (slot + EXPANSION + case["size"]) | 1
        body = [ln.replace("{target}", f"target_{k}").replace("{link_low}", str(link & 0xFFFF))
                .replace("{link_high}", str(link >> 16)) for ln in case["asm"]]
        lines += [
            f".org {slot - CODE:#x}", ".thumb_func", f"case_{k}:",
            "push.w {r4-r11, lr}",
            f"movw ip, #{(RAM + 0x10000 + k * 32) & 0xFFFF}", f"movt ip, #{(RAM + 0x10000 + k * 32) >> 16}",
            "ldm.w ip, {r0-r5, r7}",
        ]
        if case["op"][0] == "return":
            lines += [f"movw ip, #{(slot + TARGET + 1) & 0xFFFF}", f"movt ip, #{(slot + TARGET + 1) >> 16}",
                      "str ip, [sp, #-4]!"]
        lines += [
            f"b.w expand_{k}",
            f".org {slot + EXPANSION - CODE:#x}", f"expand_{k}:", *body,
            f"next_{k}:", f"b.w fall_{k}",
        ]
        for label, offset, path in ((f"fall_{k}", FALL, 0), (f"target_{k}", TARGET, 1)):
            lines += [
                f".org {slot + offset - CODE:#x}", ".thumb_func", f"{label}:",
                f"movw ip, #{out & 0xFFFF}", f"movt ip, #{out >> 16}",
                "stm.w ip, {r0-r5, r7}", "str.w sp, [ip, #28]",
                f"mov.w r0, #{path}", "str.w r0, [ip, #32]",
                "ldr.w r0, [sp]", "str.w r0, [ip, #36]",
                # Back to the stack that the case started with, if the op moved it.
                f"movw ip, #{STACK_TOP - SAVED & 0xFFFF}", f"movt ip, #{STACK_TOP - SAVED >> 16}", "mov sp, ip",
                "pop.w {r4-r11, pc}",
            ]
    lines += ['.section .windows, "aw"']
    for case in cases:
        lines.append(".byte " + ", ".join(str(b) for b in case["window"]))
    lines += ['.section .inputs, "aw"']
    for case in cases:
        lines.append(".word " + ", ".join(str(case["view"][r]) for r in VIEW) + ", 0")
    lines += ['.section .outs, "aw"']
    for _ in cases:
        lines.append(".word " + ", ".join([str(SENTINEL)] * (OUT // 4)))
    lines += [".data", ".align 2",
              f"write_args: .word 0, {RAM:#x}, {WINDOW * len(cases)}",
              f"write_outs: .word 0, {OUTS:#x}, {OUT * len(cases)}",
              "close_args: .word 0", "exit_args: .word 0x20026, 0"]
    return "\n".join(lines) + "\n"


LINKER = f"""
ENTRY(reset)
SECTIONS
{{
  .text {CODE:#x} : {{ KEEP(*(.vectors)) *(.text*) }}
  .windows {RAM:#x} : {{ *(.windows) }}
  .inputs {RAM + 0x10000:#x} : {{ *(.inputs) }}
  .data {RAM + 0x20000:#x} : {{ *(.data*) }}
  .outs {OUTS:#x} : {{ *(.outs) }}
}}
"""


def build_and_run(cases, work, qemu):
    (work / "image.s").write_text(image_source(cases))
    (work / "image.ld").write_text(LINKER)
    subprocess.run(["clang", "--target=thumbv8m.main-none-eabi", "-mcpu=cortex-m33", "-c", "image.s", "-o", "image.o"],
                   cwd=work, check=True)
    subprocess.run(["ld.lld", "-T", "image.ld", "image.o", "-o", "image.elf"], cwd=work, check=True)
    subprocess.run(["llvm-objcopy", "-O", "binary", "--only-section=.text", "image.elf", "text.bin"], cwd=work,
                   check=True)
    run = subprocess.run([qemu, "-M", "mps2-an505", "-nographic", "-monitor", "none", "-serial", "none",
                          "-semihosting-config", "enable=on,target=native", "-kernel", "image.elf"],
                         cwd=work, capture_output=True, timeout=120)
    blob = (work / "out.bin").read_bytes()
    text = (work / "text.bin").read_bytes()
    return run.returncode, blob, text


def check(cases, blob, text):
    failures = []
    windows = blob[: WINDOW * len(cases)]
    outs = blob[WINDOW * len(cases):]
    for k, case in enumerate(cases):
        slot = SLOTS + k * SLOT
        got = struct.unpack_from("<10I", outs, k * OUT)
        if got[8] == SENTINEL:
            failures.append((k, "did not finish: it faulted or ran away"))
            break
        view = dict(zip(VIEW, got[:7]))
        window = RAM + k * WINDOW
        mem = {window + i: b for i, b in enumerate(case["window"])}
        want_view, want_mem = view_after(case["op"], case["view"], mem)
        want_path = taken(case["op"], case["view"])
        expansion = text[slot + EXPANSION - CODE: slot + EXPANSION - CODE + case["size"]]
        case["bytes"] = list(expansion)
        sp_before = STACK_TOP - SAVED - (4 if case["op"][0] == "return" else 0)
        want_sp = {"call": sp_before - 4, "call_register": sp_before - 4, "return": sp_before + 4}
        if got[7] != want_sp.get(case["op"][0], sp_before):
            failures.append((k, f"sp is {got[7]:#x}, want {want_sp.get(case['op'][0], sp_before):#x}"))
        if case["op"][0] in ("call", "call_register"):
            if got[9] != (slot + EXPANSION + case["size"]) | 1:
                failures.append((k, f"the word at sp is {got[9]:#x}, not the link"))
        bad = [r for r in VIEW if view[r] != want_view[r]]
        got_mem = list(windows[k * WINDOW:(k + 1) * WINDOW])
        want_window = [want_mem[window + i] for i in range(WINDOW)]
        if bad:
            failures.append((k, "registers " + ", ".join(f"{r}: {view[r]:#x}, want {want_view[r]:#x}" for r in bad)))
        if got_mem != want_window:
            failures.append((k, "memory differs"))
        if got[8] != want_path:
            failures.append((k, f"went to {'target' if got[8] else 'next'}, want {'target' if want_path else 'next'}"))
    return failures


# ## The AnTT cases

def antt_op(op):
    kind, *a = op
    def arg(x):
        if isinstance(x, bool):
            return "true" if x else "false"
        return str(x)
    return "(" + " ".join([kind] + [arg(x) for x in a]) + ")" if a else kind


UNFOLD = (
    "unfolding expansion_bytes concat_bytes append_bytes expand reg is_sp same T_number when "
    "constant_into thumb_width with_offset append alu_inst condition opposite distance far_offset "
    "near_offset branch_to then_one kind with_carry pair_insts map_b push_link encode bytes_of entry_of values pack "
    "reg_number dp_code shift_code cond_code width_code dp_reg_entry dp_imm_entry plain_entry "
    "register_entry multiply_entry memory_entry branch_entry push_pop_entry bx_entry dp_reg_format "
    "dp_imm_format plain_format register_format multiply_format memory_format branch_format "
    "push_pop_format bx_format"
)


def render(cases, seed, count):
    lines = [
        "-- Generated by tests/qemu.py from the bytes that ran on QEMU's Cortex-M33 and did what the op",
        f"-- says. Do not edit: run `tests/qemu.py --seed {seed} --count {count} --out tests/src/Expansions.antt`.",
        "",
        "from RattleArmv8m.Expand use",
        "    T_number, alu_inst, append, append_bytes, branch_to, concat_bytes, condition, constant_into,",
        "    distance, expand, expansion_bytes, far_offset, is_sp, kind, map_b, near_offset, opposite,",
        "    pair_insts, push_link, reg, same, then_one, thumb_width, when, with_carry, with_offset",
        *wrapped("from RattleCoreMachine.Ops use", ops_used(cases)),
        "from RattleThumb.Encode use",
        "    branch_entry, branch_format, bx_entry, bx_format, bytes_of, cond_code, dp_code, dp_imm_entry,",
        "    dp_imm_format, dp_reg_entry, dp_reg_format, encode, entry_of, memory_entry, memory_format,",
        "    multiply_entry, multiply_format, plain_entry, plain_format, push_pop_entry, push_pop_format,",
        "    reg_number, register_entry, register_format, shift_code, values, width_code",
        "from RattleThumb.Format use pack",
        "from std.Bool use false, true",
        "from std.List use [], ◌∷◌",
        "from std.Option use some",
        "from std.Path use refl, ◌≡◌",
    ]
    for k, case in enumerate(cases):
        at = SLOTS + k * SLOT + EXPANSION
        lines += [
            "",
            "-- " + "; ".join(ln for ln in case["asm"] if ln != "1:").replace("{target}", f"{SLOTS + k * SLOT + TARGET:#x}"),
            f"expands_{k} : expansion_bytes {at} {antt_op(case['op'])} ≡ some [ {', '.join(map(str, case['bytes']))} ]",
            UNFOLD,
            f"expands_{k} = refl",
        ]
    return "\n".join(lines) + "\n"


def ops_used(cases):
    """The names of the Core Machine's constructors that the cases write."""
    words = set()
    for case in cases:
        words.update(antt_op(case["op"]).replace("(", " ").replace(")", " ").split())
    return sorted(w for w in words if not w.isdigit() and w not in ("true", "false"))


def wrapped(head, names, width=100):
    lines, line = [head], "   "
    for i, name in enumerate(names):
        piece = " " + name + ("," if i + 1 < len(names) else "")
        if len(line) + len(piece) > width:
            lines.append(line)
            line = "   "
        line += piece
    return lines + [line]


def size_of(asm):
    return sum(0 if ln == "1:" else 2 if ln.split()[0] in ("bx", "blx") else 4 for ln in asm)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int, default=200)
    parser.add_argument("--out")
    parser.add_argument("--keep")
    parser.add_argument("--qemu", default="qemu-system-arm")
    args = parser.parse_args()
    if not 0 < args.count <= 1000:
        parser.error("--count is from 1 to 1000: the image has room for that many")
    rng = random.Random(args.seed)
    cases = []
    while len(cases) < args.count:
        op, view = draw(rng, len(cases))
        asm = expand(op)
        if asm is None:
            continue
        cases.append({"op": op, "view": view, "asm": asm, "size": size_of(asm), "window": window_bytes(rng)})
    work = Path(args.keep) if args.keep else Path(tempfile.mkdtemp(prefix="cm-qemu-"))
    work.mkdir(parents=True, exist_ok=True)
    try:
        code, blob, text = build_and_run(cases, work, args.qemu)
        failures = check(cases, blob, text)
    finally:
        if not args.keep:
            shutil.rmtree(work)
    for k, why in failures:
        print(f"case {k}: {cases[k]['op']}: {why}\n  {'; '.join(cases[k]['asm'])}")
    if failures or code != 0:
        print(f"{len(failures)} of {len(cases)} cases failed (QEMU exit {code})")
        return 1
    print(f"{len(cases)} cases ran on QEMU and did what the op says")
    if args.out:
        Path(args.out).write_text(render(cases, args.seed, args.count))
    return 0


if __name__ == "__main__":
    sys.exit(main())
