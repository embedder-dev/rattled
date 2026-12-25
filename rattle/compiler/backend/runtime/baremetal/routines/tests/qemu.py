#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Runs the bare-metal routines on QEMU's Cortex-M33 and checks what they leave: `mask_interrupts`
and `restore_interrupts` against `Masked` and `Restored` in `src/Interrupts.antt`, and
`device_read` and `device_write` against what `src/Device.antt` says they do.

The image holds one copy of each routine, written as `src/Interrupts.antt` and `src/Device.antt`
say. Each case sets PRIMASK, puts a frame on the stack (a guard word, the link, four words for the
routine's arguments and answer, a guard word) at a random place, fills r0 to r11 and lr with random
words, and jumps to the routine. A device routine's address is in a case's own eight bytes of RAM,
which stand in for a device's registers: QEMU's SRAM answers a load or store as a register would.
Where the routine returns to, the case writes down the registers, sp, PRIMASK, the frame and those
eight bytes. The script checks that the routine came back to the link with sp a word up, r0 to r11
and lr as they were, PRIMASK, the frame and the eight bytes as expected, and the guards untouched.

Then it writes `tests/src/Bytes.antt`: that `bytes_of thumb` of each routine's instructions is
exactly the bytes that ran, proved by `refl`.

    tests/qemu.py [--seed N] [--count N] [--out FILE] [--keep DIR]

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

sys.dont_write_bytecode = True

M = 1 << 32
CODE = 0x10000000
MASK = CODE + 0x3000
RESTORE = CODE + 0x3100
READ = CODE + 0x3200
WRITE = CODE + 0x3300
CASES = CODE + 0x4000
RAM = 0x38000000
INPUTS = RAM + 0x10000
# r0 to r11 and lr, PRIMASK, the frame but for the link, and the eight bytes
IN = 4 * (13 + 1 + 6 + 2)
AREAS = RAM + 0x60000
OUTS = 0x38100000
# r0 to r11 and lr, sp, PRIMASK, the frame and the eight bytes
OUT = 4 * (13 + 1 + 1 + 7 + 2)
SENTINEL = 0xDEADBEEF
STACK_TOP = 0x38200000
# What each case pushes on entry: r4 to r11 and lr.
SAVED = 36
REGS = [f"r{i}" for i in range(12)] + ["lr"]

# ## The routines, as `src/Return.antt` and `src/Interrupts.antt` write them

RETURN = ["ldr.w ip, [sp]", "add.w sp, sp, #4", "orr.w ip, ip, #1", "bx ip"]
ROUTINES = {
    "mask": (MASK, ["mrs ip, primask", "str.w ip, [sp, #4]", "cpsid i"] + RETURN),
    "restore": (RESTORE, ["ldr.w ip, [sp, #4]", "msr primask, ip", "movw ip, #0", "str.w ip, [sp, #8]"] + RETURN),
    "read": (READ, [
        "ldr.w ip, [sp, #8]", "cmp.w ip, #1", "beq.w 1f", "cmp.w ip, #2", "beq.w 2f",
        "ldr.w ip, [sp, #4]", "ldr.w ip, [ip]", "b.w 3f",
        "1:", "ldr.w ip, [sp, #4]", "ldrb.w ip, [ip]", "b.w 3f",
        "2:", "ldr.w ip, [sp, #4]", "ldrh.w ip, [ip]",
        "3:", "str.w ip, [sp, #12]"] + RETURN),
    "write": (WRITE, [
        "str.w r0, [sp, #16]", "ldr.w r0, [sp, #12]", "ldr.w ip, [sp, #8]",
        "cmp.w ip, #1", "beq.w 1f", "cmp.w ip, #2", "beq.w 2f",
        "ldr.w ip, [sp, #4]", "str.w r0, [ip]", "b.w 3f",
        "1:", "ldr.w ip, [sp, #4]", "strb.w r0, [ip]", "b.w 3f",
        "2:", "ldr.w ip, [sp, #4]", "strh.w r0, [ip]",
        "3:", "ldr.w r0, [sp, #16]", "movw ip, #0", "str.w ip, [sp, #16]"] + RETURN),
}
SIZES = [1, 2, 4]


def size_of(asm):
    return sum(0 if ln.endswith(":") else 2 if ln.split()[0] in ("bx", "cpsid") else 4 for ln in asm)


# ## What the AnTT says they leave

def expected(case, k):
    """PRIMASK after, the frame after (guard, link, sp + 4 to sp + 16, guard), and the eight bytes after."""
    frame = list(case["frame"])
    area = bytearray(case["area"])
    routine = case["routine"]
    if routine == "mask":
        frame[2] = case["primask"]
        return 1, frame, bytes(area)
    if routine == "restore":
        frame[3] = 0
        return case["frame"][2] % 2, frame, bytes(area)
    offset = frame[2] - area_of(k)
    size = frame[3]
    if routine == "read":
        frame[4] = int.from_bytes(area[offset:offset + size], "little")
    else:
        area[offset:offset + size] = (frame[4] % (1 << 8 * size)).to_bytes(size, "little")
        frame[5] = 0
    return case["primask"], frame, bytes(area)


def area_of(k):
    return AREAS + 8 * k


def draw(rng, k):
    routine = rng.choice(list(ROUTINES))
    word = lambda: rng.choice([0, 1, 2, 3, M - 1, M - 2, rng.randrange(M)])
    # guard, link (filled in by the case), the four words, guard
    frame = [rng.randrange(M), 0, word(), word(), word(), word(), rng.randrange(M)]
    if routine in ("read", "write"):
        size = rng.choice(SIZES)
        frame[2] = area_of(k) + size * rng.randrange(8 // size)
        frame[3] = size
        if routine == "write":
            frame[4] = rng.randrange(1 << 8 * size)
    return {
        "routine": routine,
        "regs": [rng.randrange(M) for _ in REGS],
        "primask": rng.randrange(2),
        "frame": frame,
        "area": bytes(rng.randrange(256) for _ in range(8)),
        "depth": 4 * rng.randrange(64),
    }


# ## The image

def base_of(case):
    return STACK_TOP - SAVED - 40 - case["depth"]


def image_source(cases):
    lines = [
        ".syntax unified", ".cpu cortex-m33", ".thumb",
        '.section .vectors, "ax"',
        f".word {STACK_TOP:#x}", ".word reset", ".word fault", ".word fault", ".word fault",
        ".word fault", ".word fault", ".word fault",
        ".global reset", ".thumb_func", "reset:",
    ]
    lines += [f"bl case_{k}" for k in range(len(cases))]
    lines += [
        "movs r0, #0", "b finish",
        ".thumb_func", "fault:", "movs r0, #1",
        "finish:",
        "mov r6, r0",
        "adr r1, open_args", "movs r0, #1", "bkpt 0xab", "mov r5, r0",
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
    for name, (at, asm) in ROUTINES.items():
        lines += [f".org {at - CODE:#x}", f"{name}:", *asm]
    lines += [f".org {CASES - CODE:#x}"]
    for k, case in enumerate(cases):
        inputs = INPUTS + k * IN
        out = OUTS + k * OUT
        base = base_of(case)
        lines += [
            ".align 2", ".thumb_func", f"case_{k}:",
            "push.w {r4-r11, lr}",
            f"movw ip, #{inputs & 0xFFFF}", f"movt ip, #{inputs >> 16}",
            "ldr.w r0, [ip, #52]", "msr primask, r0",
            f"movw r1, #{base & 0xFFFF}", f"movt r1, #{base >> 16}",
            "ldr.w r0, [ip, #56]", "str r0, [r1, #-4]",
            f"movw r0, #:lower16:back_{k}", f"movt r0, #:upper16:back_{k}", "str.w r0, [r1]",
            "ldr.w r0, [ip, #60]", "str.w r0, [r1, #4]",
            "ldr.w r0, [ip, #64]", "str.w r0, [r1, #8]",
            "ldr.w r0, [ip, #68]", "str.w r0, [r1, #12]",
            "ldr.w r0, [ip, #72]", "str.w r0, [r1, #16]",
            "ldr.w r0, [ip, #76]", "str.w r0, [r1, #20]",
            f"movw r2, #{area_of(k) & 0xFFFF}", f"movt r2, #{area_of(k) >> 16}",
            "ldr.w r0, [ip, #80]", "str.w r0, [r2]",
            "ldr.w r0, [ip, #84]", "str.w r0, [r2, #4]",
            "mov sp, r1",
            "ldm.w ip, {r0-r11, lr}",
            f"b.w {case['routine']}",
            ".thumb_func", f"back_{k}:",
            f"movw ip, #{out & 0xFFFF}", f"movt ip, #{out >> 16}",
            "stm.w ip, {r0-r11, lr}", "str.w sp, [ip, #52]",
            "mrs r0, primask", "str.w r0, [ip, #56]",
            f"movw r1, #{base & 0xFFFF}", f"movt r1, #{base >> 16}",
            "ldr r0, [r1, #-4]", "str.w r0, [ip, #60]",
            "ldr.w r0, [r1]", "str.w r0, [ip, #64]",
            "ldr.w r0, [r1, #4]", "str.w r0, [ip, #68]",
            "ldr.w r0, [r1, #8]", "str.w r0, [ip, #72]",
            "ldr.w r0, [r1, #12]", "str.w r0, [ip, #76]",
            "ldr.w r0, [r1, #16]", "str.w r0, [ip, #80]",
            "ldr.w r0, [r1, #20]", "str.w r0, [ip, #84]",
            f"movw r2, #{area_of(k) & 0xFFFF}", f"movt r2, #{area_of(k) >> 16}",
            "ldr.w r0, [r2]", "str.w r0, [ip, #88]",
            "ldr.w r0, [r2, #4]", "str.w r0, [ip, #92]",
            f"movw ip, #{STACK_TOP - SAVED & 0xFFFF}", f"movt ip, #{STACK_TOP - SAVED >> 16}", "mov sp, ip",
            "pop.w {r4-r11, pc}",
        ]
    lines += ['.section .inputs, "aw"']
    for case in cases:
        f = case["frame"]
        area = list(struct.unpack("<2I", case["area"]))
        lines.append(".word " + ", ".join(str(w) for w in case["regs"] + [case["primask"], f[0], *f[2:]] + area))
    lines += ['.section .outs, "aw"']
    for _ in cases:
        lines.append(".word " + ", ".join([str(SENTINEL)] * (OUT // 4)))
    lines += [".data", ".align 2",
              f"write_outs: .word 0, {OUTS:#x}, {OUT * len(cases)}",
              "close_args: .word 0", "exit_args: .word 0x20026, 0"]
    return "\n".join(lines) + "\n"


LINKER = f"""
ENTRY(reset)
SECTIONS
{{
  .text {CODE:#x} : {{ KEEP(*(.vectors)) *(.text*) }}
  .inputs {INPUTS:#x} : {{ *(.inputs) }}
  .data {RAM + 0x80000:#x} : {{ *(.data*) }}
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
    symbols = subprocess.run(["llvm-nm", "image.elf"], cwd=work, check=True, capture_output=True, text=True).stdout
    backs = {}
    for line in symbols.splitlines():
        value, _, name = line.split()
        if name.startswith("back_"):
            backs[int(name[5:])] = int(value, 16)
    run = subprocess.run([qemu, "-M", "mps2-an505", "-nographic", "-monitor", "none", "-serial", "none",
                          "-semihosting-config", "enable=on,target=native", "-kernel", "image.elf"],
                         cwd=work, capture_output=True, timeout=120)
    blob = (work / "out.bin").read_bytes()
    text = (work / "text.bin").read_bytes()
    return run.returncode, blob, text, backs


def check(cases, blob, backs):
    failures = []
    for k, case in enumerate(cases):
        got = struct.unpack_from(f"<{OUT // 4}I", blob, k * OUT)
        if got[-1] == SENTINEL and got[0] == SENTINEL:
            failures.append((k, "did not come back: it faulted or ran away"))
            break
        base = base_of(case)
        link = backs[k] | 1
        case["frame"][1] = link
        want_mask, want_frame, want_area = expected(case, k)
        bad = [f"{r}: {g:#x}, want {w:#x}" for r, g, w in zip(REGS, got[:13], case["regs"]) if g != w]
        if bad:
            failures.append((k, "registers " + ", ".join(bad)))
        if got[13] != base + 4:
            failures.append((k, f"sp is {got[13]:#x}, want {base + 4:#x}"))
        if got[14] != want_mask:
            failures.append((k, f"PRIMASK is {got[14]}, want {want_mask}"))
        if list(got[15:22]) != want_frame:
            failures.append((k, f"frame is {[hex(w) for w in got[15:22]]}, want {[hex(w) for w in want_frame]}"))
        if struct.pack("<2I", *got[22:24]) != want_area:
            failures.append((k, f"area is {struct.pack('<2I', *got[22:24]).hex()}, want {want_area.hex()}"))
    return failures


# ## The AnTT facts

UNFOLD = (
    "unfolding bytes_of mask_insts restore_insts read_insts write_insts return_insts X.append RattleCoreMachine.Machine.append "
    "encode E.bytes_of entry_of values pack reg_number dp_code width_code memory_entry branch_entry "
    "plain_entry dp_imm_entry bx_entry cps_entry memory_format branch_format plain_format dp_imm_format "
    "bx_format cps_format E.cond_code"
)

def render(seed, count, routine_bytes):
    lines = [
        "-- Generated by tests/qemu.py from the bytes that ran on QEMU's Cortex-M33 and left what",
        "-- `src/Interrupts.antt` and `src/Device.antt` say. Do not edit: run",
        f"-- `tests/qemu.py --seed {seed} --count {count} --out tests/src/Bytes.antt`.",
        "",
        "use RattleArmv8m.Expand as X",
        "from RattleArmv8m.Plugin use thumb",
        "from RattleBaremetalRoutines.Device use read_insts, write_insts",
        "from RattleBaremetalRoutines.Interrupts use mask_insts, restore_insts",
        "from RattleBaremetalRoutines.Return use return_insts",
        "from RattleCoreMachine.Machine use bytes_of",
        "use RattleThumb.Encode as E",
        "from RattleThumb.Encode use",
        "    branch_entry, branch_format, bx_entry, bx_format, cps_entry, cps_format, dp_code, dp_imm_entry,",
        "    dp_imm_format, encode, entry_of, memory_entry, memory_format, plain_entry, plain_format,",
        "    reg_number, values, width_code",
        "from RattleThumb.Format use pack",
        "from std.List use [], ◌∷◌",
        "from std.Path use refl, ◌≡◌",
    ]
    for name in ROUTINES:
        lines += [
            "",
            "-- " + "; ".join(ln for ln in ROUTINES[name][1] if not ln.endswith(":")),
            f"{name}_bytes : bytes_of thumb {name}_insts ≡ [ {', '.join(map(str, routine_bytes[name]))} ]",
            UNFOLD,
            f"{name}_bytes = refl",
        ]
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int, default=200)
    parser.add_argument("--out")
    parser.add_argument("--keep")
    parser.add_argument("--qemu", default="qemu-system-arm")
    args = parser.parse_args()
    if not 0 < args.count <= 2000:
        parser.error("--count is from 1 to 2000: the image has room for that many")
    rng = random.Random(args.seed)
    cases = [draw(rng, k) for k in range(args.count)]
    work = Path(args.keep) if args.keep else Path(tempfile.mkdtemp(prefix="routines-qemu-"))
    work.mkdir(parents=True, exist_ok=True)
    try:
        code, blob, text, backs = build_and_run(cases, work, args.qemu)
        failures = check(cases, blob, backs)
    finally:
        if not args.keep:
            shutil.rmtree(work)
    for k, why in failures:
        print(f"case {k}: {cases[k]['routine']}: {why}")
    if failures or code != 0:
        print(f"{len(failures)} of {len(cases)} cases failed (QEMU exit {code})")
        return 1
    routine_bytes = {name: list(text[at - CODE: at - CODE + size_of(asm)]) for name, (at, asm) in ROUTINES.items()}
    kinds = {name: sum(c["routine"] == name for c in cases) for name in ROUTINES}
    print(f"{len(cases)} cases ({', '.join(f'{n} {name}' for name, n in kinds.items())}) ran on QEMU and left what the AnTT says")
    if args.out:
        Path(args.out).write_text(render(args.seed, args.count, routine_bytes))
    return 0


if __name__ == "__main__":
    sys.exit(main())
