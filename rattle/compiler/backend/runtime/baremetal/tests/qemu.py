#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Boots the start code on QEMU's Cortex-M33, from a RAM full of junk, and checks what `main` sees.

For each random layout (a `.data` of random bytes, a `.bss`, the stack's top), it expands the start
code's ops (`src/Start.antt`) with the Cortex-M plug-in's expansions (its `tests/qemu.py` mirrors
`Expand.antt`), and builds an image for `mps2-an505`. Reset goes to a stub that fills RAM with junk
and the Core Machine's registers with garbage, then jumps to the start code. `main` writes down `sp`
and the word at `sp`, then either returns, as a Core Machine return does, or (in every other image)
moves `sp` down and panics, going to the panic routine after the start code. Either way the start
code calls `mask_interrupts` (here as the routines' instructions) and then the hook, which writes
down `sp`, the word at `sp` and PRIMASK, and writes RAM out through semihosting.
The script then checks that `.data` holds its initial values, `.bss` is zero, `sp` at `main` is just
below the stack's top with the link to `main`'s call there, `sp` at the hook is there too with the
link to the hook's call, PRIMASK set, `mask_interrupts`' link and answer where it was called from,
and that the rest of RAM is still junk.

Then it writes `tests/src/Images.antt`: for each image, that the AnTT start code's ops, expanded by
the AnTT plug-in at the addresses the image used, give exactly the bytes that ran, proved by `refl`.

With `--rattle TOOL`, it also checks that the linker's start code, which `TOOL` (`bazel build
//compiler/backend/link/baremetal/start/tests/tool:start_code`) prints, has the same addresses and
bytes as each image that booted.

    tests/qemu.py [--seed N] [--count N] [--out FILE] [--rattle TOOL]

Needs clang and ld.lld (LLVM 14 or later), llvm-objcopy and qemu-system-arm.
"""
import argparse
import importlib.util
import random
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location(
    "plugin_qemu", HERE.parents[2] / "codegen" / "plugins" / "armv8m" / "tests" / "qemu.py")
plugin = importlib.util.module_from_spec(spec)
spec.loader.exec_module(plugin)

CODE = 0x10000000
START = CODE + 0x100
FLASH_DATA = CODE + 0x4000
RAM = 0x38000000
SPAN = 0x2000  # the RAM that the run writes out
REPORT = RAM + 0x100000
JUNK = 0xA5
STACK_TOPS = [RAM + SPAN, RAM + SPAN - 0x200, RAM + 0x1800]


def start_ops(s, at):
    """`ops at s` of `src/Start.antt`, as the plug-in mirror's tuples."""
    return [
        ("constant", "r0", s["stack_top"]),
        ("mov", "sp", "r0"),
        ("constant", "r0", s["load"]),
        ("constant", "r1", s["data_start"]),
        ("constant", "r2", s["data_end"]),
        ("branch_if", "uge", "r1", "r2", at(11)),
        ("load", "bits8", "r3", "r0", 0),
        ("store", "bits8", "r1", 0, "r3"),
        ("alu_imm", "add", "r0", 1),
        ("alu_imm", "add", "r1", 1),
        ("jump", at(5)),
        ("constant", "r1", s["bss"]),
        ("constant", "r2", s["bss_end"]),
        ("constant", "r3", 0),
        ("branch_if", "uge", "r1", "r2", at(18)),
        ("store", "bits8", "r1", 0, "r3"),
        ("alu_imm", "add", "r1", 1),
        ("jump", at(14)),
        ("call", s["main"]),
        ("alu_imm", "sub", "sp", 4),
        ("call", s["mask"]),
        ("alu_imm", "add", "sp", 4),
        ("call", s["hook"]),
        ("wfi",),
        ("jump", at(23)),
        ("alu_imm", "sub", "sp", 4),
        ("call", s["mask"]),
        ("constant", "r0", s["stack_top"]),
        ("mov", "sp", "r0"),
        ("jump", at(22)),
    ]


def layout(rng):
    data = bytes(rng.randrange(256) for _ in range(rng.choice([0, 1, 7, rng.randrange(1, 300)])))
    data_start = RAM + rng.choice([0, 8, 16, 0x40])
    data_end = data_start + len(data)
    bss = data_end + rng.choice([0, 3, 8])
    bss_end = bss + rng.choice([0, 1, 5, rng.randrange(1, 400)])
    stack_top = rng.choice([t for t in STACK_TOPS if t >= bss_end + 4 + 0x40])
    return {"data": data, "load": FLASH_DATA, "data_start": data_start, "data_end": data_end, "bss": bss,
            "bss_end": bss_end, "stack_top": stack_top, "main": 0, "hook": 0, "mask": 0}


def place(s):
    """The ops' addresses: each expansion right after the one before, from START."""
    sizes = []
    at = [START]
    # Targets don't change a size here: every branch is near and every constant is in the layout.
    for o in start_ops(s, lambda k: START):
        asm = plugin.expand(o)
        sizes.append(plugin.size_of(asm))
        at.append(at[-1] + sizes[-1])
    return at


def image_source(s, at, panics):
    ops = start_ops(s, lambda k: f"start_{k}")
    lines = [".syntax unified", ".cpu cortex-m33", ".thumb",
             '.section .vectors, "ax"', f".word {RAM + 0x1F00:#x}", ".word reset + 1", ".global reset",
             ".thumb_func", "reset:"]
    # Junk in RAM and in the Core Machine's registers, then the start code.
    lines += [f"movw r0, #{RAM & 0xFFFF}", f"movt r0, #{RAM >> 16}", f"movw r1, #{SPAN}", f"movw r2, #{JUNK * 0x0101}",
              f"movt r2, #{JUNK * 0x0101}", "1:", "subs r1, r1, #4", "str r2, [r0, r1]", "bne 1b"]
    lines += [f"movw r{k}, #{0x1111 * (k + 3) & 0xFFFF}" for k in (0, 1, 2, 3, 4, 5, 7)]
    lines += ["movw ip, #0xBEEC", "movt ip, #0x3800", "mov sp, ip", "b.w start_0"]
    lines += [f".org {START - CODE:#x}"]
    for k, o in enumerate(ops):
        link = at[k + 1] + 1
        target = {18: "main", 20: "mask", 22: "hook", 26: "mask"}.get(k, o[-1])
        body = [ln.replace("{target}", str(target)).replace("{link_low}", str(link & 0xFFFF))
                .replace("{link_high}", str(link >> 16)) for ln in plugin.expand(o)]
        lines += [f"start_{k}:", *body]
    lines.append(f"start_{len(ops)}:")
    # main: write down sp and the word at sp, then return as the Core Machine does, or move sp and
    # panic.
    lines += [".align 2", ".thumb_func", "main:",
              f"movw r0, #{REPORT & 0xFFFF}", f"movt r0, #{REPORT >> 16}", "str.w sp, [r0]", "ldr r1, [sp]",
              "str r1, [r0, #4]"]
    lines += (["sub.w sp, sp, #64", "b.w start_25"] if panics else
              ["ldr.w ip, [sp, #0]", "add.w sp, sp, #4", "orr.w ip, ip, #1", "bx ip"])
    # mask_interrupts, as the routines' `mask_insts`: PRIMASK into the word above the link, mask, return.
    lines += [".align 2", ".thumb_func", "mask:", "mrs ip, primask", "str.w ip, [sp, #4]", "cpsid i",
              "ldr.w ip, [sp, #0]", "add.w sp, sp, #4", "orr.w ip, ip, #1", "bx ip"]
    # The hook: SYS_OPEN, SYS_WRITE RAM and the report, SYS_CLOSE, SYS_EXIT.
    lines += [".align 2", ".thumb_func", "hook:",
              f"movw r0, #{REPORT & 0xFFFF}", f"movt r0, #{REPORT >> 16}", "str.w sp, [r0, #8]", "ldr r1, [sp]",
              "str r1, [r0, #12]", "mrs r1, primask", "str r1, [r0, #16]",
              "adr r1, open_args", "movs r0, #1", "bkpt 0xab", "mov r5, r0",
              "ldr r1, =write_ram", "str r5, [r1]", "movs r0, #5", "bkpt 0xab",
              "ldr r1, =write_report", "str r5, [r1]", "movs r0, #5", "bkpt 0xab",
              "ldr r1, =close_args", "str r5, [r1]", "movs r0, #2", "bkpt 0xab",
              "ldr r1, =exit_args", "movs r0, #0x20", "bkpt 0xab", "1: b 1b",
              ".align 2", "open_args: .word name, 5, 7", 'name: .asciz "out.bin"', ".align 2", ".ltorg"]
    lines += [f".org {FLASH_DATA - CODE:#x}", ".byte " + ", ".join(str(b) for b in s["data"]) if s["data"] else ""]
    lines += [".data", ".align 2", f"write_ram: .word 0, {RAM:#x}, {SPAN}",
              f"write_report: .word 0, {REPORT:#x}, 20", "close_args: .word 0", "exit_args: .word 0x20026, 0"]
    return "\n".join(lines) + "\n"


LINKER = f"""
ENTRY(reset)
SECTIONS
{{
  .text {CODE:#x} : {{ KEEP(*(.vectors)) *(.text*) }}
  .data {RAM + 0x110000:#x} : {{ *(.data*) }}
}}
"""


def symbols(work):
    out = subprocess.run(["llvm-nm", "image.elf"], cwd=work, check=True, capture_output=True, text=True).stdout
    return {name: int(addr, 16) for addr, _, name in (ln.split() for ln in out.splitlines() if len(ln.split()) == 3)}


def run(s, work, qemu, panics):
    # A first pass finds main and the hook, which follow the start code; a second builds with them.
    for _ in range(2):
        at = place(s)
        (work / "image.s").write_text(image_source(s, at, panics))
        (work / "image.ld").write_text(LINKER)
        subprocess.run(["clang", "--target=thumbv8m.main-none-eabi", "-mcpu=cortex-m33", "-c", "image.s", "-o",
                        "image.o"], cwd=work, check=True)
        subprocess.run(["ld.lld", "-T", "image.ld", "image.o", "-o", "image.elf"], cwd=work, check=True)
        names = symbols(work)
        found = {"main": names["main"], "hook": names["hook"], "mask": names["mask"]}
        if all(s.get(k) == v for k, v in found.items()):
            break
        s.update(found)
    for k, a in enumerate(at):
        if names[f"start_{k}"] != a:
            sys.exit(f"op {k} is at {names[f'start_{k}']:#x}, not {a:#x}")
    subprocess.run(["llvm-objcopy", "-O", "binary", "--only-section=.text", "image.elf", "text.bin"], cwd=work,
                   check=True)
    out = work / "out.bin"
    if out.exists():
        out.unlink()
    result = subprocess.run([qemu, "-M", "mps2-an505", "-nographic", "-monitor", "none", "-serial", "none",
                             "-semihosting-config", "enable=on,target=native", "-kernel", "image.elf"],
                            cwd=work, capture_output=True, timeout=60)
    if result.returncode != 0 or not out.exists():
        return None, at, None
    return out.read_bytes(), at, (work / "text.bin").read_bytes()


def check(s, blob, at, panics):
    ram, report = blob[:SPAN], blob[SPAN:]
    sp, word, hook_sp, hook_word, primask = struct.unpack("<IIIII", report)
    problems = []
    # mask_interrupts was called from `under`: its link is in the word below the answer's word.
    under = s["stack_top"] - 4 - 64 if panics else s["stack_top"]
    link = (at[27] if panics else at[21]) + 1
    called = {under - 8 + i: link >> (8 * i) & 0xFF for i in range(4)}
    if panics:
        called.update({under - 4 + i: 0 for i in range(4)})
    if primask & 1 != 1:
        problems.append(f"PRIMASK at the hook is {primask:#x}, not masked")
    if sp != s["stack_top"] - 4:
        problems.append(f"sp at main is {sp:#x}, not {s['stack_top'] - 4:#x}")
    if word != at[19] + 1:
        problems.append(f"the word at sp is {word:#x}, not the link {at[19] + 1:#x}")
    if hook_sp != s["stack_top"] - 4:
        problems.append(f"sp at the hook is {hook_sp:#x}, not {s['stack_top'] - 4:#x}")
    if hook_word != at[23] + 1:
        problems.append(f"the word at sp at the hook is {hook_word:#x}, not the link {at[23] + 1:#x}")
    for a in range(RAM, RAM + SPAN):
        got = ram[a - RAM]
        if s["data_start"] <= a < s["data_end"]:
            want, what = s["data"][a - s["data_start"]], ".data"
        elif s["bss"] <= a < s["bss_end"]:
            want, what = 0, ".bss"
        elif s["stack_top"] - 4 <= a < s["stack_top"]:
            continue
        elif a in called:
            want, what = called[a], "mask_interrupts' frame"
        else:
            want, what = JUNK, "untouched RAM"
        if got != want:
            problems.append(f"{what} at {a:#x} is {got:#x}, not {want:#x}")
            break
    return problems


def rattle(tool, s, at, code):
    """What the linker's start code differs in from the image that booted, if anything."""
    fields = ",".join(str(s[f]) for f in ("stack_top", "load", "data_start", "data_end", "bss", "bss_end", "main", "hook", "mask"))
    result = subprocess.run([tool, str(START), fields], capture_output=True, text=True)
    if result.returncode != 0:
        return [f"the linker's start code failed: {result.stderr.strip()}"]
    lines = dict(ln.split("=", 1) for ln in result.stdout.split())
    problems = []
    if [int(a, 16) for a in lines["at"].split(",")] != at:
        problems.append(f"the linker put the ops at {lines['at']}, not at {','.join(hex(a) for a in at)}")
    if bytes.fromhex(lines["bytes"]) != bytes(code):
        problems.append("the linker's start code has other bytes than the image's")
    return problems


def antt_op(o):
    kind, *a = o
    words = [kind] + [str(x) for x in a]
    return "(" + " ".join(words) + ")" if a else kind


def render(cases, seed, count):
    lines = [
        "-- Generated by tests/qemu.py from start code that booted on QEMU's Cortex-M33. Do not edit: run",
        f"-- `tests/qemu.py --seed {seed} --count {count} --out tests/src/Images.antt` again.",
        "",
        "from RattleBaremetalRuntimeTests.Harness use expanded",
        "from std.List use [], ◌∷◌",
        "from std.Option use some",
        "from std.Path use refl, ◌≡◌",
    ]
    for k, (s, at, code) in enumerate(cases):
        fields = ", ".join(str(s[f]) for f in ("stack_top", "load", "data_start", "data_end", "bss", "bss_end", "main", "hook", "mask"))
        lines += [
            "",
            f"-- image {k}: .data {s['data_end'] - s['data_start']} bytes, .bss {s['bss_end'] - s['bss']} bytes",
            f"image-{k} : expanded [ {', '.join(map(str, at))} ] [ {fields} ]",
            f"    ≡ some [ {', '.join(map(str, code))} ]",
            f"unfolding {UNFOLD}",
            f"image-{k} = refl",
        ]
    return "\n".join(lines) + "\n"


UNFOLD = (
    "RattleBaremetalRuntime.Start.op RattleBaremetalRuntime.Start.nth RattleBaremetalRuntime.Start.ops "
    + " ".join("RattleArmv8m.Expand." + n for n in (
        "expansion_bytes concat_bytes append_bytes expand reg is_sp same T_number when constant_into "
        "thumb_width with_offset append alu_inst condition opposite distance far_offset near_offset branch_to "
        "then_one kind with_carry pair_insts map_b push_link adjusts").split())
    + " " + " ".join("RattleThumb.Encode." + n for n in (
        "encode bytes_of entry_of values reg_number dp_code shift_code cond_code width_code dp_reg_entry "
        "dp_imm_entry plain_entry register_entry multiply_entry memory_entry branch_entry push_pop_entry "
        "bx_entry dp_reg_format dp_imm_format plain_format register_format multiply_format memory_format "
        "branch_format push_pop_format bx_format").split())
    + " RattleThumb.Format.pack"
)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int, default=10)
    parser.add_argument("--out")
    parser.add_argument("--qemu", default="qemu-system-arm")
    parser.add_argument("--rattle", help="the start_code tool, to check the linker's start code against each image")
    args = parser.parse_args()
    rng = random.Random(args.seed)
    cases, failures = [], 0
    work = Path(tempfile.mkdtemp(prefix="start-qemu-"))
    try:
        for k in range(args.count):
            s = layout(rng)
            blob, at, text = run(s, work, args.qemu, panics=k % 2 == 1)
            problems = ["QEMU did not get to the hook"] if blob is None else check(s, blob, at, k % 2 == 1)
            if problems:
                failures += 1
                print(f"image {k}: " + "; ".join(problems))
                continue
            code = list(text[at[0] - CODE:at[-1] - CODE])
            problems = rattle(args.rattle, s, at, code) if args.rattle else []
            if problems:
                failures += 1
                print(f"image {k}: " + "; ".join(problems))
                continue
            cases.append((s, at, code))
    finally:
        shutil.rmtree(work)
    if failures:
        print(f"{failures} of {args.count} images failed")
        return 1
    print(f"{args.count} images booted on QEMU and got to main and then, by a return or a panic, to the hook as the start code says")
    if args.rattle:
        print("the linker's start code had the same addresses and bytes in each")
    if args.out:
        Path(args.out).write_text(render(cases, args.seed, args.count))
    return 0


if __name__ == "__main__":
    sys.exit(main())
