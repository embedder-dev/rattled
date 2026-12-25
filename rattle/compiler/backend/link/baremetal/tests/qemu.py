#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Boots images that `baremetal_image` lays out and writes, on QEMU's mps2-an505 (a Cortex-M33).

Each image's start code checks the layout from inside: that the core took the stack pointer and the
reset handler from the vector table, that `.rodata` is where the code was told, and that copying the
initial values of `.data` from flash to RAM gives back the bytes the program was given. It exits through
semihosting with the number of checks that failed. Each image boots twice, once from the ELF file and
once from the HEX file. llvm-readelf and llvm-objcopy must read both files as the tests in `src/` do.

    bazel build //compiler/backend/link/baremetal/tests/tool:baremetal_image
    python3 qemu.py --tool bazel-bin/compiler/backend/link/baremetal/tests/tool/baremetal_image --seed 1

Needs clang, ld.lld, llvm-objcopy and llvm-readelf (LLVM 14 or later) and qemu-system-arm (7.0 or later).
"""

import argparse
import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path

# The AN505's code memory and SSRAM2, both through their secure aliases, where the core boots.
FLASH, FLASH_SIZE = 0x1000_0000, 0x40_0000
RAM, RAM_SIZE = 0x3800_0000, 0x20_0000
VECTORS = 15
FAULT = 99

PROGRAM = """
.syntax unified
.cpu cortex-m33
.thumb
.text
.global reset
.thumb_func
reset:
    movs r7, #0
    mov r0, sp
    movw r1, #:lower16:STACK_TOP
    movt r1, #:upper16:STACK_TOP
    cmp r0, r1
    beq 1f
    adds r7, #1
1:
    movw r0, #:lower16:FLASH
    movt r0, #:upper16:FLASH
    ldr r0, [r0]
    cmp r0, r1
    beq 1f
    adds r7, #1
1:
    movw r0, #:lower16:LOAD
    movt r0, #:upper16:LOAD
    movw r1, #:lower16:DATA
    movt r1, #:upper16:DATA
    movw r2, #:lower16:DATA_SIZE
    movt r2, #:upper16:DATA_SIZE
    movs r4, #0
2:
    cbz r2, 3f
    ldrb r3, [r0], #1
    strb r3, [r1], #1
    subs r2, #1
    b 2b
3:
    movw r1, #:lower16:DATA
    movt r1, #:upper16:DATA
    movw r2, #:lower16:DATA_SIZE
    movt r2, #:upper16:DATA_SIZE
4:
    cbz r2, 5f
    ldrb r3, [r1], #1
    add r4, r4, r3
    eor r4, r4, r4, ror #7
    subs r2, #1
    b 4b
5:
    movw r1, #:lower16:DATA_SUM
    movt r1, #:upper16:DATA_SUM
    cmp r4, r1
    beq 1f
    adds r7, #1
1:
    movw r0, #:lower16:RODATA
    movt r0, #:upper16:RODATA
    ldr r0, [r0]
    movw r1, #:lower16:RODATA_WORD
    movt r1, #:upper16:RODATA_WORD
    cmp r0, r1
    beq exit
    adds r7, #1
    b exit
.thumb_func
.global fault
fault:
    movs r7, #FAULT_CODE
exit:
    movw r1, #:lower16:BSS
    movt r1, #:upper16:BSS
    movw r0, #0x0026
    movt r0, #0x2
    str r0, [r1]
    str r7, [r1, #4]
    movs r0, #0x20
    bkpt 0xab
    b .
"""


def run(command, **kwargs):
    return subprocess.run(command, check=True, capture_output=True, text=True, **kwargs).stdout


def mix(total, byte):
    total = (total + byte) & 0xFFFF_FFFF
    return total ^ ((total >> 7) | (total << 25)) & 0xFFFF_FFFF


def checksum(data):
    total = 0
    for byte in data:
        total = mix(total, byte)
    return total


def assemble(work, symbols, text_at, filler):
    source = "".join(f".set {name}, {value:#x}\n" for name, value in symbols.items()) + PROGRAM
    source += f".fill {filler}, 1, 0xa5\n"
    (work / "program.s").write_text(source)
    run(["clang", "--target=thumbv8m.main-none-eabi", "-mcpu=cortex-m33", "-c", "program.s", "-o", "program.o"],
        cwd=work)
    run(["ld.lld", f"-Ttext={text_at:#x}", "-e", "reset", "program.o", "-o", "program.elf"], cwd=work)
    run(["llvm-objcopy", "-O", "binary", "--only-section=.text", "program.elf", "text"], cwd=work)
    names = run(["llvm-nm", "program.elf"], cwd=work)
    found = dict((name, int(value, 16)) for value, _, name in (line.split() for line in names.splitlines()))
    return found["reset"], found["fault"]


def lay_out(tool, work, symbols, text_at, filler):
    reset, fault = assemble(work, symbols, text_at, filler)
    parts = work / "parts"
    (parts / "text").write_bytes((work / "text").read_bytes())
    vectors = [reset | 1] + [fault | 1] * (VECTORS - 1)
    (parts / "vectors").write_bytes(b"".join(v.to_bytes(4, "little") for v in vectors))
    numbers = (parts / "numbers").read_text().split(",")
    (parts / "numbers").write_text(",".join(numbers[:2] + [str(reset | 1)]))
    chip = f"{FLASH},{FLASH_SIZE},{RAM},{RAM_SIZE},{VECTORS}"
    printed = run([str(tool), chip, str(parts), str(work / "image")])
    return dict((name, int(value, 16)) for name, value in (line.split("=") for line in printed.split()))


def boot(qemu, work, how):
    load = ["-kernel", "image.elf"] if how == "elf" else ["-device", "loader,file=image.hex"]
    done = subprocess.run([qemu, "-M", "mps2-an505", "-nographic", "-monitor", "none", "-serial", "none",
                           "-semihosting-config", "enable=on,target=native"] + load,
                          cwd=work, capture_output=True, timeout=60)
    return done.returncode


def segments(work):
    """Each PT_LOAD's physical address and file size, as llvm-readelf reads them."""
    printed = run(["llvm-readelf", "--program-headers", "--file-header", "image.elf"], cwd=work)
    assert "Machine:                           ARM" in printed, printed
    assert "EXEC (Executable file)" in printed, printed
    loads = re.findall(r"^\s*LOAD\s+(0x\w+)\s+(0x\w+)\s+(0x\w+)\s+(0x\w+)\s+(0x\w+)", printed, re.M)
    return [(int(physical, 16), int(offset, 16), int(size, 16)) for offset, _, physical, size, _ in loads]


def memory_of_hex(text):
    memory, upper = {}, 0
    for line in text.split():
        fields = bytes.fromhex(line[1:])
        assert sum(fields) % 256 == 0, line
        count, address, kind, data = fields[0], fields[1] << 8 | fields[2], fields[3], fields[4:-1]
        if kind == 0:
            for i, byte in enumerate(data):
                memory[upper + address + i] = byte
        elif kind == 4:
            upper = (data[0] << 8 | data[1]) << 16
        elif kind == 2:
            upper = (data[0] << 8 | data[1]) << 4
    return memory


def check_tools(work, data_load, data):
    """llvm-readelf and llvm-objcopy read the files as `src/elf.rt` and `src/hex.rt` do."""
    elf = (work / "image.elf").read_bytes()
    expected = {}
    for physical, offset, size in segments(work):
        for i in range(size):
            expected[physical + i] = elf[offset + i]
    assert all(expected[data_load + i] == byte for i, byte in enumerate(data))
    ours = memory_of_hex((work / "image.hex").read_text())
    assert ours == expected, "the HEX file doesn't hold what the ELF file loads"
    run(["llvm-objcopy", "-O", "ihex", "image.elf", "objcopy.hex"], cwd=work)
    # llvm-objcopy writes sections, so it leaves out the zeros between them.
    theirs = memory_of_hex((work / "objcopy.hex").read_text())
    assert all(expected.get(address) == byte for address, byte in theirs.items()), "llvm-objcopy disagrees"
    assert all(expected[address] == 0 for address in expected.keys() - theirs.keys()), "llvm-objcopy disagrees"


def one(tool, qemu, rng, work):
    parts = work / "parts"
    parts.mkdir()
    data = bytes(rng.randrange(256) for _ in range(rng.choice([0, 1, 3, 4, 17, rng.randrange(4096)])))
    rodata = bytes(rng.randrange(256) for _ in range(rng.choice([4, 5, 9, rng.randrange(4, 2048)])))
    bss = rng.choice([8, 9, rng.randrange(8, 4096)])
    stack = rng.choice([0, 256, 0x1000])
    filler = rng.choice([0, 1, 2, 3, rng.randrange(70000)])
    (parts / "data").write_bytes(data)
    (parts / "rodata").write_bytes(rodata)
    (parts / "numbers").write_text(f"{bss},{stack},0")

    symbols = {name: 0 for name in ["STACK_TOP", "FLASH", "LOAD", "DATA", "RODATA", "BSS"]}
    symbols.update(DATA_SIZE=len(data), DATA_SUM=checksum(data), RODATA_WORD=int.from_bytes(rodata[:4], "little"),
                   FAULT_CODE=FAULT)
    text_at = FLASH + 4 * (1 + VECTORS)
    first = lay_out(tool, work, symbols, text_at, filler)
    symbols.update(STACK_TOP=first["stack_top"], FLASH=first["flash"], LOAD=first["load"], DATA=first["data"],
                   RODATA=first["rodata"], BSS=first["bss"])
    second = lay_out(tool, work, symbols, text_at, filler)
    assert first == second and second["text"] == text_at, (first, second)

    check_tools(work, second["load"], data)
    return {how: boot(qemu, work, how) for how in ["elf", "hex"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--tool", required=True, type=Path)
    parser.add_argument("--qemu", default="qemu-system-arm")
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int, default=20)
    args = parser.parse_args()
    rng = random.Random(args.seed)
    failed = 0
    for k in range(args.count):
        with tempfile.TemporaryDirectory() as folder:
            codes = one(args.tool.resolve(), args.qemu, rng, Path(folder))
        if codes != {"elf": 0, "hex": 0}:
            failed += 1
            print(f"image {k}: exit codes {codes}", file=sys.stderr)
    print(f"{args.count - failed} of {args.count} images booted and passed their checks")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
