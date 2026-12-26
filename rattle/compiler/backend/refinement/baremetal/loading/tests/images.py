#!/usr/bin/env python3
"""Test images for the AnTT reading of ELF32 and Intel HEX files in `src/`.

Draws random sections at random addresses (code and constants in flash, `.data` in SRAM with its
initial values in flash, `.bss`), links them with ld.lld, writes the HEX file with
`llvm-objcopy -O ihex`, and writes `tests/src/Images.antt`. For each image it states, each proved by
`refl`:

- the bytes that the ELF reading places at each probe address: every byte of every section, which
  must be what was put there, and the bytes around each section and at addresses that nothing
  covers, which must be what a reading of the program headers in Python says;
- the same of the HEX reading, which must agree with the ELF one;
- that the runs are disjoint, and the entry point.

    images.py [--seed N] [--count N] [--out FILE]

Needs clang, ld.lld and llvm-objcopy (LLVM 14 or later).
"""
import argparse
import random
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

FLASH = 0x08000000
RAM = 0x20000000


def sections(rng):
    """(name, flags, address in memory, address in flash or None, bytes). In flash order."""
    out = []
    vectors = [rng.randrange(256) for _ in range(rng.choice([8, 16, 24]))]
    out.append((".vector_table", "a", FLASH, FLASH, vectors))
    at = FLASH + rng.choice([0x40, 0x100, 0x200])
    text = [rng.randrange(256) for _ in range(rng.randrange(1, 40))]
    out.append((".text", "ax", at, at, text))
    # Sometimes across a 64 KiB boundary, so the HEX file needs a new base inside the section.
    at = rng.choice([FLASH + 0x1000, FLASH + 0xFFF0 + rng.randrange(8), FLASH + 0x2FFFC])
    rodata = [rng.randrange(256) for _ in range(rng.randrange(1, 48))]
    out.append((".rodata", "a", at, at, rodata))
    load = at + len(rodata) + rng.randrange(0, 64)
    vma = RAM + rng.randrange(0, 0x100) * 4
    data = [rng.randrange(256) for _ in range(rng.randrange(1, 32))]
    out.append((".data", "aw", vma, load, data))
    return out


def source(secs):
    lines = [".syntax unified", ".thumb"]
    for name, flags, _, _, content in secs:
        lines += [f'.section {name},"{flags}"', ".byte " + ", ".join(map(str, content))]
    lines += ['.section .bss,"aw",%nobits', ".space 16"]
    lines += [".text", ".global _start", "_start = 0x08000101"]
    return "\n".join(lines) + "\n"


def script(secs):
    lines = ["ENTRY(_start)", "SECTIONS", "{"]
    for name, _, vma, lma, _ in secs:
        at = "" if vma == lma else f" AT({lma:#x})"
        lines.append(f"  {name} {vma:#x} :{at} {{ KEEP(*({name})) }}")
    lines.append(f"  .bss {RAM + 0x1000:#x} (NOLOAD) : {{ *(.bss) }}")
    lines.append("}")
    return "\n".join(lines) + "\n"


def build(secs, work):
    (work / "image.s").write_text(source(secs))
    (work / "image.ld").write_text(script(secs))
    run = lambda *cmd: subprocess.run(cmd, cwd=work, check=True)
    run("clang", "--target=thumbv8m.main-none-eabi", "-mcpu=cortex-m33", "-c", "image.s", "-o", "image.o")
    run("ld.lld", "-T", "image.ld", "-n", "-s", "image.o", "-o", "image.elf")
    run("llvm-objcopy", "-O", "ihex", "image.elf", "image.hex")
    return (work / "image.elf").read_bytes(), (work / "image.hex").read_bytes()


def python_runs(elf):
    """The PT_LOAD segments, as (physical address, bytes), read here in Python."""
    phoff, = struct.unpack_from("<I", elf, 28)
    phnum, = struct.unpack_from("<H", elf, 44)
    runs = []
    for k in range(phnum):
        kind, offset, _, paddr, filesz = struct.unpack_from("<5I", elf, phoff + 32 * k)
        if kind == 1:
            runs.append((paddr, elf[offset:offset + filesz]))
    return runs


def python_placed(runs, a):
    for start, content in runs:
        if start <= a < start + len(content):
            return content[a - start]
    return None


def probes(secs, runs, rng):
    want = {}
    for _, _, _, lma, content in secs:
        for i, b in enumerate(content):
            want[lma + i] = b
    edges = []
    for _, _, vma, lma, content in secs:
        edges += [lma - 1, lma + len(content), lma - 5, lma + len(content) + 3, vma]
    edges += [FLASH - 1, RAM + 0x1000, 0, rng.randrange(1 << 32)]
    for a in edges:
        if a not in want and a >= 0:
            want[a] = python_placed(runs, a)
    for a, b in want.items():
        assert python_placed(runs, a) == b, (hex(a), b, python_placed(runs, a))
    return sorted(want.items())


def option(v):
    return "none" if v is None else f"(some {v})"


def antt_list(xs, per_line=24):
    xs = list(xs)
    if not xs:
        return "[]"
    rows = [", ".join(xs[i:i + per_line]) for i in range(0, len(xs), per_line)]
    return "[ " + ",\n    ".join(rows) + " ]"


UNFOLD_ELF = "unfolding probe_elf runs_of_elf is_arm_executable loads header_at u8 u16 u32 placed covers byte_at count drop take"
UNFOLD_HEX = ("unfolding probe_hex runs_of_hex scan digit is_line_break reverse_onto runs is_whole total u8_at placed "
              "covers byte_at count drop take")


def render(images, seed, count):
    lines = [
        "-- Generated by tests/images.py from files that ld.lld and llvm-objcopy wrote. Do not edit: run",
        f"-- `tests/images.py --seed {seed} --count {count} --out tests/src/Images.antt` again.",
        "",
        "from Prim.Native.Nat use ℕ",
        "from RattleBaremetalLoading.Elf use entry, header_at, is_arm_executable, loads, runs_of_elf, u16, u32, u8",
        "from RattleBaremetalLoading.Hex use digit, is_line_break, is_whole, reverse_onto, runs, runs_of_hex, scan, total, u8_at",
        "from RattleBaremetalLoading.Runs use apart, apart_from, byte_at, count, covers, disjoint, drop, placed, take",
        "from std.Bool use Bool, true",
        "from std.List use List, [], ◌∷◌",
        "from std.Option use Option, none, some",
        "from std.Path use refl, ◌≡◌",
        "",
        "map_at : (ℕ → Option ℕ) → List ℕ → List (Option ℕ)",
        "map_at f [] = []",
        "map_at f (a ∷ rest) = f a ∷ map_at f rest",
        "",
        "probe_elf : List ℕ → ℕ → Option ℕ",
        "probe_elf file a = elim (runs_of_elf file) [ none ↦ none | some rs ↦ placed rs a ]",
        "",
        "probe_hex : List ℕ → ℕ → Option ℕ",
        "probe_hex text a = elim (runs_of_hex text) [ none ↦ none | some rs ↦ placed rs a ]",
        "",
        "disjoint_elf : List ℕ → Option Bool",
        "disjoint_elf file = elim (runs_of_elf file) [ none ↦ none | some rs ↦ some (disjoint rs) ]",
    ]
    for k, (elf, hexfile, secs, probe) in enumerate(images):
        addresses = antt_list(str(a) for a, _ in probe)
        values = antt_list(option(v) for _, v in probe)
        layout = "; ".join(f"{name} at {lma:#x}, {len(c)} bytes" for name, _, _, lma, c in secs)
        lines += [
            "",
            f"-- Image {k}: {layout}.",
            f"elf_{k} : List ℕ",
            f"elf_{k} = {antt_list(str(b) for b in elf)}",
            "",
            f"hex_{k} : List ℕ",
            f"hex_{k} = {antt_list(str(b) for b in hexfile)}",
            "",
            f"addresses_{k} : List ℕ",
            f"addresses_{k} = {addresses}",
            "",
            f"elf_reads_{k} : map_at (probe_elf elf_{k}) addresses_{k} ≡ {values}",
            f"{UNFOLD_ELF} map_at elf_{k} addresses_{k}",
            f"elf_reads_{k} = refl",
            "",
            f"hex_reads_{k} : map_at (probe_hex hex_{k}) addresses_{k} ≡ {values}",
            f"{UNFOLD_HEX} map_at hex_{k} addresses_{k}",
            f"hex_reads_{k} = refl",
            "",
            f"elf_disjoint_{k} : disjoint_elf elf_{k} ≡ some true",
            f"{UNFOLD_ELF} disjoint_elf disjoint apart_from apart elf_{k}",
            f"elf_disjoint_{k} = refl",
            "",
            f"elf_entry_{k} : entry elf_{k} ≡ 134217985",
            f"unfolding entry u32 u16 u8 drop elf_{k}",
            f"elf_entry_{k} = refl",
        ]
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int, default=4)
    parser.add_argument("--out")
    args = parser.parse_args()
    rng = random.Random(args.seed)
    images = []
    with tempfile.TemporaryDirectory(prefix="images-") as tmp:
        for _ in range(args.count):
            secs = sections(rng)
            elf, hexfile = build(secs, Path(tmp))
            runs = python_runs(elf)
            images.append((elf, hexfile, secs, probes(secs, runs, rng)))
    text = render(images, args.seed, args.count)
    if args.out:
        Path(args.out).write_text(text)
    print(f"{len(images)} images, {sum(len(p) for *_, p in images)} probes")
    return 0


if __name__ == "__main__":
    sys.exit(main())
