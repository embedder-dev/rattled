#!/usr/bin/env python3
"""Runs GDB on images with the symbols and DWARF that `baremetal_debug` adds, on QEMU's mps2-an505.

Each image starts with the linker's start code, from `start_code`, which calls `main`, then
`mask_interrupts` (here a function of the program) and then the hook. The rest is a random program written as the core writes code and as the Armv8-M plug-in
expands it: a prologue and epilogues, calls that push their link, returns through `ip`, early
returns, and a recursive function. The program is assembled with a label between each two ops, so
the description that `baremetal_debug` reads has each op's start, end and effect, as the linker will
give them. The start code's ops come from the plug-in's placements, through `armv8m::placed`.

GDB then steps the program one instruction at a time from reset until the start code's `wfi`. At each
step the expected backtrace comes from the steps so far, not from DWARF: each call's `b.w` records
the caller, its return address, its `sp` once the call returns and its `fp`, and each return's
`bx ip` drops one. GDB's backtrace must match it at every step, in names, return addresses, `sp` and
`fp`, and frame 0's line must be the one that llvm-symbolizer reads and the description gives. Each
function's breakpoint must land after its prologue. llvm-dwarfdump --verify must pass.

    bazel build //compiler/backend/link/baremetal/tests/tool:baremetal_image \\
        //compiler/backend/link/baremetal/start/tests/tool:start_code \\
        //compiler/backend/link/baremetal/debug/tests/tool:baremetal_debug
    python3 gdb.py --tools bazel-bin/compiler/backend/link/baremetal --seed 1

Needs clang, ld.lld, llvm-nm, llvm-symbolizer and llvm-dwarfdump (LLVM 14 or later), qemu-system-arm
(7.0 or later) and gdb-multiarch with Python.
"""

import argparse
import json
import random
import socket
import subprocess
import sys
import tempfile
from pathlib import Path

FLASH, FLASH_SIZE = 0x1000_0000, 0x40_0000
RAM, RAM_SIZE = 0x3800_0000, 0x20_0000
VECTORS = 15
TEXT = FLASH + 4 * (1 + VECTORS)
FILES = ["src/main.rt", "src/util.rt"]

# The start code's ops that call `main`, `mask_interrupts` and the hook, its `wfi`, and where its panic
# routine starts.
START_CALLS = [18, 20, 22]
WFI = 23
PANIC = 25

# The frame ops as the plug-in expands them. A return is 8 bytes in when the link has left the stack.
PROLOGUE = [
    ("movw ip, #4\n sub.w sp, sp, ip", "push 4"),
    ("str.w r7, [sp, #0]", "save_fp 0"),
    ("mov r7, sp", "fp_is_sp"),
]
LEAVE = [
    ("mov sp, r7", "sp_is_fp"),
    ("ldr.w r7, [sp, #0]", "restore_fp"),
    ("movw ip, #4\n add.w sp, sp, ip", "pop 4"),
    ("ldr.w ip, [sp, #0]\n add.w sp, sp, #4\n orr ip, ip, #1\n bx ip", "return"),
]

GDB_SCRIPT = r'''
import gdb, json
gdb.execute("set pagination off")
gdb.execute("set confirm off")
gdb.execute("file {elf}")
gdb.execute("target remote :{port}")
places = {{}}
for name in {names}:
    location = gdb.Breakpoint(name, internal=True).locations
    places[name] = [hex(each.address) for each in location]
gdb.execute("delete")
steps = []
for _ in range({limit}):
    frame = gdb.newest_frame()
    pc = frame.pc()
    frames = []
    while frame is not None and len(frames) < 64:
        frames.append([frame.name(), frame.pc(), int(frame.read_register("sp")) & 0xffffffff,
                       int(frame.read_register("r7")) & 0xffffffff])
        frame = frame.older()
    sal = gdb.newest_frame().find_sal()
    line = [sal.symtab.filename if sal.symtab else None, sal.line]
    steps.append({{"frames": frames, "line": line}})
    if pc == {done}:
        break
    gdb.execute("stepi", to_string=True)
with open("{out}", "w") as out:
    json.dump({{"places": places, "steps": steps}}, out)
gdb.execute("kill")
'''


def run(command, **kwargs):
    return subprocess.run(command, check=True, capture_output=True, text=True, **kwargs).stdout


class Program:
    """Assembly with a label before and after each op, and each op's effect and position."""

    def __init__(self, rng):
        self.rng = rng
        self.lines = [".syntax unified", ".cpu cortex-m33", ".thumb", ".text"]
        self.ops = []  # (function, start label, end label, effect, position or None)
        self.functions = []  # (name, position, outermost)
        self.calls = []  # the label of each call's `b.w`, and its return label
        self.returns = []  # the label of each return's `bx ip`
        self.count = 0
        self.start = []  # the start code's op addresses, and where its last op ends

    def label(self):
        self.count += 1
        return f"op_{self.count}"

    def op(self, code, effect, position=None):
        start, end = self.label(), self.label()
        self.lines += [f"{start}:"] + [f" {line.strip()}" for line in code.split("\n")] + [f"{end}:"]
        self.ops.append((self.functions[-1][0], start, end, effect, position))
        return start, end

    def position(self):
        return (self.rng.randrange(len(FILES)), self.rng.randrange(1, 400), self.rng.randrange(0, 60))

    def function(self, name, outermost=False):
        self.lines += [".thumb_func", f'.global "{name}"', f'"{name}":']
        self.functions.append((name, self.position(), outermost))

    def prologue(self, depth):
        for code, effect in PROLOGUE:
            self.op(code, effect)
        self.op(f"movw ip, #{depth}\n sub.w sp, sp, ip", f"push {depth}")

    def leave(self):
        for code, effect in LEAVE[:-1]:
            self.op(code, effect)
        code, effect = LEAVE[-1]
        start, _ = self.op(code, effect)
        self.returns.append(start)

    def work(self, depth):
        choices = [f"movw r0, #{self.rng.randrange(65536)}", "add.w r1, r1, r0", "nop.w"]
        if depth >= 4:
            choices.append(f"str r0, [r7, #-{self.rng.randrange(1, depth // 4 + 1) * 4}]")
        for _ in range(self.rng.randrange(0, 4)):
            self.op(self.rng.choice(choices), "none", self.position() if self.rng.random() < 0.7 else None)

    def call(self, target, room):
        self.op(f"movw ip, #{room}\n sub.w sp, sp, ip", f"push {room}", self.position())
        back = self.label()
        self.op(f"sub.w sp, sp, #4\n movw ip, #:lower16:{back}+1\n movt ip, #:upper16:{back}+1\n"
                f' str.w ip, [sp, #0]\n {back}_b: b.w "{target}"', "none")
        self.lines.append(f"{back}:")
        self.calls.append(f"{back}_b")
        self.op(f"movw ip, #{room}\n add.w sp, sp, ip", f"pop {room}")


def generate(rng):
    program = Program(rng)
    count = rng.randrange(3, 7)
    names = [f"app::f{k}" for k in range(1, count + 1)]
    callees = {name: sorted(rng.sample(names[k + 1:], rng.randrange(0, min(3, count - k - 1) + 1)))
               for k, name in enumerate(names)}
    callees[names[0]] = callees[names[0]] or [names[1]]
    callees[names[rng.randrange(count)]].append("app::recurse")

    for name in names + ["app::mask", "app::hook"]:
        depth = rng.choice([0, 4, 8, 16, 40])
        program.function(name)
        program.prologue(depth)
        program.work(depth)
        early = name not in ("app::mask", "app::hook") and rng.random() < 0.5
        if early:
            taken = rng.random() < 0.5
            program.op(f"movw r0, #{0 if taken else 1}\n movw r1, #0", "none", program.position())
            program.op(f"cmp r0, r1\n beq.w {name.replace('::', '_')}_late", "none", program.position())
        for callee in callees.get(name, []):
            if callee == "app::recurse":
                program.op(f"movw r2, #{rng.randrange(1, 5)}", "none")
            program.call(callee, rng.choice([0, 4, 12]))
            program.work(depth)
        if early:
            program.leave()
            program.lines.append(f"{name.replace('::', '_')}_late:")
            program.work(depth)
        program.leave()
        program.op("udf #0", "none")

    program.function("app::recurse")
    program.prologue(4)
    program.op("movw r3, #0\n cmp r2, r3\n beq.w recurse_base", "none", program.position())
    program.op("sub.w r2, r2, #1", "none", program.position())
    program.call("app::recurse", 4)
    program.leave()
    program.lines.append("recurse_base:")
    program.work(4)
    program.leave()
    program.op("udf #0", "none")

    program.function("app::fault", outermost=True)
    program.op("app_fault: b.w app_fault", "none")
    return program


def start_code(tools, settings):
    """The start code at `TEXT`: each op's address and where the last ends, and its bytes."""
    printed = dict(line.split("=") for line in run([str(tools.start), hex(TEXT), settings]).split())
    return [int(a, 16) for a in printed["at"].split(",")], bytes.fromhex(printed["bytes"])


def lay_out(tools, work, text, fault):
    parts = work / "parts"
    parts.mkdir(exist_ok=True)
    (parts / "text").write_bytes(text)
    vectors = [TEXT | 1] + [fault | 1] * (VECTORS - 1)
    (parts / "vectors").write_bytes(b"".join(v.to_bytes(4, "little") for v in vectors))
    (parts / "rodata").write_bytes(bytes(8))
    (parts / "data").write_bytes(bytes(range(5)))
    (parts / "numbers").write_text(f"8,1024,{TEXT | 1}")
    chip = f"{FLASH},{FLASH_SIZE},{RAM},{RAM_SIZE},{VECTORS}"
    printed = run([str(tools.image), chip, str(parts), str(work / "image")])
    return dict((name, int(value, 16)) for name, value in (line.split("=") for line in printed.split()))


def build(tools, program, work):
    _, start = start_code(tools, ",".join([hex(TEXT)] * 9))
    program_at = (TEXT + len(start) + 3) // 4 * 4
    (work / "program.s").write_text("\n".join(program.lines) + "\n")
    run(["clang", "--target=thumbv8m.main-none-eabi", "-mcpu=cortex-m33", "-c", "program.s", "-o", "program.o"],
        cwd=work)
    run(["ld.lld", f"-Ttext={program_at:#x}", "-e", "app::f1", "program.o", "-o", "program.elf"], cwd=work)
    run(["llvm-objcopy", "-O", "binary", "--only-section=.text", "program.elf", "text"], cwd=work)
    printed = run(["llvm-nm", "program.elf"], cwd=work)
    symbols = {name: int(value, 16) for value, _, name in (line.split() for line in printed.splitlines())}
    code = (work / "text").read_bytes()

    def text(start):
        return start + bytes(program_at - TEXT - len(start)) + code

    places = lay_out(tools, work, text(start), symbols["app::fault"])
    assert places["text"] == TEXT, places
    settings = ",".join(hex(n) for n in [places["stack_top"], places["load"], places["data"], places["data"] + 5,
                                          places["bss"], places["bss"] + 8, symbols["app::f1"], symbols["app::hook"],
                                          symbols["app::mask"]])
    at, start = start_code(tools, settings)
    assert at[-1] <= program_at, (at, program_at)
    assert lay_out(tools, work, text(start), symbols["app::fault"]) == places
    program.start = at

    lines = ["directory /work", "producer gdb.py"] + [f"file {name}" for name in FILES]
    lines.append(f"start {TEXT:#x} {settings} 0 1 1")
    for name, (file, line, column), outermost in program.functions:
        lines.append(f"function {name} {symbols[name]:#x} {file} {line} {column}" + (" outermost" if outermost else ""))
        for owner, start, end, effect, position in program.ops:
            if owner == name:
                where = "" if position is None else " {} {} {}".format(*position)
                lines.append(f"op {symbols[start]:#x} {symbols[end]:#x} {effect}{where}")
    (work / "description").write_text("\n".join(lines) + "\n")
    run([str(tools.debug), str(work / "image.elf"), str(work / "description"), str(work / "debug.elf")])
    return symbols


def expected_lines(program, symbols):
    """For each op's start: the position of the last op up to it that has one, or its function's.
    The start code has only its own."""
    lines = {address: (FILES[0], 1, 1) for address in program.start[:-1]}
    current, owner_now = None, None
    positions = {name: position for name, position, _ in program.functions}
    for owner, start, _, _, position in program.ops:
        if owner != owner_now:
            owner_now, current = owner, positions[owner]
        current = position or current
        lines[symbols[start]] = (FILES[current[0]], current[1], current[2])
    return lines


def symbolize(work, addresses):
    printed = run(["llvm-symbolizer", "--obj=debug.elf", "--output-style=JSON"] + [hex(a) for a in addresses],
                  cwd=work)
    found = {}
    for entry in (entry for line in printed.splitlines() for entry in json.loads(line)):
        frame = entry["Symbol"][0]
        found[int(entry["Address"], 16)] = (frame["FunctionName"], frame["FileName"], frame["Line"], frame["Column"])
    return found


def free_port():
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


def debug(tools, work, program, symbols):
    port = free_port()
    qemu = subprocess.Popen([tools.qemu, "-M", "mps2-an505", "-nographic", "-monitor", "none", "-serial", "none",
                             "-S", "-gdb", f"tcp:127.0.0.1:{port}", "-kernel", "image.elf"], cwd=work)
    try:
        names = [name for name, _, _ in program.functions]
        script = GDB_SCRIPT.format(elf=work / "debug.elf", port=port, names=json.dumps(names), limit=20000,
                                   done=program.start[WFI], out=work / "steps.json")
        (work / "steps.py").write_text(script)
        subprocess.run([tools.gdb, "-nx", "-batch", "-x", str(work / "steps.py")], cwd=work, check=True,
                       capture_output=True, text=True, timeout=600)
    finally:
        qemu.kill()
        qemu.wait()
    return json.loads((work / "steps.json").read_text())


def check(program, symbols, recorded, symbolized):
    problems = []
    starts = expected_lines(program, symbols)
    owner_of = {}
    for k, (start, end) in enumerate(zip(program.start, program.start[1:])):
        for address in range(start, end, 2):
            owner_of[address] = "rattle::start" if k < PANIC else "rattle::panic"
    for owner, start, end, _, _ in program.ops:
        for address in range(symbols[start], symbols[end], 2):
            owner_of[address] = owner
    for address, (file, line, column) in starts.items():
        if symbolized[address] != (owner_of[address], f"/work/{file}", line, column):
            problems.append(f"llvm-symbolizer at {address:#x}: {symbolized[address]}, not {(file, line, column)}")

    ends = {owner: symbols[end] for owner, start, end, effect, _ in program.ops if effect == "fp_is_sp"}
    for name, places in recorded["places"].items():
        if name in ends and places != [hex(ends[name])]:
            problems.append(f"break {name} goes to {places}, not after the prologue at {ends[name]:#x}")

    calls = {symbols[label] for label in program.calls} | {program.start[k + 1] - 4 for k in START_CALLS}
    returns = {symbols[label] + 12 for label in program.returns}
    stack = []
    for k, step in enumerate(recorded["steps"]):
        frames = step["frames"]
        pc, sp, fp = frames[0][1], frames[0][2], frames[0][3]
        expected = [[owner_of.get(pc), pc, sp, fp]] + [list(frame) for frame in reversed(stack)]
        if frames != expected:
            problems.append(f"step {k} at {pc:#x}: GDB's frames {frames}, not {expected}")
        line = starts.get(pc)
        if line is not None and step["line"] != [f"/work/{line[0]}", line[1]] and step["line"] != [line[0], line[1]]:
            problems.append(f"step {k} at {pc:#x}: GDB's line {step['line']}, not {line}")
        if pc in calls:
            stack.append((owner_of[pc], pc + 4, sp + 4, fp))
        elif pc in returns:
            stack.pop()
        if len(problems) > 20:
            break
    return problems, len(recorded["steps"])


def one(tools, rng, work):
    program = generate(rng)
    symbols = build(tools, program, work)
    run(["llvm-dwarfdump", "--verify", "debug.elf"], cwd=work)
    symbolized = symbolize(work, expected_lines(program, symbols).keys())
    recorded = debug(tools, work, program, symbols)
    if recorded["steps"][-1]["frames"][0][1] != program.start[WFI]:
        return [f"the program didn't reach its end in {len(recorded['steps'])} steps"], len(recorded["steps"])
    return check(program, symbols, recorded, symbolized)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--tools", required=True, type=Path, help="bazel-bin/compiler/backend/link/baremetal")
    parser.add_argument("--qemu", default="qemu-system-arm")
    parser.add_argument("--gdb", default="gdb-multiarch")
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int, default=10)
    parser.add_argument("--keep", type=Path, help="a folder to keep each program's files in")
    args = parser.parse_args()
    tools = args.tools.resolve()
    args.image = tools / "tests/tool/baremetal_image"
    args.start = tools / "start/tests/tool/start_code"
    args.debug = tools / "debug/tests/tool/baremetal_debug"
    rng = random.Random(args.seed)
    failed = 0
    for k in range(args.count):
        with tempfile.TemporaryDirectory() as folder:
            work = Path(folder)
            if args.keep:
                work = args.keep / f"program-{k}"
                work.mkdir(parents=True, exist_ok=True)
            problems, steps = one(args, rng, work)
        if problems:
            failed += 1
            print(f"program {k}:", *problems[:10], sep="\n  ", file=sys.stderr)
        else:
            print(f"program {k}: {steps} steps agree")
    print(f"{args.count - failed} of {args.count} programs passed")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
