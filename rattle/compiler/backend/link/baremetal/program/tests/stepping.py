#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Steps through `example_stepping` in GDB, on QEMU's mps2-an505.

It runs the program three times: with `next` from the start of `main` to its end, with `step`, and with
breakpoints in functions that were inlined and in one that wasn't. At each stop the whole backtrace, as
functions and lines, has to be the one that a reader of `example_stepping/src` expects. Of the library,
which the program calls through macros, only the names are checked. `llvm-dwarfdump --verify` has to pass
too.

    bazel build //compiler/backend/link/baremetal/program/example_stepping
    python3 stepping.py bazel-bin/compiler/backend/link/baremetal/program/example_stepping/example_stepping.elf

Needs llvm-dwarfdump, qemu-system-arm (7.0 or later) and gdb-multiarch with Python. Run it from the
folder that holds `compiler/`, or GDB won't show the source.
"""

import argparse
import json
import socket
import subprocess
import sys
import tempfile
from pathlib import Path

CRATE = "example_stepping::"

GDB_SCRIPT = r'''
import gdb, json
gdb.execute("set pagination off")
gdb.execute("set confirm off")
gdb.execute("target remote :{port}")

def stack():
    frames, frame = [], gdb.newest_frame()
    while frame is not None and frame.name() != "rattle::start":
        frames.append([frame.name(), frame.find_sal().line])
        frame = frame.older()
    return frames

def stops(command):
    """Where each `command` stops, until `main` has returned."""
    found = [stack()]
    while len(found) < 1000:
        gdb.execute(command, to_string=True)
        if not any(name == "{crate}main" for name, _ in stack()):
            return found
        found.append(stack())
    raise gdb.GdbError("main doesn't return")

def start():
    gdb.execute("delete")
    gdb.execute("monitor system_reset")
    gdb.execute("maintenance flush register-cache")
    gdb.Breakpoint("{crate}main", temporary=True)
    # The start code calls this once `main` has returned, and then never stops.
    gdb.Breakpoint("rattle::mask_interrupts")
    gdb.execute("continue", to_string=True)

start()
found = {{"next": stops("next")}}
start()
found["step"] = stops("step")
start()
for name in ["mix", "larger", "shapes::area"]:
    gdb.Breakpoint("{crate}" + name)
found["break"] = []
for _ in range(3):
    gdb.execute("continue", to_string=True)
    found["break"].append(stack())
gdb.execute("delete")
gdb.Breakpoint("{crate}mix", temporary=True)
gdb.execute("continue", to_string=True)
gdb.execute("finish", to_string=True)
found["finish"] = [stack()]
with open("{out}", "w") as out:
    json.dump(found, out)
gdb.execute("kill")
'''

ROUND = [34, 35, 36, 37, 38, 39, 40, 41]


def mix(call, rounds):
    """`mix`, called from this line of `main`. GDB stops at the line of its `fn` too, since it doesn't know
    how the prologue makes its frame."""
    lines = [31, 32, 33] + ROUND * rounds + [34, 43, 44, 45, 46]
    return [f"mix:{line} main:{call}" for line in lines]


EXPECTED = {
    # `most` is 3, so the first `Shape` is made, and the `else` isn't run.
    "next": [f"main:{line}" for line in [49, 50, 51, 52, 53, 54, 58, 59, 60, 61, 62, 63]],
    "step": ["main:49", "main:50"] + mix(50, 2)
    + ["main:51", "larger:23 main:51", "larger:24 main:51", "main:52", "main:53", "main:54", "main:58"]
    + ["shapes::area:13 main:58", "shapes::area:16 main:58", "shapes::area:17 main:58", "main:59"] + mix(59, 3)
    + ["main:60"] + mix(60, 3) + ["main:61", "main:62", "main:63"],
    "break": ["mix:32 main:50", "larger:23 main:51", "shapes::area:13 main:58"],
    "finish": ["main:59"],
}

# What `step` goes into in the library.
LIBRARY = ["load", "store", "partial_cmp", "wrapping_add", "wrapping_mul"]


def shown(stack):
    return " ".join(f"{name.removeprefix(CRATE)}:{line}" for name, line in stack)


def stops_in_program(stacks):
    """The stops outside the library, without those that only come back to where the one before was."""
    found, library = [], set()
    for stack in stacks:
        if not stack[0][0].startswith(CRATE):
            library.add(stack[0][0].split("::")[-1])
            continue
        if not found or found[-1] != shown(stack):
            found.append(shown(stack))
    return found, library


def free_port():
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


def debug(args, work):
    port = free_port()
    qemu = subprocess.Popen([args.qemu, "-M", "mps2-an505", "-nographic", "-monitor", "none", "-serial", "none",
                             "-S", "-gdb", f"tcp:127.0.0.1:{port}", "-kernel", str(args.elf)])
    try:
        script, out = work / "steps.py", work / "stops.json"
        script.write_text(GDB_SCRIPT.format(port=port, crate=CRATE, out=out))
        done = subprocess.run([args.gdb, "-nx", "-batch", "-x", str(script), str(args.elf)], stdin=subprocess.DEVNULL,
                              capture_output=True, text=True, timeout=60)
        if not out.exists():
            sys.exit(f"GDB failed:\n{done.stdout[-2000:]}{done.stderr[-2000:]}")
        return json.loads(out.read_text())
    finally:
        qemu.kill()
        qemu.wait()


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("elf", type=Path)
    parser.add_argument("--qemu", default="qemu-system-arm")
    parser.add_argument("--gdb", default="gdb-multiarch")
    args = parser.parse_args()
    verified = subprocess.run(["llvm-dwarfdump", "--verify", str(args.elf)], capture_output=True, text=True)
    if verified.returncode != 0:
        sys.exit(f"llvm-dwarfdump --verify failed:\n{verified.stdout}{verified.stderr}")
    with tempfile.TemporaryDirectory() as folder:
        recorded = debug(args, Path(folder))

    failed = False
    for name, expected in EXPECTED.items():
        found, library = stops_in_program(recorded[name])
        if name == "step" and library != set(LIBRARY):
            failed = True
            print(f"step goes into {sorted(library)} in the library, not {LIBRARY}")
        if found == expected:
            print(f"{name}: {len(recorded[name])} stops agree")
            continue
        failed = True
        k = next((k for k, (a, b) in enumerate(zip(found, expected)) if a != b), min(len(found), len(expected)))
        print(f"{name}: stop {k} is {found[k:k + 5]}, not {expected[k:k + 5]}")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
