#!/usr/bin/env python3
"""Inventory of what ties Rattle's backend to x86-64 and Linux.

Walks every Bazel package under rattle/compiler/backend, reads its rattle_library and
antt_library targets, and counts in its .rt and .antt files:

- imports of the x86 crates (any crate named x64_*, the crates under backend/x86, and the AnTT
  libraries of the x86 model: X86, X86User and RattleX86*),
- the x86-64 target value (RattleLanguage.Target.x86_64). The crate attribute
  `#![targets("x86_64-linux")]` is left out: it names the host that the compiler itself runs on,
  not the target that it compiles for,
- the 64-bit word (`2 ^ 64`) and the 2^47 address space (`2 ^ 47`),
- x86 register and instruction names, and Linux names (system calls, futex, vdso, execve).

It then follows the deps between packages, so that a package that names nothing x86 but sits on
an x86 crate shows up as tainted. Run from anywhere:

    docs/backend/inventory.py > docs/backend/x86-inventory.md
    docs/backend/inventory.py --dot > docs/backend/x86-inventory.dot
"""
import argparse
import os
import re
import sys
from collections import defaultdict

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
RATTLE = os.path.join(ROOT, "rattle")
BACKEND = os.path.join(RATTLE, "compiler", "backend")

RULE = re.compile(r"^(rattle_library|antt_library)\(\s*$(.*?)^\)", re.M | re.S)
NAME = re.compile(r'^\s*name\s*=\s*"([^"]+)"', re.M)
DEPS = re.compile(r"^\s*deps\s*=\s*\[(.*?)\]", re.M | re.S)
LABEL = re.compile(r'"(//[^"]+|:[^"]+)"')

PATTERNS = {
    "x86 crates": re.compile(r"\bx64_[a-z_]+\b|^from (X86|X86User|RattleX86[A-Za-z]*)\b", re.M),
    "x86_64 target": re.compile(r"\bx86_64\b"),
    "2^64": re.compile(r"2\s*\^\s*64\b|18446744073709551616|0x1_?0000_?0000_?0000_?0000"),
    "2^47": re.compile(r"2\s*\^\s*47\b"),
    "x86 registers": re.compile(r"\b(Rax|Rbx|Rcx|Rdx|Rsi|Rdi|Rbp|Rsp|R8|R9|R10|R11|R12|R13|R14|R15|Rip|Xmm\d+|Ymm\d+|Zmm\d+)\b"),
    "Linux": re.compile(r"\b(syscall|Syscall|system_call|futex|vdso|execve|mmap|munmap|mremap|Linux|linux)\b"),
}
COLUMNS = list(PATTERNS)
HOST = re.compile(r'#!\[targets\("x86_64-linux"\)\]')


def label_of(pkg, target):
    return f"//{pkg}:{target}" if target != os.path.basename(pkg) else f"//{pkg}"


def normalise(label, pkg):
    if label.startswith(":"):
        return f"//{pkg}{label}" if label[1:] != os.path.basename(pkg) else f"//{pkg}"
    if ":" in label:
        path, target = label[2:].split(":", 1)
        return f"//{path}" if target == os.path.basename(path) else label
    return label


def sources(directory):
    """The .rt and .antt files of a package: its folder, minus nested packages."""
    out = []
    for dirpath, dirnames, filenames in os.walk(directory):
        if dirpath != directory and "BUILD.bazel" in filenames:
            dirnames[:] = []
            continue
        dirnames[:] = [d for d in dirnames if d not in ("tests",) or dirpath != directory]
        for f in filenames:
            if f.endswith((".rt", ".antt")):
                out.append(os.path.join(dirpath, f))
    return out


def scan():
    packages = {}
    for dirpath, dirnames, filenames in os.walk(BACKEND):
        dirnames.sort()
        if "BUILD.bazel" not in filenames:
            continue
        pkg = os.path.relpath(dirpath, RATTLE)
        text = open(os.path.join(dirpath, "BUILD.bazel")).read()
        rules = []
        for kind, body in RULE.findall(text):
            name = NAME.search(body)
            deps = DEPS.search(body)
            if not name:
                continue
            rules.append((kind, name.group(1),
                          [normalise(l, pkg) for l in LABEL.findall(deps.group(1))] if deps else []))
        if not rules:
            continue
        files = sources(dirpath)
        counts = defaultdict(int)
        hit_files = defaultdict(int)
        lines = 0
        for path in files:
            try:
                body = open(path, encoding="utf-8").read()
            except UnicodeDecodeError:
                continue
            lines += body.count("\n")
            body = HOST.sub("", body)
            for column, pattern in PATTERNS.items():
                n = len(pattern.findall(body))
                counts[column] += n
                hit_files[column] += 1 if n else 0
        for kind, name, deps in rules:
            packages[label_of(pkg, name)] = {
                "pkg": pkg, "kind": kind, "name": name, "deps": deps, "files": len(files),
                "lines": lines, "counts": dict(counts), "hit_files": dict(hit_files),
            }
    return packages


def classify(packages):
    """direct: the package itself names x86 or Linux; tainted: one of its deps is direct or tainted."""
    direct = {l for l, p in packages.items()
              if p["counts"].get("x86 crates", 0) or p["counts"].get("x86_64 target", 0)
              or p["counts"].get("x86 registers", 0) or p["pkg"].startswith("compiler/backend/x86")}
    state = {}

    def visit(label, stack=()):
        if label in state:
            return state[label]
        if label in stack:
            return "generic"
        p = packages.get(label)
        if p is None:
            return "outside"
        if label in direct:
            state[label] = "x86"
            return "x86"
        result = "generic"
        for d in p["deps"]:
            if visit(d, stack + (label,)) in ("x86", "tainted"):
                result = "tainted"
        state[label] = result
        return result

    for label in packages:
        visit(label)
    return state


def area(pkg):
    parts = pkg.split("/")[2:]
    if parts[:2] in (["codegen", "baseline"], ["codegen", "common"], ["codegen", "quick"], ["codegen", "optimizing"]):
        return "/".join(parts[:2])
    if parts[:1] == ["refinement"] and len(parts) > 1:
        return "/".join(parts[:2])
    return parts[0] if parts else "."


def markdown(packages, state):
    out = []
    w = out.append
    w("# What ties the backend to x86-64 and Linux")
    w("")
    w("Generated by [`inventory.py`](inventory.py) from `rattle/compiler/backend`. Do not edit by hand;")
    w("run `docs/backend/inventory.py > docs/backend/x86-inventory.md` after an upstream merge.")
    w("")
    w("A package is **x86** if it names an x86 crate, the `x86_64` target or an x86 register, or lives")
    w("under `backend/x86`. It is **tainted** if it names none of them but depends, through its Bazel")
    w("deps, on an x86 or tainted package. **Generic** packages are neither. Counts are occurrences in")
    w("the package's own `.rt` and `.antt` files (its `tests/` folder left out); lines count both kinds.")
    w("The crate attribute `#![targets(\"x86_64-linux\")]` is not counted: it names the host that the")
    w("compiler runs on, which stays x86-64 Linux, not the target that the compiler emits code for.")
    w("")
    by_area = defaultdict(list)
    for label, p in packages.items():
        by_area[area(p["pkg"])].append(label)
    w("## By area")
    w("")
    w("| Area | Packages | Lines | x86 | tainted | generic | `2^64` | `2^47` | x86 registers | Linux |")
    w("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
    totals = defaultdict(int)
    for a in sorted(by_area):
        labels = by_area[a]
        seen_pkgs = {}
        for l in labels:
            seen_pkgs.setdefault(packages[l]["pkg"], packages[l])
        lines = sum(p["lines"] for p in seen_pkgs.values())
        c = lambda col: sum(p["counts"].get(col, 0) for p in seen_pkgs.values())
        k = lambda s: sum(1 for l in labels if state[l] == s)
        row = [len(labels), lines, k("x86"), k("tainted"), k("generic"), c("2^64"), c("2^47"), c("x86 registers"), c("Linux")]
        for i, v in enumerate(row):
            totals[i] += v
        w(f"| `{a}` | " + " | ".join(str(v) for v in row) + " |")
    w("| **all** | " + " | ".join(f"**{totals[i]}**" for i in range(9)) + " |")
    w("")
    w("## Generic packages")
    w("")
    w("These name nothing x86 and sit on nothing x86. They are the first candidates to keep as they are.")
    w("")
    for l in sorted(l for l in packages if state[l] == "generic"):
        p = packages[l]
        notes = []
        if p["counts"].get("2^64"):
            notes.append(f"`2^64` ×{p['counts']['2^64']}")
        if p["counts"].get("Linux"):
            notes.append(f"Linux ×{p['counts']['Linux']}")
        w(f"- `{l}` ({p['lines']} lines)" + (": " + ", ".join(notes) if notes else ""))
    w("")
    w("## Every package")
    w("")
    w("| Package | Kind | State | Lines | " + " | ".join(COLUMNS) + " | x86 or tainted deps |")
    w("|---|---|---|---:|" + "---:|" * len(COLUMNS) + "---|")
    for l in sorted(packages):
        p = packages[l]
        bad = [d for d in p["deps"] if state.get(d) in ("x86", "tainted")]
        shown = ", ".join(f"`{d.replace('//compiler/backend/', '')}`" for d in bad[:4])
        if len(bad) > 4:
            shown += f", +{len(bad) - 4}"
        cells = " | ".join(str(p["counts"].get(c, 0)) for c in COLUMNS)
        w(f"| `{l.replace('//compiler/backend/', '')}` | {p['kind'].split('_')[0]} | {state[l]} | {p['lines']} | {cells} | {shown} |")
    w("")
    return "\n".join(out)


def dot(packages, state):
    colour = {"x86": "#e8a0a0", "tainted": "#f0d090", "generic": "#a0d0a0"}
    out = ["digraph backend {", "  rankdir=LR;", "  node [shape=box, style=filled, fontsize=10];"]
    for l, p in sorted(packages.items()):
        out.append(f'  "{l}" [fillcolor="{colour[state[l]]}"];')
    for l, p in sorted(packages.items()):
        for d in p["deps"]:
            if d in packages:
                out.append(f'  "{l}" -> "{d}";')
    out.append("}")
    return "\n".join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--dot", action="store_true", help="print the dependency graph in Graphviz form")
    args = parser.parse_args()
    packages = scan()
    state = classify(packages)
    sys.stdout.write((dot if args.dot else markdown)(packages, state) + "\n")


if __name__ == "__main__":
    main()
