"""CMSIS-SVD to chip-model register descriptions.

    python3 svd2model.py json DEVICE.svd --select select.txt [--overrides o.json] -o desc.json
    python3 svd2model.py lean desc.json --namespace Stm32h5.Desc -o Registers.lean
    python3 svd2model.py model desc.json --model model.json -o desc.json
    python3 svd2model.py claims desc.json --namespace Stm32h5.Desc -o Model.lean

`json` reads the SVD, keeps the peripherals named in the selection file, and writes the reviewed
data file. `lean` writes Lean from that file. The data file is what an engineer reviews against
the reference manual and commits; the Lean is generated from it, and CI checks that it is current.

`model` merges a reviewed model description into the data file: what the chip model does that the
SVD can't say (which registers it answers, access widths, what a write does to other registers,
what write-only fields read as, named field values). `claims` writes each of those statements as
a `Chip.Desc.Claim`, for the chip's proofs to show against its model.

Handles the parts of CMSIS-SVD 1.3 that chips use: `derivedFrom` on peripherals, clusters and
registers; `dim`, `dimIncrement` and `dimIndex` arrays and lists; clusters; register properties
(size, access, resetValue, resetMask) inherited from device, peripheral and cluster; interrupts;
fields given by bitOffset/bitWidth, lsb/msb or bitRange; `modifiedWriteValues`, `readAction`
and `writeConstraint`-free access types; enumerated values.
"""

from __future__ import annotations

import argparse
import copy
import hashlib
import json
import re
import sys
import xml.etree.ElementTree as ET
from pathlib import Path

PROPS = ("size", "access", "resetValue", "resetMask")
ACCESS = {"read-only", "write-only", "read-write", "writeOnce", "read-writeOnce"}
WRITES = {"oneToClear", "oneToSet", "oneToToggle", "zeroToClear", "zeroToSet", "zeroToToggle",
          "clear", "set", "modify"}
READS = {"clear", "set", "modify", "modifyExternal"}


class SvdError(Exception):
    pass


def num(text: str | None) -> int | None:
    if text is None:
        return None
    t = text.strip().lower().replace("_", "")
    if t.startswith("#"):
        if "x" in t:
            raise SvdError(f"don't-care bits are not supported: {text}")
        return int(t[1:], 2)
    if t.startswith("0b"):
        return int(t[2:], 2)
    return int(t, 0)


def text(el: ET.Element, tag: str) -> str | None:
    c = el.find(tag)
    return c.text.strip() if c is not None and c.text is not None else None


def props(el: ET.Element, inherited: dict) -> dict:
    out = dict(inherited)
    for p in PROPS:
        v = text(el, p)
        if v is not None:
            out[p] = v if p == "access" else num(v)
    return out


def merge_derived(el: ET.Element, base: ET.Element) -> ET.Element:
    """`el` with every child of `base` that `el` does not give itself."""
    out = copy.deepcopy(base)
    out.attrib.pop("derivedFrom", None)
    mine = {c.tag for c in el}
    for c in list(out):
        if c.tag in mine:
            out.remove(c)
    for c in el:
        out.append(copy.deepcopy(c))
    return out


def dim_names(el: ET.Element) -> list[tuple[str, int]]:
    """The (name, offset step index) of each element of an array, or one entry for a plain one."""
    dim = num(text(el, "dim"))
    name = text(el, "name") or ""
    if dim is None:
        return [(name, 0)]
    index = text(el, "dimIndex")
    if index is None:
        idx = [str(i) for i in range(dim)]
    elif re.fullmatch(r"\d+-\d+", index):
        a, b = map(int, index.split("-"))
        idx = [str(i) for i in range(a, b + 1)]
    elif re.fullmatch(r"[A-Z]-[A-Z]", index):
        idx = [chr(c) for c in range(ord(index[0]), ord(index[2]) + 1)]
    else:
        idx = [s.strip() for s in index.split(",")]
    if len(idx) != dim:
        raise SvdError(f"{name}: dimIndex has {len(idx)} entries for dim {dim}")
    if "[%s]" in name:
        return [(name.replace("[%s]", f"{i}"), k) for k, i in enumerate(idx)]
    return [(name.replace("%s", i), k) for k, i in enumerate(idx)]


def field_bits(f: ET.Element) -> tuple[int, int]:
    if text(f, "bitOffset") is not None:
        return num(text(f, "bitOffset")), num(text(f, "bitWidth") or "1")
    if text(f, "lsb") is not None:
        lsb, msb = num(text(f, "lsb")), num(text(f, "msb"))
        return lsb, msb - lsb + 1
    r = text(f, "bitRange")
    m = re.fullmatch(r"\[(\d+):(\d+)\]", r or "")
    if not m:
        raise SvdError(f"field {text(f, 'name')} has no bit position")
    msb, lsb = int(m.group(1)), int(m.group(2))
    return lsb, msb - lsb + 1


def read_fields(reg: ET.Element, reg_access: str | None, values: bool) -> list[dict]:
    out = []
    fs = reg.find("fields")
    by_name = {}
    for f in (fs if fs is not None else []):
        if f.get("derivedFrom"):
            f = merge_derived(f, by_name[f.get("derivedFrom")])
        by_name[text(f, "name")] = f
        lsb, width = field_bits(f)
        for name, _ in dim_names(f):
            entry = {"name": name, "lsb": lsb, "width": width,
                     "access": text(f, "access") or reg_access or "read-write"}
            mw, ra = text(f, "modifiedWriteValues"), text(f, "readAction")
            if mw and mw != "modify":
                if mw not in WRITES:
                    raise SvdError(f"{name}: unknown modifiedWriteValues {mw}")
                entry["write"] = mw
            if ra:
                if ra not in READS:
                    raise SvdError(f"{name}: unknown readAction {ra}")
                entry["read"] = ra
            enum = []
            for ev in (f.iter("enumeratedValue") if values else []):
                v = text(ev, "value")
                if v is None or "x" in v.lower().lstrip("0x#"):
                    continue
                enum.append({"name": text(ev, "name"), "value": num(v)})
            if enum:
                entry["values"] = enum
            out.append(entry)
            if text(f, "dim") is not None:
                lsb += num(text(f, "dimIncrement"))
    out.sort(key=lambda e: e["lsb"])
    for a, b in zip(out, out[1:]):
        if a["lsb"] + a["width"] > b["lsb"]:
            raise SvdError(f"fields {a['name']} and {b['name']} overlap")
    return out


def read_registers(parent: ET.Element, inherited: dict, offset: int, prefix: str,
                   values: bool = False) -> list[dict]:
    out = []
    regs_by_name: dict[str, ET.Element] = {}
    for el in list(parent):
        if el.tag not in ("register", "cluster"):
            continue
        if el.get("derivedFrom"):
            src = regs_by_name.get(el.get("derivedFrom"))
            if src is None:
                raise SvdError(f"{text(el, 'name')}: derivedFrom {el.get('derivedFrom')} not found")
            el = merge_derived(el, src)
        regs_by_name[text(el, "name")] = el
        pr = props(el, inherited)
        base = offset + num(text(el, "addressOffset"))
        step = num(text(el, "dimIncrement")) or 0
        for name, k in dim_names(el):
            at = base + k * step
            if el.tag == "cluster":
                out += read_registers(el, pr, at, f"{prefix}{name}_", values)
                continue
            if pr.get("access") is not None and pr["access"] not in ACCESS:
                raise SvdError(f"{name}: unknown access {pr['access']}")
            entry = {"name": prefix + name, "offset": at, "size": pr.get("size", 32),
                     "access": pr.get("access", "read-write"),
                     "reset": pr.get("resetValue", 0), "resetMask": pr.get("resetMask", 0xFFFFFFFF),
                     "fields": read_fields(el, pr.get("access"), values)}
            if text(el, "readAction"):
                entry["read"] = text(el, "readAction")
            if text(el, "alternateRegister"):
                entry["alternateOf"] = text(el, "alternateRegister")
            out.append(entry)
    out.sort(key=lambda r: r["offset"])
    return out


def read_device(path: Path, values: bool = False) -> dict:
    root = ET.parse(path).getroot()
    dev = props(root, {})
    cpu = root.find("cpu")
    peripherals: dict[str, ET.Element] = {}
    out = []
    for p in root.iter("peripheral"):
        name = text(p, "name")
        if p.get("derivedFrom"):
            p = merge_derived(p, peripherals[p.get("derivedFrom")])
        peripherals[name] = p
        pr = props(p, dev)
        regs = p.find("registers")
        out.append({
            "name": name,
            "group": text(p, "groupName"),
            "base": num(text(p, "baseAddress")),
            "size": max((num(text(b, "offset")) + num(text(b, "size"))
                         for b in p.findall("addressBlock")), default=0),
            "interrupts": sorted(({"name": text(i, "name"), "line": num(text(i, "value"))}
                                  for i in p.findall("interrupt")), key=lambda i: i["line"]),
            "registers": read_registers(regs, pr, 0, "", values) if regs is not None else [],
        })
    return {
        "device": text(root, "name"),
        "version": text(root, "version"),
        "cpu": {"name": text(cpu, "name"), "nvicPrioBits": num(text(cpu, "nvicPrioBits")),
                "fpu": text(cpu, "fpuPresent") == "true",
                "mpu": text(cpu, "mpuPresent") == "true"} if cpu is not None else None,
        "peripherals": out,
    }


def apply_overrides(desc: dict, overrides: dict) -> None:
    """Reviewed corrections: {"PERIPH": {"REG": {"FIELD": {"write": "oneToClear"}, ...}}}."""
    periph = {p["name"]: p for p in desc["peripherals"]}
    for pname, regs in overrides.items():
        if pname.startswith("_"):
            continue
        p = periph[pname]
        rmap = {r["name"]: r for r in p["registers"]}
        for rname, fields in regs.items():
            r = rmap[rname]
            fmap = {f["name"]: f for f in r["fields"]}
            for fname, change in fields.items():
                if fname == "_why":
                    continue
                if fname == "_register":
                    r.update(change)
                else:
                    fmap[fname].update(change)


def select(desc: dict, names: list[str]) -> dict:
    periph = {p["name"]: p for p in desc["peripherals"]}
    missing = [n for n in names if n not in periph]
    if missing:
        raise SvdError(f"not in the SVD: {', '.join(missing)}")
    return {**desc, "peripherals": [periph[n] for n in names]}


def dump(desc: dict) -> str:
    """JSON with one field per line, so that a review diff shows each change on its own line."""
    head = {k: v for k, v in desc.items() if k != "peripherals"}
    out = ["{"]
    for k, v in head.items():
        out.append(f" {json.dumps(k)}: {json.dumps(v)},")
    out.append(' "peripherals": [')
    for i, p in enumerate(desc["peripherals"]):
        ph = {k: v for k, v in p.items() if k != "registers"}
        out.append("  {" + json.dumps(ph)[1:-1] + ', "registers": [')
        for j, r in enumerate(p["registers"]):
            rh = {k: v for k, v in r.items() if k != "fields"}
            out.append("   {" + json.dumps(rh)[1:-1] + ', "fields": [')
            for k, f in enumerate(r["fields"]):
                out.append("    " + json.dumps(f) + ("," if k + 1 < len(r["fields"]) else ""))
            out.append("   ]}" + ("," if j + 1 < len(p["registers"]) else ""))
        out.append("  ]}" + ("," if i + 1 < len(desc["peripherals"]) else ""))
    out.append(" ]")
    out.append("}")
    return "\n".join(out) + "\n"


MODEL_KEYS = {"peripheral": ("widths",), "register": ("model", "latches"),
              "field": ("readsAs", "effects", "values", "clocks")}
MODELS = {"owned": "owned", "stuck": "stuck", "readonly": "readOnly", "writeonly": "writeOnly"}


def short_name(name: str) -> str:
    """A register's name without its peripheral's prefix: GPIOA_MODER and GPIO_MODER are MODER."""
    head, sep, rest = name.partition("_")
    return rest if sep and rest else name


def substitute(value, n: str):
    if isinstance(value, str):
        return value.replace("{n}", n)
    if isinstance(value, list):
        return [substitute(v, n) for v in value]
    if isinstance(value, dict):
        return {k: substitute(v, n) for k, v in value.items()}
    return value


def check_keys(where: str, change: dict, allowed: tuple[str, ...]) -> None:
    extra = set(change) - set(allowed)
    if extra:
        raise SvdError(f"{where}: unknown keys {', '.join(sorted(extra))} (allowed: {', '.join(allowed)})")


def apply_model(desc: dict, model: dict) -> None:
    """Replaces the model additions in `desc` with those of `model`, a map from a peripheral's
    name or group to its additions: `_peripheral`, then each register by its short name with
    `_register` and its fields. A field key may hold `{n}`, which matches a number and stands for
    it in the field's additions, as in BS{n} setting ODR's OD{n}."""
    for p in desc["peripherals"]:
        for k in MODEL_KEYS["peripheral"]:
            p.pop(k, None)
        for r in p["registers"]:
            for k in MODEL_KEYS["register"]:
                r.pop(k, None)
            for f in r["fields"]:
                for k in MODEL_KEYS["field"]:
                    f.pop(k, None)
    for key, regs in model.items():
        if key.startswith("_"):
            continue
        targets = [p for p in desc["peripherals"] if key in (p["name"], p.get("group"))]
        if not targets:
            raise SvdError(f"model.json: no peripheral or group {key}")
        for rname in regs:
            if not rname.startswith("_") and not any(short_name(r["name"]) == rname
                                                     for p in targets for r in p["registers"]):
                raise SvdError(f"model.json: {key} has no register {rname}")
        for p in targets:
            change = regs.get("_peripheral", {})
            check_keys(f"{key}._peripheral", change, MODEL_KEYS["peripheral"])
            p.update(change)
            byshort = {short_name(r["name"]): r for r in p["registers"]}
            for rname, fields in regs.items():
                if rname.startswith("_") or rname not in byshort:
                    continue
                r = byshort[rname]
                for fkey, fchange in fields.items():
                    if fkey == "_why":
                        continue
                    if fkey == "_register":
                        check_keys(f"{key}.{rname}._register", fchange, MODEL_KEYS["register"])
                        if fchange.get("model", "owned") not in MODELS:
                            raise SvdError(f"model.json: {r['name']} has unknown model {fchange['model']}")
                        if fchange.get("latches"):
                            latched_mask(r)
                        r.update(fchange)
                        continue
                    check_keys(f"{key}.{rname}.{fkey}", fchange, MODEL_KEYS["field"])
                    pattern = re.compile("^" + re.escape(fkey).replace(r"\{n\}", r"(\d+)") + "$")
                    hits = 0
                    for f in r["fields"]:
                        m = pattern.match(f["name"])
                        if not m:
                            continue
                        hits += 1
                        this = substitute(fchange, m.group(1)) if m.groups() else copy.deepcopy(fchange)
                        for e in this.get("effects", []):
                            if e["register"] not in byshort:
                                raise SvdError(f"model.json: {p['name']} has no register {e['register']}")
                            target = byshort[e["register"]]
                            if not any(g["name"] == e["field"] for g in target["fields"]):
                                raise SvdError(f"model.json: {target['name']} has no field {e['field']}")
                            e["register"] = target["name"]
                        for c in this.get("clocks", []):
                            if f["width"] != 1:
                                raise SvdError(f"model.json: {r['name']}.{f['name']} is no clock enable bit")
                            if not any(q["name"] == c for q in desc["peripherals"]):
                                raise SvdError(f"model.json: {r['name']}.{f['name']} clocks no peripheral {c}")
                        for v in this.get("values", []):
                            if v["value"] >= 2 ** f["width"]:
                                raise SvdError(f"model.json: {r['name']}.{f['name']} can't hold {v['value']}")
                        f.update(this)
                    if not hits:
                        raise SvdError(f"model.json: {r['name']} has no field {fkey}")


def latched_mask(r: dict) -> int:
    """The bits of a register whose fields all take what is written."""
    mask = 0
    for f in r["fields"]:
        if f["access"] == "read-only" or f.get("write", "modify") != "modify":
            raise SvdError(f"model.json: {r['name']}.{f['name']} doesn't take what is written, so {r['name']} can't latch")
        mask |= (2 ** f["width"] - 1) << f["lsb"]
    return mask


def to_claims(desc: dict, namespace: str) -> str:
    """Each model addition of the data file as a `Chip.Desc.Claim`."""
    claims = []
    bases = {p["name"]: p for p in desc["peripherals"]}
    for p in desc["peripherals"]:
        regs = {r["name"]: r for r in p["registers"]}
        for r in p["registers"]:
            addr = p["base"] + r["offset"]
            if "widths" in p:
                claims.append(f".widths 0x{addr:08X} [{', '.join(str(w) for w in p['widths'])}]")
            if "model" in r:
                claims.append(f".{MODELS[r['model']]} 0x{addr:08X}")
            if r.get("latches"):
                claims.append(f".latches 0x{addr:08X} 0x{latched_mask(r):08X}")
            for f in r["fields"]:
                for c in f.get("clocks", []):
                    q = bases[c]
                    claims.append(f".gates 0x{addr:08X} {f['lsb']} 0x{q['base']:08X} 0x{q['base'] + q['size']:08X}")
                if "readsAs" in f:
                    claims.append(f".readsAs 0x{addr:08X} {f['lsb']} {f['width']} {f['readsAs']}")
                for e in f.get("effects", []):
                    target = regs[e["register"]]
                    dst = next(g for g in target["fields"] if g["name"] == e["field"])
                    if f["width"] != 1 or dst["width"] != 1:
                        raise SvdError(f"{r['name']}.{f['name']}: an effect joins two one-bit fields")
                    beaten = []
                    if not e.get("wins", True):
                        beaten = [g["lsb"] for g in r["fields"] for o in g.get("effects", [])
                                  if (o["register"], o["field"]) == (e["register"], e["field"])
                                  and o["does"] != e["does"] and o.get("wins", False)]
                    claims.append(f".effect 0x{addr:08X} {f['lsb']} 0x{p['base'] + target['offset']:08X} "
                                  f"{dst['lsb']} .{e['does']} [{', '.join(str(b) for b in beaten)}]")
    lines = ["module", "", "public import Chip.Desc.Claim", "",
             f"/-! What the model description of the {desc['device']} says about its platform, generated by",
             "`chip-model/tools/svd2model` from the reviewed data file beside this module. Do not edit;",
             "change `desc/model.json` and run the generator. -/", "",
             "@[expose] public section", f"namespace {namespace}", "open Chip.Desc", "",
             "def claims : List Claim := ["]
    lines += [f"  {c}," for c in claims[:-1]] + ([f"  {claims[-1]}"] if claims else [])
    lines += ["]", "", f"end {namespace}", ""]
    return "\n".join(lines)


def lean_ident(name: str) -> str:
    s = re.sub(r"[^A-Za-z0-9_]", "_", name)
    return s if s[0].isalpha() else "r" + s


LEAN_ACCESS = {"read-only": "readOnly", "write-only": "writeOnly", "read-write": "readWrite",
               "writeOnce": "writeOnce", "read-writeOnce": "readWriteOnce"}


def short_names(p: dict) -> dict:
    """Register names without the peripheral's prefix (PWR_VOSCR is VOSCR in namespace PWR), where
    that keeps them distinct and valid."""
    def short(name: str) -> str:
        head, sep, rest = name.partition("_")
        return lean_ident(rest) if sep and rest and rest[0].isalpha() else lean_ident(name)
    names = {r["name"]: short(r["name"]) for r in p["registers"]}
    if len(set(names.values())) < len(names):
        names = {r["name"]: lean_ident(r["name"]) for r in p["registers"]}
    return names


def to_lean(desc: dict, namespace: str) -> str:
    """Each peripheral is a namespace with one definition per register and per field, and the
    register's address, so a model or a proof names them directly; `<peripheral> : Peripheral`
    lists them."""
    def field(f: dict) -> str:
        parts = [f'name := "{f["name"]}"', f"lsb := {f['lsb']}", f"width := {f['width']}",
                 f"access := .{LEAN_ACCESS[f['access']]}"]
        if "write" in f:
            parts.append(f"write := .{f['write']}")
        if "read" in f:
            parts.append(f"read := .{f['read']}")
        return "{ " + ", ".join(parts) + " }"

    lines = ["module", "", "public import Chip.Desc.Register", "",
             f"/-! Register descriptions of the {desc['device']}, generated by",
             "`chip-model/tools/svd2model` from the reviewed data file beside this module. Do not edit;",
             "change the data file and run the generator. -/", "",
             "@[expose] public section", f"namespace {namespace}", "open Chip.Desc", ""]
    for p in desc["peripherals"]:
        ns = lean_ident(p["name"])
        names = short_names(p)
        lines.append(f"namespace {ns}")
        lines.append("")
        for r in p["registers"]:
            rn = names[r["name"]]
            fields = []
            for f in r["fields"]:
                fn = lean_ident(f["name"])
                if fn == "addr":
                    fn = "addr_"
                fields.append(f"{rn}.{fn}")
                lines.append(f"def {rn}.{fn} : Field := {field(f)}")
            lines.append(f"def {rn}.addr : Nat := 0x{p['base'] + r['offset']:08X}")
            lines.append(f"def {rn} : Register where")
            lines.append(f'  name := "{r["name"]}"')
            lines.append(f"  offset := 0x{r['offset']:03X}")
            lines.append(f"  size := {r['size']}")
            lines.append(f"  access := .{LEAN_ACCESS[r['access']]}")
            lines.append(f"  reset := 0x{r['reset']:08X}")
            lines.append(f"  resetMask := 0x{r['resetMask']:08X}")
            lines.append(f"  fields := [{', '.join(fields)}]")
            lines.append("")
        lines.append(f"end {ns}")
        lines.append("")
        lines.append(f"/-- {p['name']} at 0x{p['base']:08X}. -/")
        lines.append(f"def {ns.lower()} : Peripheral where")
        lines.append(f'  name := "{p["name"]}"')
        lines.append(f"  base := 0x{p['base']:08X}")
        lines.append(f"  size := 0x{p['size']:X}")
        irq = ", ".join(f'("{i["name"]}", {i["line"]})' for i in p["interrupts"])
        lines.append(f"  interrupts := [{irq}]")
        regs = ", ".join(f"{ns}.{names[r['name']]}" for r in p["registers"])
        lines.append(f"  registers := [{regs}]")
        lines.append("")
    names = ", ".join(lean_ident(p["name"]).lower() for p in desc["peripherals"])
    lines += ["/-- Every peripheral described here. -/", f"def all : List Peripheral := [{names}]", "",
              f"end {namespace}", ""]
    return "\n".join(lines)


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    j = sub.add_parser("json")
    j.add_argument("svd", type=Path)
    j.add_argument("--select", type=Path, required=True)
    j.add_argument("--overrides", type=Path)
    j.add_argument("--values", action="store_true", help="keep enumerated values")
    j.add_argument("--source", help="where the SVD came from, recorded in the data file")
    j.add_argument("-o", "--out", type=Path, required=True)
    lean = sub.add_parser("lean")
    lean.add_argument("desc", type=Path)
    lean.add_argument("--namespace", required=True)
    lean.add_argument("-o", "--out", type=Path, required=True)
    mo = sub.add_parser("model")
    mo.add_argument("desc", type=Path)
    mo.add_argument("--model", type=Path, required=True)
    mo.add_argument("-o", "--out", type=Path, required=True)
    cl = sub.add_parser("claims")
    cl.add_argument("desc", type=Path)
    cl.add_argument("--namespace", required=True)
    cl.add_argument("-o", "--out", type=Path, required=True)
    args = ap.parse_args(argv)
    try:
        if args.cmd == "json":
            names = [ln.split("#")[0].strip() for ln in args.select.read_text().splitlines()]
            desc = select(read_device(args.svd, args.values), [n for n in names if n])
            if args.overrides:
                apply_overrides(desc, json.loads(args.overrides.read_text()))
            desc["source"] = {"file": args.svd.name, "sha256": hashlib.sha256(args.svd.read_bytes()).hexdigest()}
            if args.source:
                desc["source"]["from"] = args.source
            args.out.write_text(dump(desc))
        elif args.cmd == "model":
            desc = json.loads(args.desc.read_text())
            apply_model(desc, json.loads(args.model.read_text()))
            args.out.write_text(dump(desc))
        elif args.cmd == "claims":
            args.out.write_text(to_claims(json.loads(args.desc.read_text()), args.namespace))
        else:
            args.out.write_text(to_lean(json.loads(args.desc.read_text()), args.namespace))
    except SvdError as err:
        print(f"svd2model: {err}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
