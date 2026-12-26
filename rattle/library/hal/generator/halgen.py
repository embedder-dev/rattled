#!/usr/bin/env python3
"""Writes a chip's register layer from its description (docs/hal/halgen-input.md).

    python3 library/hal/generator/halgen.py CONFIG [--check]

CONFIG is a chip's halgen.json. The numbers crate goes in CONFIG's folder: src/<module>.rt and
specs/<Module>.antt for each group, and src/lib.rt and specs/Lib.antt. With `access` in CONFIG, the access
crate goes in its folder: src/<module>.rt with an accessor per register, proofs/<Module>.antt with their
proofs, and src/lib.rt, specs/Lib.antt and proofs/Lib.antt. With --check it writes nothing, and fails if a
file differs from what it would write.

For each group it makes the base addresses of its instances, the offsets of the registers that the model
owns, an enum for each field family that has values, and for each field family that repeats per index (NAME0,
NAME1, ... at evenly spaced bits) a reader and a writer over the register's value, through `hal::bits`. A
write-only family with effects gets the value that a write of one bit of it is. A register that the model
doesn't own, or that lacks `model`, gets nothing, and so does a family whose layout isn't even.

A group that the chip's description doesn't cover yet may say in `assume` what the model does with its registers
(their `model`, and the peripheral's `_peripheral` widths), as model.json would. The chip traces then have to
show that the model takes the accesses; the description wins where it has an entry.

The access crate is apart because its functions make device calls: they are partial, and a program for a
host can't link them, while the numbers stay total and run anywhere.
"""

import hashlib
import json
import re
import sys
from dataclasses import dataclass
from pathlib import Path

WORD = 32


@dataclass
class Family:
    register: str
    prefix: str
    count: int
    first: int
    step: int
    start: int
    width: int
    access: str
    values: list
    effects: list
    reads_as: int | None
    model: str = "owned"
    single: bool = False
    clocks: tuple = ()


READS = ("owned", "readonly")
WRITES = ("owned", "writeonly")


def assume(peripheral, group, assumed):
    """The peripheral with what `assumed` says the model does, for a group that model.json doesn't
    describe yet: `_peripheral`'s widths, and each listed register's `model`. A register that already has one
    keeps it, so the description wins once it covers the group."""
    if not assumed:
        return peripheral
    known = {short(r["name"], group) for r in peripheral["registers"]}
    missing = sorted(set(assumed) - known - {"_peripheral"})
    if missing:
        sys.exit(f"halgen: {peripheral['name']} has no register {', '.join(missing)}")
    widths = assumed.get("_peripheral", {}).get("widths")
    return dict(
        peripheral,
        widths=peripheral.get("widths") or widths,
        registers=[
            dict(r, model=r.get("model") or assumed.get(short(r["name"], group))) for r in peripheral["registers"]
        ],
    )


def short(register, group):
    """GPIOA_MODER and GPIO_MODER are both MODER."""
    return register.split("_", 1)[1] if "_" in register else register


def families(register, group):
    """The field families of a register: NAME{n} fields at lsb = start + step * (n - first)."""
    grouped = {}
    for f in register.get("fields", []):
        m = re.fullmatch(r"([A-Z]+?)(\d+)", f["name"])
        if not m:
            continue
        grouped.setdefault(m.group(1), []).append((int(m.group(2)), f))
    found = []
    for prefix, members in grouped.items():
        members.sort(key=lambda it: it[0])
        numbers = [n for n, _ in members]
        fields = [f for _, f in members]
        first = numbers[0]
        if numbers != list(range(first, first + len(numbers))) or len(members) < 2:
            continue
        width = fields[0]["width"]
        step = fields[1]["lsb"] - fields[0]["lsb"]
        start = fields[0]["lsb"]
        same = ("width", "access", "values", "readsAs")
        if step < width or any(
            f["lsb"] != start + step * i or any(f.get(k) != fields[0].get(k) for k in same)
            for i, f in enumerate(fields)
        ):
            continue
        effects = [[dict(e, field=re.sub(r"\d+$", "", e["field"])) for e in f.get("effects", [])] for f in fields]
        same_pin = all(e["field"].endswith(str(n)) for n, f in members for e in f.get("effects", []))
        if same_pin and all(e == effects[0] for e in effects):
            found.append(
                Family(
                    register=short(register["name"], group),
                    prefix=prefix,
                    count=len(fields),
                    first=first,
                    step=step,
                    start=start,
                    width=width,
                    access=fields[0]["access"],
                    values=fields[0].get("values", []),
                    effects=effects[0],
                    reads_as=fields[0].get("readsAs"),
                    model=register.get("model", "owned"),
                )
            )
    return found


def singles(register, group, names=None):
    """Each field of a register on its own, or only those in `names`."""
    found = []
    for f in register.get("fields", []):
        if names is not None and f["name"] not in names:
            continue
        found.append(
            Family(
                register=short(register["name"], group),
                prefix=f["name"],
                count=1,
                first=0,
                step=0,
                start=f["lsb"],
                width=f["width"],
                access=f["access"],
                values=f.get("values", []),
                effects=f.get("effects", []),
                reads_as=f.get("readsAs"),
                model=register.get("model", "owned"),
                single=True,
                clocks=tuple(f.get("clocks", [])),
            )
        )
    return found


def camel(name):
    return "".join(part.capitalize() for part in name.lower().split("_"))


def snake(name):
    return re.sub(r"(?<!^)(?=[A-Z])", "_", name).lower()


def grouped(term):
    return f"({term})" if " " in term else term


def lsb_of(family, index="n"):
    """The family's lsb for `index`, as Rattle and as AnTT."""
    if family.single:
        return str(family.start)
    offset = family.first
    index = index if offset == 0 else f"({index} - {offset})"
    scaled = index if family.step == 1 else f"{family.step} * {index}"
    if family.start:
        scaled = f"{family.start} + {scaled}"
    return scaled


def index_bounds(family, index="n"):
    if family.single:
        return None
    low, high = family.first, family.first + family.count
    return f"{index} < {high}" if low == 0 else f"{low} ≤ {index} × {index} < {high}"


def hexed(n):
    digits = f"{n:08X}"
    return f"0x{digits[:4]}_{digits[4:]}"


class Group:
    def __init__(self, name, settings, peripherals):
        self.name = name
        self.module = settings["module"]
        self.types = settings.get("types", {})
        self.index = settings.get("index", "n")
        wanted = settings.get("instances")
        self.instances = [
            p for p in peripherals if p.get("group") == name and (wanted is None or p["name"] in wanted)
        ]
        if not self.instances:
            sys.exit(f"halgen: no peripheral is in group {name}")
        self.instances = [assume(p, name, settings.get("assume")) for p in self.instances]
        first = self.instances[0]
        layout = lambda p: {short(r["name"], name): (r["offset"], r.get("model")) for r in p["registers"]}
        self.lacking = {}
        for other in self.instances[1:]:
            mine, theirs = layout(first), layout(other)
            if any(k not in mine or mine[k] != v for k, v in theirs.items()):
                sys.exit(f"halgen: {other['name']} has registers that {first['name']} lacks or places elsewhere")
            for k in mine.keys() - theirs.keys():
                self.lacking.setdefault(k, []).append(other["name"])
        if first.get("widths") != [WORD]:
            sys.exit(f"halgen: {name} isn't accessed as words, which this generator needs")
        chosen = settings.get("registers")
        modelled = [r for r in first["registers"] if r.get("model") in READS + WRITES]
        if chosen is not None:
            known = {short(r["name"], name) for r in modelled}
            missing = sorted(set(chosen) - known)
            if missing:
                sys.exit(f"halgen: {name} has no modelled register {', '.join(missing)}")
            modelled = [r for r in modelled if short(r["name"], name) in chosen]
        self.registers = modelled
        self.skipped = [
            short(r["name"], name) for r in first["registers"] if r.get("model") not in READS + WRITES
        ] if chosen is None else []
        self.families = []
        for r in self.registers:
            names = None if chosen is None else chosen[short(r["name"], name)]
            if names == "*" or names is None:
                grouped_fields = families(r, name)
                covered = {f"{f.prefix}{f.first + i}" for f in grouped_fields for i in range(f.count)}
                self.families += grouped_fields
                self.families += [f for f in singles(r, name) if f.prefix not in covered]
            else:
                missing = set(names) - {f["name"] for f in r.get("fields", [])}
                if missing:
                    sys.exit(f"halgen: {r['name']} has no field {', '.join(sorted(missing))}")
                self.families += singles(r, name, set(names))
        self.rename = settings.get("rename", {})
        self.clearing = {
            self.rename.get(short(r["name"], name), short(r["name"], name))
            for r in self.registers
            for f in r.get("fields", [])
            if f["access"] == "read-write"
            and any(e["register"] == r["name"] and e["field"] == f["name"] and e["does"] == "clear"
                    for e in f.get("effects", []))
        }
        for f in self.families:
            f.register = self.rename.get(f.register, f.register)
            f.effects = [dict(e, register=self.rename.get(short(e["register"], name), short(e["register"], name)))
                         for e in f.effects]
        counts = {}
        for f in self.families:
            counts[f.prefix] = counts.get(f.prefix, 0) + 1
        self.unique = {p for p, c in counts.items() if c == 1}

    def function(self, family):
        if family.single:
            return f"{family.register}_{family.prefix}".lower()
        base = family.prefix.lower() if family.prefix in self.unique else f"{family.register}_{family.prefix}".lower()
        return base

    def enum(self, family):
        if not family.values:
            return None
        return self.types.get(family.prefix, camel(family.prefix))

    def rattle(self, source):
        out = [
            f"//! The {self.name} registers of the {source['device']}, as numbers. Generated by",
            "//! `library/hal/generator/halgen.py` from the chip's description",
            f"//! (`chip-model/chips/stm32h5/desc/registers.json`, SVD {source['version']}, sha256 {source['sha256'][:16]}).",
            "//! Don't edit it: change the generator or its input, and run the generator again.",
            "",
            "ghost { from native.Bits use bit_not };",
            "",
            "use hal::bits::{bit, field, with_field};",
            "",
            "// The base address of each instance.",
        ]
        for p in self.instances:
            out.append(f"pub const {p['name']}: u32 = {hexed(p['base'])};")
        out += ["", "// The offset of each register that the model answers."]
        if self.skipped:
            out.append("// Left out because the model is stuck on them: " + ", ".join(self.skipped) + ".")
        for r in self.registers:
            register = short(r["name"], self.name)
            lacking = self.lacking.get(register)
            register = self.rename.get(register, register)
            if lacking:
                out.append(f"/// {', '.join(lacking)} has no {register}.")
            out.append(f"pub const {register}: u32 = 0x{r['offset']:02X};")
        made = set()
        for family in self.families:
            enum = self.enum(family)
            if enum and enum not in made:
                made.add(enum)
                out += self.enum_items(family, enum)
        for family in self.families:
            out += self.family_items(family)
        return "\n".join(out) + "\n"

    def accessors(self):
        """Each answered register's accessors: (name, register, offset, reads), in register order."""
        made = []
        for r in self.registers:
            register = self.rename.get(short(r["name"], self.name), short(r["name"], self.name))
            access = {f["access"] for f in r.get("fields", [])}
            if r.get("model") in READS and access & {"read-write", "read-only"}:
                made.append((f"read_{register.lower()}", register, r["offset"], True))
            if r.get("model") in WRITES and access & {"read-write", "write-only"}:
                made.append((f"write_{register.lower()}", register, r["offset"], False))
        return made

    def access_rattle(self, source, numbers):
        """The accessors' module of the access crate, over the offsets in `numbers`'s module."""
        out = [
            f"//! The {self.name} registers of the {source['device']}, read and written. Generated by",
            "//! `library/hal/generator/halgen.py` with the numbers in",
            f"//! `{numbers}::{self.module}`. Don't edit it: change the generator or its input, and run the generator again.",
            "//!",
            "//! Each accessor is one call of `device`, and its `io` contract is that call's device event, after the",
            "//! caller's. A read gives the word that the register answered.",
            "",
            f"use {numbers}::{self.module};",
        ]
        for name, register, offset, reads in self.accessors():
            address = f"(base + {offset})" if offset else "base"
            requires = [f"    requires {{ base + {offset} < 2 ^ 32 }}"] if offset else []
            rattle_address = f"(base + {self.module}::{register}) as usize" if offset else "base as usize"
            if reads:
                out += ["", f"/// Reads {register} of the instance at `base`: one load of 4 bytes, and no other device access."]
                out += ["#[partial]", f"pub fn {name}(base: u32) -> u32"] + requires
                out += [f"    ensures io {{ specs.Does io.old io.new [ specs.device_read {address} 4 result ] }}"]
                out += [
                    "{",
                    f"    let word = device::read({rattle_address}, 4);",
                    "    if word < -2147483648 || word > 2147483647 {",
                    "        loop {}",
                    "    }",
                    "    (word as i32).cast_unsigned()",
                    "}",
                ]
            else:
                out += ["", f"/// Writes `value` to {register} of the instance at `base`: one store of 4 bytes, and no other device access."]
                out += ["#[partial]", f"pub fn {name}(base: u32, value: u32)"] + requires
                out += [f"    ensures io {{ specs.Does io.old io.new [ specs.device_write {address} 4 value ] }}"]
                out += ["{", f"    device::write({rattle_address}, 4, value as usize);", "}"]
        return "\n".join(out) + "\n"

    def proofs(self, crate):
        """The accessors' io goals, each from the one call that `device` appends."""
        names = [name for name, _, _, _ in self.accessors()]
        module = self.module.capitalize()
        out = [
            f"-- The io goals of src/{self.module}.rt's accessors. Generated by library/hal/generator/halgen.py;",
            "-- don't edit it. Each accessor makes one call of `device`, whose contract is that call.",
            "from RattleGenerated.Prelude use ThisTarget",
            f"mod {module} {{𝓁}} ⦃this_target : ThisTarget⦄ where",
            f"use Rattle.{crate}.crate.needs {{𝓁}} as needs",
            "from Rattle.device.specs use reads_as, writes_as",
        ]
        for name, _, _, reads in self.accessors():
            goal = f"{self.module}-{name}-returns"
            out += ["", f"pub {goal} : needs.{goal}-goal"]
            if reads:
                out += [f"{goal} it = let (made, gave) = it.read-word.ensures.io in record {{ plain = tt; io = rw it.cast_unsigned.ensures.value (reads_as made gave) }}"]
            else:
                out += [f"{goal} it = record {{ plain = tt; io = writes_as it.write.ensures.io.0 }}"]
        return "\n".join(out) + "\n", [f"{self.module}-{n}-returns" for n in names]

    def enum_items(self, family, enum):
        spec = snake(enum)
        full = len(family.values) == 2 ** family.width
        out = [
            "",
            f"/// {family.register}'s {family.prefix if family.single else family.prefix + 'n'}.",
            "#[derive(Clone, Copy, PartialEq, Eq)]",
            f"pub enum {enum} {{",
        ]
        out += [f"    {v['name']}," for v in family.values]
        out += [
            "}",
            "",
            f"impl {enum} {{",
            "    pub fn bits(self) -> u32",
            f"        ensures value {{ result ≡ specs.{self.module}.{spec} self }}",
            f"        ensures range {{ result < {2 ** family.width} }}",
            "    {",
            "        match self {",
        ]
        out += [f"            {enum}::{v['name']} => {v['value']}," for v in family.values]
        out += ["        }", "    }", ""]
        if full:
            out += [
                f"    pub fn from_bits(bits: u32) -> {enum}",
                f"        requires {{ bits < {2 ** family.width} }}",
                f"        ensures {{ specs.{self.module}.{spec} result ≡ bits }}",
                "    {",
                "        match bits {",
            ]
            *init, last = family.values
            out += [f"            {v['value']} => {enum}::{v['name']}," for v in init]
            out += [f"            _ => {enum}::{last['name']},", "        }", "    }", "}"]
        else:
            out += [
                f"    pub fn from_bits(bits: u32) -> Option<{enum}>",
                f"        ensures {{ (it : _) → (result ≡ Some it) ↔ (specs.{self.module}.{spec} it ≡ bits) }}",
                "    {",
                "        match bits {",
            ]
            out += [f"            {v['value']} => Some({enum}::{v['name']})," for v in family.values]
            out += ["            _ => None,", "        }", "    }", "}"]
        return out

    def family_items(self, family):
        name = self.function(family)
        register = family.register.lower()
        lsb = lsb_of(family, self.index)
        width = family.width
        bounds = index_bounds(family, self.index)
        enum = self.enum(family)
        what = family.prefix if family.single else f"{family.prefix}n for `{self.index}`"
        pin = "" if family.single else f", {self.index}: u32"
        clears_itself = any(
            e["register"] == family.register and e["field"] == family.prefix and e["does"] == "clear"
            for e in family.effects
        )
        out = []

        def requires(*parts):
            parts = [p for p in parts if p]
            return [f"    requires {{ {' × '.join(parts)} }}"] if parts else []

        gates = f" Gates the clock of {', '.join(family.clocks)}." if family.clocks else ""
        if family.access in ("read-write", "read-only") and family.model in READS:
            out += ["", f"/// {family.register}'s {what}, in a value of {family.register}.{gates}"]
            spot = f"{register} / 2 ^ {grouped(lsb)} % 2 ^ {width}"
            if enum:
                full = len(family.values) == 2 ** width
                result = enum if full else f"Option<{enum}>"
                spec = f"specs.{self.module}.{snake(enum)}"
                out += [f"pub fn {name}({register}: u32{pin}) -> {result}"] + requires(bounds)
                if full:
                    out.append(f"    ensures {{ {spec} result ≡ {spot} }}")
                else:
                    out.append(f"    ensures {{ (it : _) → (result ≡ Some it) ↔ ({spec} it ≡ {spot}) }}")
                out += ["{", f"    {enum}::from_bits(field({register}, {lsb}, {width}))", "}"]
            elif width == 1:
                out += [f"pub fn {name}({register}: u32{pin}) -> bool"] + requires(bounds)
                out += [
                    f"    ensures {{ result ≡ eqb ({register} / 2 ^ {grouped(lsb)} % 2) 1 }}",
                    "{",
                    f"    field({register}, {lsb}, 1) == 1",
                    "}",
                ]
            else:
                out += [f"pub fn {name}({register}: u32{pin}) -> u32"] + requires(bounds)
                out += [f"    ensures {{ result ≡ {spot} }}", "{", f"    field({register}, {lsb}, {width})", "}"]
        if family.access == "read-write" and family.model in WRITES and clears_itself and width == 1:
            out += ["", f"/// The value of {family.register} whose write clears {what}, and leaves its other bits alone."]
            out += [f"pub fn {name}_of({pin[2:]}) -> u32"] + requires(bounds)
            out += [f"    ensures {{ result ≡ 2 ^ {grouped(lsb)} }}", "{", f"    bit({lsb})", "}"]
        elif family.access == "read-write" and family.model in WRITES and family.register not in self.clearing:
            mask = f"bit_not 32 ((2 ^ {width} - 1) * 2 ^ {grouped(lsb)})"
            out += ["", f"/// A value of {family.register} with {what} set, and its other bits kept.{gates}"]
            if enum:
                spec = f"specs.{self.module}.{snake(enum)}"
                arg, number, call, extra = f"to: {enum}", f"{spec} to", "to.bits()", None
            elif width == 1:
                arg, number, call, extra = "to: bool", "cond to 1 0", "if to { 1 } else { 0 }", None
            else:
                arg, number, call, extra = "to: u32", "to", "to", f"to < {2 ** width}"
            out += [f"pub fn with_{name}({register}: u32{pin}, {arg}) -> u32"] + requires(bounds, extra)
            out += [
                f"    ensures {{ result ≡ bit_or (bit_and {register} ({mask})) ({number} * 2 ^ {grouped(lsb)}) }}",
                "{",
                f"    with_field({register}, {lsb}, {width}, {call})",
                "}",
            ]
        if family.access == "write-only" and width == 1 and family.model in WRITES:
            if family.effects:
                effect = family.effects[0]
                target = short(effect["register"], self.name)
                does = {"set": "sets", "clear": "clears", "toggle": "toggles"}[effect["does"]]
                wins = ", and wins over the other bits that change it" if effect.get("wins") else ""
                field_name = effect["field"] if family.single else f"{effect['field']}n for `{self.index}`"
                out += ["", f"/// The value of {family.register} whose write {does} {target}'s {field_name}{wins}."]
            else:
                out += ["", f"/// The value of {family.register} that writes 1 to {what}."]
            if family.reads_as is not None:
                out.append(f"/// {family.register} reads as {family.reads_as}.")
            out += [f"pub fn {name}_of({pin[2:]}) -> u32"] + requires(bounds)
            out += [f"    ensures {{ result ≡ 2 ^ {grouped(lsb)} }}", "{", f"    bit({lsb})", "}"]
        return out

    def specs(self):
        out = [
            f"-- The numbers of the {self.name} enums. Generated with src/{self.module}.rt by",
            "-- library/hal/generator/halgen.py; don't edit it.",
            "from Prim.Native.Nat use ℕ",
        ]
        enums = []
        seen = set()
        for family in self.families:
            enum = self.enum(family)
            if enum and enum not in seen:
                seen.add(enum)
                enums.append((family, enum))
        if enums:
            names = ", ".join(f"{self.module}-{e} as {e}" for _, e in enums)
            out.append(f"from Rattle.CRATE.types use {names}")
        for family, enum in enums:
            out += ["", f"abbrev pub {snake(enum)} : {enum} → ℕ"]
            out += [f"{snake(enum)} {enum}.{v['name']} = {v['value']}" for v in family.values]
        return "\n".join(out) + "\n"


def generate(config_path):
    config_path = Path(config_path).resolve()
    folder = config_path.parent
    config = json.loads(config_path.read_text())
    registers_path = (folder / config["registers"]).resolve()
    raw = registers_path.read_bytes()
    description = json.loads(raw)
    source = {
        "device": description["device"],
        "version": description["version"],
        "sha256": hashlib.sha256(raw).hexdigest(),
    }
    crate = config["crate"]
    access = config.get("access")
    access_dir = access and access["folder"]
    files = {}
    modules = []
    proved = []
    for name, settings in config["groups"].items():
        group = Group(name, settings, description["peripherals"])
        modules.append(group.module)
        files[f"src/{group.module}.rt"] = group.rattle(source)
        files[f"specs/{group.module.capitalize()}.antt"] = group.specs().replace("Rattle.CRATE.", f"Rattle.{crate}.")
        if access:
            files[f"{access_dir}/src/{group.module}.rt"] = group.access_rattle(source, crate)
            text, goals = group.proofs(access["crate"])
            files[f"{access_dir}/proofs/{group.module.capitalize()}.antt"] = text
            proved.append((group.module.capitalize(), goals))
    files["src/lib.rt"] = (
        f"//! The registers of the {source['device']}, as numbers. Generated by `library/hal/generator/halgen.py`.\n\n#![total]\n\n"
        + "".join(f"pub mod {m};\n" for m in modules)
    )
    files["specs/Lib.antt"] = "".join(
        f"pub mod {m.capitalize()}\npub use Rattle.{crate}.specs.{m.capitalize()} as {m}\n" for m in modules
    )
    if not access:
        return folder, files
    files[f"{access_dir}/src/lib.rt"] = (
        f"//! The registers of the {source['device']}, read and written. Generated by `library/hal/generator/halgen.py`.\n\n"
        + "".join(f"pub mod {m};\n" for m in modules)
    )
    files[f"{access_dir}/specs/Lib.antt"] = (
        "pub from RattleBaremetal.Device use device_read, device_write\npub from RattleBaremetal.Io use Does\n"
    )
    proofs = ["mod proofs {𝓁} where"]
    proofs += [f"pub mod {m}" for m, _ in proved]
    proofs.append("pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic")
    for m, goals in proved:
        if goals:
            proofs.append(f"pub from Rattle.{access['crate']}.crate.proofs.{m} {{𝓁}} use")
            line = "   "
            for i, goal in enumerate(goals):
                piece = f" {goal}" + ("," if i < len(goals) - 1 else "")
                if len(line) + len(piece) > 100:
                    proofs.append(line)
                    line = "   "
                line += piece
            proofs.append(line)
    files[f"{access_dir}/proofs/Lib.antt"] = "\n".join(proofs) + "\n"
    return folder, files


def main(argv):
    if len(argv) not in (2, 3) or (len(argv) == 3 and argv[2] != "--check"):
        sys.exit(__doc__)
    folder, files = generate(argv[1])
    check = len(argv) == 3
    stale = []
    for relative, text in sorted(files.items()):
        path = folder / relative
        if check:
            if not path.exists() or path.read_text() != text:
                stale.append(relative)
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
    if stale:
        sys.exit(f"halgen: out of date in {folder}: {', '.join(stale)}. Run python3 {argv[0]} {argv[1]}")


if __name__ == "__main__":
    main(sys.argv)
