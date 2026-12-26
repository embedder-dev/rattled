import json
from dataclasses import dataclass
from pathlib import Path

PROFILES = Path(__file__).resolve().parent.parent / "format" / "profiles"


@dataclass(frozen=True)
class Profile:
    name: str
    code_slot_base: int
    code_slot_size: int
    code_base: int
    data_base: int
    data_size: int
    sp: int
    max_code_halfwords: int
    apsr_mask: int
    fill: int
    end_marker: int
    watchdog_cycles: int


def load(name: str = "armv8m-main/v0") -> Profile:
    path = PROFILES / (name.replace("/", "-") + ".json")
    raw = json.loads(path.read_text())
    if raw["profile"] != name:
        raise ValueError(f"{path} names profile {raw['profile']}, not {name}")
    return Profile(
        name=name,
        code_slot_base=int(raw["code_slot"]["base"], 16),
        code_slot_size=raw["code_slot"]["size"],
        code_base=int(raw["code_base"], 16),
        data_base=int(raw["data"]["base"], 16),
        data_size=raw["data"]["size"],
        sp=int(raw["sp"], 16),
        max_code_halfwords=raw["max_code_halfwords"],
        apsr_mask=int(raw["apsr_mask"], 16),
        fill=int(raw["code_slot"]["fill"], 16),
        end_marker=int(raw["end_marker"], 16),
        watchdog_cycles=raw["watchdog_cycles"],
    )
