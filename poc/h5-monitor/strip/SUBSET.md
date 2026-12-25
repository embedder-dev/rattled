# The Rust-compatible subset

The monitor's crates are written so that deleting their contracts leaves a Rust crate with the same meaning. `strip.py` deletes the contracts and refuses anything outside the subset, so a crate that strips is in it.

## Deleted

| Rattle | Why it can go |
|---|---|
| `#![total]`, `#[total]`, `#[partial]`, `#[never_panics]`, `#[unconfined]`, `#![targets(..)]` | Marks that only the proof reads |
| `requires`, `ensures`, `total_if`, `panics_only_if`, `always`, `spec`, `canceled`, named or not | Clauses: AnTT text, never run |
| `ghost { .. };`, `ghost name: { .. },`, `ghost name = { .. };` | Imports, invariants and members that only proofs see |
| `prove! { .. };` | A goal, never run |

## Refused

- `unsafe`, `async`, `dyn`, statics, `extern`, `asm fn`, `&pin`, named impls, `Seen`, `Slot` and dialects: Rattle's meaning differs from Rust's, or Rust lacks them.
- Floats: the monitor is integer-only (plan, decision 4).
- `usize` and `isize`: the proof covers 32 and 64 bits, but keeping to fixed widths leaves no doubt.
- `Box`, `Vec`, `String`: the MCU has no heap.
- `loop`, `while` and `for`: v0 has no loops to check, and the monitor's step needs none.
- Derives other than `Clone`, `Copy` and `Drop` (which is deleted), and attributes other than `inline` and `doc`.
- Method calls other than `wrapping_add`, `wrapping_sub` and the crate's own functions.
- `as` to anything but an integer type.

## What stays the same in Rust

The kept code uses integers of fixed width, `bool`, arrays, `Option`, structs, enums without data, `match`, `if`, and calls. Rattle proves that no operator overflows, no index is out of bounds and no division is by zero, so Rust's checks for these never fire: the MCU build keeps `overflow-checks = true`, and its panic handler turns PWM off in case one does. `as` between integers truncates in Rust, and in Rattle each cast has a goal that it fits, so the two agree on every proved cast.

The three-way differential checks this on the vector corpus: the proved Rattle binary, rustc's x86 build of the stripped source, and the same source on the H563.
