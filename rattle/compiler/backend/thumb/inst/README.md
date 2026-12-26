# Thumb-2 instructions

The instructions that the Cortex-M plug-in emits, for Armv8-M Mainline (Cortex-M33), with their bytes and a decoder. It is an AnTT library, `RattleThumb`, and mirrors `backend/x86/inst` and `backend/x86/encode`, which are Rattle crates. The encoder that the compiler runs will be a Rattle crate proved equal to `encode` here.

| Module | What it has |
|---|---|
| `Inst` | The instructions: integer data processing (register, modified and plain immediates, shifts), `movw`/`movt`, multiply, divide, `clz`, `rbit`, extends, loads and stores of a byte, halfword or word by an offset up to 4095 or down to 255, `b.w`, `bl`, `b<c>.w`, `bx`, `blx`, `push.w`, `pop.w`, `udf.w`, `yield.w`, `wfi.w` and `nop.w`, and for masking interrupts `cpsid i`, `cpsie i`, `mrs d, primask` and `msr primask, n` |
| `Format` | An instruction's bits as segments, fields and fixed bits, from the lowest up. Packing and unpacking, proved inverse for every format; when two formats can't be confused; decoding by a table |
| `Encode` | One format and builder for each encoding group of the Armv8-M ARM, `encode`, and `decode`, which reads an image's bytes |
| `RoundTrip` | `round_trip`: for every instruction that `encodable` allows, `decode` of its bytes gives it back with its size, whatever bytes follow |

Every instruction is wide (32 bits) except `bx`, `blx` and `cpsid`/`cpsie`, which have no wide form; there are no IT blocks and no literal pools. Floats are out.

## What is proved, and what is tested

- **Proved:** `round_trip`. `antt check` accepts the library with no axiom and no hole, and `antt-core` checks `round_trip` again with the proved kernel:

  ```sh
  export ANTT_CACHE_DIR=$(mktemp -d)
  antt check src
  antt-core --allow-native-ext nat --show RattleThumb.RoundTrip.round_trip $ANTT_CACHE_DIR
  ```

- **Tested:** that the bytes are Arm's. `tests/vectors.py` draws instructions at random, encodes each with a reference encoder in Python, assembles the same text with `llvm-mc -triple thumbv8m.main-none-eabi`, and fails on any difference. It then writes `tests/src/Vectors.antt`, where each case is two theorems proved by `refl`: `encode` gives llvm-mc's bytes, and `decode` gives the instruction back. Checking the `tests` library runs them.

  ```sh
  tests/vectors.py --seed 1 --count 20 --out tests/src/Vectors.antt   # needs llvm-mc
  (cd tests && antt check src)
  ```

## What it doesn't say

- `encodable` asks only what the round trip needs: immediates that fit, and none of the forms that decode as another instruction (`orr` from `pc` is `mov`, `subs` into `pc` is `cmp`, `addw` from `pc` is `adr`). It does not rule out what Arm calls UNPREDICTABLE, such as most uses of `sp` and `pc` as operands. The plug-in's own rules for registers do that.
- `decode` is the inverse of `encode`, not a general Thumb decoder: it reads only this subset, and reads some bytes outside it (such as `ands` into `pc`, which Arm decodes as `tst`) as the instruction with the same fields.
- An immediate is held as its encoded form: `imm12` for ThumbExpandImm, and branch offsets in halfwords. Their meaning belongs to the instruction semantics ([`refinement/armv8m`](../../refinement/armv8m/README.md)).
