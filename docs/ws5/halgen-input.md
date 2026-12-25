# The HAL generator's input

Week 2, task 6 of the WS5 plan: which register-skeleton fields the generator (`tools/halgen`, decision 9) needs from WS3, and the schema it reads. Agreed with WS3 on 20 Dec (below). The schema is [halgen-input.schema.json](halgen-input.schema.json).

## What the generator makes

For each modelled register of a peripheral, the generator writes:

- a Rattle accessor on the peripheral's handle (a linear zero-sized token, DESIGN.md §3), one volatile access at a constant address, whose `ensures io` names that one device event (the exact half of [mmio-contracts.md](mmio-contracts.md));
- an `Acts` lemma for each write, and a `Shows` lemma for each read, proved against WS3's machine for the peripheral (the abstract half);
- typed field values where the register has them, such as `Mode::Output` for MODER;
- a token type for each erratum overlay that touches the peripheral ([errata-tokens.md](errata-tokens.md)).

Drivers are written by hand on top, as [`Pins.antt`](../../rattle/library/chips/stm32h5/model/src/Pins.antt) is.

**Status (21 Dec).** The generator is [`halgen.py`](../../rattle/library/hal/generator/halgen.py). It writes the number layer for GPIO, RCC, USART2/3 and ADC1 ([`chips/stm32h5/registers`](../../rattle/library/chips/stm32h5/registers/README.md)): base addresses, the offsets of the registers the model answers, the field enums, a reader and a writer per field or field family, and the value to write for a write-only effect or a flag that a write of 1 clears (such a flag's register gets no read-modify-write writers), proved through [`hal::bits`](../../rattle/library/hal/src/bits.rt) and the lemmas of [`Field.antt`](../../rattle/library/hal/model/src/Field.antt). It also writes the accessors ([`chips/stm32h5/access`](../../rattle/library/chips/stm32h5/access/README.md)), each one call of WS1's `device` crate with that call's device event as its contract, and their proofs. The first drivers are in [`chips/stm32h5/drivers`](../../rattle/library/chips/stm32h5/drivers/README.md). Errata tokens come with the first peripheral that has an erratum (USART).

## The input: WS3's `registers.json`, and four additions

The generator reads WS3's `chip-model/chips/<chip>/desc/registers.json` as it is: ST's SVD with `overrides.json` applied. It uses these fields, all of which are already there:

| Level | Fields |
|---|---|
| Chip | `device`, `version`, `source.sha256` (written into each generated file, so a diff shows which SVD it came from) |
| Peripheral | `name`, `group` (instances of one group share one generated module, such as GPIOA to GPIOI), `base`, `size`, `interrupts` |
| Register | `name`, `offset`, `size`, `access`, `reset`, `resetMask`, `alternateOf` |
| Field | `name`, `lsb`, `width`, `access`, `write` |

The bits that no field covers are reserved. The generator derives them, and a write must keep them at their reset value (RM0481's "must be kept at reset value"), which becomes a precondition. That needs nothing new.

It needs four more things, which `registers.json` doesn't have yet. Each is optional in the schema, and the generator makes nothing for a register that lacks what it needs, rather than guessing.

1. **Which registers the model owns** (`model` on a register: `owned` or `stuck`). `select.txt` lists peripherals, but inside one some registers are stuck: GPIO's LCKR and SECCFGR, for example. An accessor for a stuck register would fault, so the generator makes none.
2. **Access widths** (`widths` on a peripheral, in bits). WS3's GPIO model is stuck on any access narrower than a word. The accessor uses the widest allowed width, and the generator refuses a field accessor that would need a narrower one.
3. **Effects on other registers** (`effects` on a field). BSRR and BRR change ODR, and a flag's clear register changes its status register. The SVD can't say this, and it is exactly what `Acts` needs. Each effect names the target register and field, and what a 1 does: `set`, `clear` or `toggle`. Set wins over clear where both are written, as for BSRR. Write-only reads are `readsAs` on the field (0 for BSRR).
4. **Field values** (`values` on a field: name and number). The SVD has enumerated values for some fields, and `registers.json` drops them. The generator makes a Rattle enum of them, so a driver writes `Mode::Output`, not `1`.

Since WS3's PR 65 (20 Dec), `model` can also be `readonly` (loads answer, stores are stuck) or `writeonly` (loads are stuck, as for USART's RQR and ICR), and two more keys say what a driver relies on:

5. **Latching registers** (`latches` on a register). A word store and then a word load read back the written bits of its fields, so a read-modify-write keeps the other fields. RCC's enable registers and the USART and ADC configuration registers latch, and a driver changes their shared bits inside a critical section (WS1's `DidMasked`).
6. **Clock gates** (`clocks` on an enable field). The peripherals whose clock the bit gates: with it clear every access to them is stuck, and with it set no load from them is stuck for want of a clock. This is the precondition that a driver's enable step discharges. RCC's kernel-clock and PLL2/3 registers are `readonly`, so drivers keep the reset kernel clocks.

## Errata

The generator also reads a second, small file, `errata.json`, a machine-readable twin of `Stm32h5/Config.lean`'s `Choice` and `Revision.profile`. One entry per overlay choice:

| Field | Example | Use |
|---|---|---|
| `choice` | `rxStopBitGlitch` | The token's name, and the link to the Lean and AnTT overlay |
| `erratum` | `2.16.1` | Traceability (WS6) |
| `peripherals` | `["USART2", "USART3"]` | Which handles carry the token |
| `profile` | `{"A": "never", "Z": "may", "X": "may", "W": "may"}`, by the names in `revisions` | Whether a build's revision set needs the workaround, or gets the evidence free |
| `workaround` | `{"kind": "none"}` | `step` (a driver step: an obligation token), `avoid` (an application rule: a precondition) or `none` |

The revisions and their `revId` come from the same file, so that the generator and the Lean model can't disagree. A test in `chip-model` can check that `errata.json` matches `Config.lean`.

## Agreed with WS3 (20 Dec)

1. The additions go in a new reviewed file, `desc/model.json`, which `regen.sh` merges into `registers.json`. `overrides.json` keeps only corrections to ST's SVD. For each entry of `model.json`, `svd2model` generates a Lean statement (a stuck register's load is stuck, BSRR's BS0 sets OD0 and wins over BR0, and so on), and the build proves it against the model. So a wrong entry fails CI.
2. `errata.json` is emitted from `Config.lean`, which stays the source of truth for revisions and profiles and gains the workaround data. CI diffs the result.
3. The whole chip becomes one WS1 `DeviceMachine`, through WS3's generic bridge, not one machine per peripheral. Its AnTT form is translated from the Lean model. So the generated lemmas are stated over `owns` and `after` of a `DeviceMachine`, as `Acting.antt`'s are, and are proved against stubs like [`Gpio.antt`](../../rattle/library/chips/stm32h5/model/src/Gpio.antt) until the H5 machine is on main.

WS3 does 1 and 2 after the H5 AnTT pipeline. The generator doesn't need them sooner.
