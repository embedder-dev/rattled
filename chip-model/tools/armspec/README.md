# armspec: Armv8-M pseudocode to Lean

These scripts translate the pseudocode of the Armv8-M Architecture Reference Manual, DDI0553, into
Lean, so the Cortex-M33 core profile starts from Arm's own definitions instead of a hand
transcription. They read it from either of two sources:

- **The machine-readable bundle** (preferred). Since issue B.z, Arm publishes the manual's pseudocode
  next to the PDF as `Pseudocode_for_Armv8M_combined_*.tar.gz`: one file per shared definition,
  encoding (exact bit layout), decode and operation. `bundle.py` reads it.
- **The PDF.** Issue A.k and earlier come only as a PDF. `extract.py` recovers the pseudocode and
  the encoding diagrams from its layout, which is fragile.

| File | Does |
|---|---|
| `bundle.py` | The machine-readable bundle (tarball or directory) to `spec.json`, with each encoding's pattern, fields and should-be bits |
| `extract.py` | PDF (or `pdftotext -layout` text) to `spec.json`: shared pseudocode found by its `// Name()` + `// ====` banners, and for each instruction its encodings (bit diagram to pattern and fields), decode and operation pseudocode |
| `asl.py` | Parser for the ASL subset the manual uses (indentation blocks, tuples, slices, `case`, `IN`, getters and setters such as `R[n] = value`) |
| `asl2lean.py` | AST to Lean over `lean/ASL/Prelude.lean` |
| `run.py` | Drives the translation for the instructions in `subset.txt` and the shared definitions they use, writes `Generated.lean` and a report |
| `subset.txt` | The integer and fixed-point instructions we need (no floating point), by both issues' headings |
| `overrides.json` | Hand fixes for encodings whose diagram the PDF layout breaks (PDF path only) |
| `lean/ASL/Prelude.lean` | Runtime: values, operators, ASL built-ins, the `ArmSem` interface to machine state, and a toy machine |
| `tests/` | Synthetic fixtures for both sources (not text from Arm), a test of the bundle reader and translator, and an end-to-end test that extracts, translates, builds with Lean and runs the result |

## Use

```
# Issue B.z: documentation-service.arm.com/documentation/ddi0553/bz lists the bundle under resources.
python3 bundle.py Pseudocode_for_Armv8M_combined_eac21.tar.gz -o spec.json
# or, from the PDF:
python3 extract.py DDI0553.pdf -o spec.json            # needs pdftotext (poppler)

python3 run.py spec.json --subset subset.txt -o lean/Armv8m/Generated.lean
cd lean && lake build                                   # Lean 4.33.1, as x86-model pins
tests/test_pipeline.sh                                  # fixture tests
```

`run.py` translates only the shared definitions that the chosen encodings reach; `--all-functions`
translates the whole library.

Read `lean/Armv8m/Generated.lean.report.md` after each run. It lists what failed to parse or
translate, encodings whose diagram needs a check by hand, and every hook into `ArmSem`. The hooks
are what the hand-written model must still supply: the register file `_R`, memory, system-register
fields such as `APSR.N`, and the functions the manual defines only in prose.

## Design

- **Mechanical, so reviewable.** Values are dynamically typed (`Val.bits w v`, `Val.int`, ...), and
  a width mismatch is a runtime `Fault.typeError`, not a Lean type error. Each generated
  definition then reads line by line like the manual. The output is a reference oracle and a first
  draft, not the proof model. The proof model (statically typed, request trees like
  `x86-model`) is tested against it instruction by instruction, much as x86's decoder tables
  derive from XED.
- **Nothing silent.** UNPREDICTABLE and UNDEFINED raise faults, SEE raises `Fault.see`, and
  anything unknown goes through a named hook that the report lists. A name is a local only if the
  code declares it or assigns it whole; a write to a field or a slice of anything else (`UFSR.DIVBYZERO
  = '1'`) and to a top-level variable (`_NextInstrAddr`) is a state hook.
- **ASL as the bundle writes it.** Set ranges (`IN {0..3}`), set patterns in `case`, `/* */`
  comments, constants and enumerations, reference parameters (`bits(N) &vector`, whose new value
  goes back to the caller's variable), and widths that come from the target (`bits(32) x =
  ZeroExtend(y)`). `try`/`catch` parses, but appears only in the fetch-execute loop
  (`TopLevel`, `InstructionExecute`), which the model supplies.
- **Reals** appear in the integer subset only as `RoundTowardsZero(Real(a) / Real(b))` (SDIV,
  UDIV). That pattern becomes exact integer division, and any other use of reals is refused.

## Status

From the bundle of issue B.z (`Pseudocode_for_Armv8M_combined_eac21.tar.gz`, November 2026):

- `bundle.py` reads 437 shared definitions and all 632 encodings. Of the 258 encodings whose
  diagram `extract.py` reads from the A.k PDF, 256 match the bundle bit for bit, fields included;
  the other two (MOV (register) T3 and ORR (register) T2) changed in B.z, where a bit that A.k
  marks should-be-zero must now be 0.
- `run.py` with `subset.txt` translates 353 definitions and encodings, and the result builds with
  `lake build`. Every shared function that the subset reaches parses, MRS T1 and MSR (register) T1
  included. The one function that doesn't translate is `RoundTowardsZero` itself, whose only use
  (`RoundTowardsZero(Real(a) / Real(b))` in SDIV and UDIV) becomes exact integer division.
- B.z is Armv8.1-M. PUSH, POP and the shifts are aliases there (see `subset.txt`), and PACBTI, MVE
  and low-overhead-branch code sits behind `Have...Ext()` checks that a Cortex-M33 machine answers
  with false.

From the PDF of issue A.k (2019): `extract.py` finds 282 shared definitions, 304 instructions and
427 encodings, and reads 288 diagrams with confidence. With `subset.txt`, 52 encodings are skipped
until their diagrams go into `overrides.json`, and CheckPermission, DWT_DataValueMatch and
SecurityCheck still fail to parse, from the PDF layout. The bundle replaces this path for new work. `lean/Test/Real.lean`
runs A.k encodings on a machine set up like the STM32H563 core (ADDS flags, SDIV, SDIV by zero, UDIV,
SDIV with Rd = SP): all 6 pass. To run it, add `[[lean_exe]] name = "real" root = "Test.Real"` to
`lakefile.toml`, then `lake build real && .lake/build/bin/real`.

The synthetic fixture tests (`tests/test_pipeline.sh`) pass.

## Differential tests against QEMU

`lean/Test/M33.lean` is a test machine for the generated code: an `ArmSem` instance set up like a
Cortex-M33 without the Security, FP, MVE or PACBTI extensions (`Have...Ext()` answers false, except
the Main and DSP extensions), with the core registers, the system-register fields the subset
touches, and memory through the chip framework's `Chip.Platform` (`Chip/Machine/Device.lean`),
for now one flat RAM window. `lean/Test/Diff.lean` runs one case per line through it.
`tests/difftest.py` makes the cases, runs them in Lean, then on QEMU's Cortex-M33 (MPS2 AN505)
through its gdb stub (`tests/qemu_m33.py`), and compares the core registers, the flags, the next PC,
the RAM window, and CONTROL, PRIMASK, FAULTMASK, BASEPRI, MSPLIM, PSPLIM and PSP.

```
python3 run.py spec.json --subset subset.txt -o lean/Armv8m/Generated.lean
(cd lean && lake build diff)                            # about 6 minutes on the full subset
python3 tests/difftest.py spec.json --subset subset.txt --lean lean/.lake/build/bin/diff \
    --cases 100 --seed 7 --qemu qemu-system-arm -o report.md      # QEMU 8.2 or later
```

Each case is an encoding of the subset with random fields (register fields mostly R0 to R12;
SYSm mostly a defined special register) and random registers, half of them pointing into the RAM
window. A case that Lean stops (UNPREDICTABLE, UNDEFINED, SEE, an address outside the window, or a
fault such as an unaligned access, which the test machine doesn't take) isn't run on QEMU. WFI, WFE,
SEV, BKPT and SVC are skipped.

On the B.z subset, with 100 cases per encoding and seed 7, 13,603 of 18,100 cases are compared and
none mismatches. Another 25 differ only where the pseudocode makes an UNKNOWN value, which the test
machine sets to zero (22 STMs that store their own base register after writing it back, and 3
MSRs). The rest are 2,110 addresses outside the window, 1,247 UNPREDICTABLE, 487 unaligned
accesses, 359 SEE and 269 UNDEFINED. Every encoding has compared cases.

Running the generated code found translator bugs that the build couldn't: a whole-register setter
such as `LR = x` or `SP = x` became a local variable, `- = _SP(...)` (a call kept only for its
effect) was dropped, a register named like an enumeration member (`MPU_CTRL_S`) was read as one, a
record declared without a value started as a bit vector, and `bits(0)` results (`USAT` to zero
bits) were refused. QEMU's stub can't write the special
registers or IPSR, so the harness restarts QEMU after any case that leaves one set.

`tests/test_pipeline.sh` builds the test machine on the synthetic bundle and checks two cases, so CI
keeps it building without QEMU or Arm's text.

## Licence note

The manual is Arm's copyrighted document, and its Proprietary Notice says no part of it may be
reproduced in any form without Arm's prior written permission. The bundle carries the same notice.
The PDF, the bundle, `spec.json` and the Lean generated from them stay out of the repository and out
of anything published. Before we commit generated code or
open-source the chip model, we need Arm's permission or legal advice; until then, each developer
generates `Generated.lean` locally from their own copy of the manual.
