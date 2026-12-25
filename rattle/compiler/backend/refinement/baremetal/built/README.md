# The chip theorem for what `rattle build` makes

`build_of` is the chip theorem's `Build` ([`interrupted`](../interrupted/README.md)) for what the
build makes ([`made`](../made/README.md)). `Parts.antt` splits that theorem's `Facts` into four
parts, each what one layer proves, and `built_explained` is the theorem from the four:

| Part | Fields | From |
|---|---|---|
| `CodeFacts` | `covers`, `code`, `only`, the four routines' code, `no_overflow`, `hook_off_code` | the core's driver and the laid-out `.text` |
| `StartFacts` | `layout`, `start_code` | the linker's layout and the start code |
| `VerdictFacts` | `plain_program`, `on_target`, `on_nvic`, `raises`, `never_faults`, `no_nmi`, `row`, the four routines' arguments, `unmasks` | the chip, and the verdict on MIR |
| `LineFacts` | `has_lines`, `hook_off_veneers`, `has_room` | the vector table, the veneers and the stack bound |

- **Proved:** `facts`, which puts the four parts together, and `built_explained`.
- **Proved** (`Start.antt`): `start_facts`, the `StartFacts` part from `made`'s `Linked`, what the
  linker's crates give of what the build makes, from `StaticsLinked`, what the statics need of the
  chip's memory, and from `CodeFacts.mask_code` for `mask_interrupts`' bytes.
  `Placed` comes from `lay_text`'s start code (`laid`, restated): each op's expansion lies in `.text`
  at its address, which is even. `Layout`, `Fits`, `Grants`, `Flashed` and the rest of `Laid` come
  from `lay_out`'s image (`LaidOut`, with `read_only` restated) and the H563's flash and SRAM. It
  rests on no axiom but `lem`.
- **Proved:** `LineFacts`, as `line_facts` (`Lines.antt`), from `Table`: what the linker writes for each
  line with a handler (its vector, its veneer's bytes, where the veneer is and branches to, that the
  hook comes after it) and `8 + Σ (68 + need)` over those lines as `main`'s spare. `has_room` holds
  whatever priorities the program sets, because no line is active twice (`Room.antt`).
- **Proved** (`Premises.antt`): what the verdict on a program with handlers asks of its claim on the
  STM32H5 (`HandlesAll` and `RulesOutFaults`), for a program that enables line 5 and makes it pending,
  as [`example_interrupt`](../../../link/baremetal/program/example_interrupt/src/main.rt) does.
  [`example_interrupt_h5`](../../../link/baremetal/program/example_interrupt_h5/proofs/OnTheChip.antt)
  applies it to the claim that the compiler generates.
  `nvic_only` rules out device faults for any program whose only accesses are of the NVIC's registers.
  No program can raise the NMI on silicon revisions X and W (`ChipThumb.Nmi`).
- **Open:** the other parts, for the first image: a program with no handlers; and `Table` for what
  the linker writes.
