# From a verdict to a flashed STM32H5

What `rattle verdict` states of a chip's program is about its MIR. What the build proves is about a HEX file. These modules join the two in AnTT, for any program:

| File | Has |
|---|---|
| `H5.antt` | `IsImageFor limits crates main handlers hook hex`: the HEX file is an image of the crates' program. It speaks of no claim, so the build can prove it without knowing one ([`link/baremetal/image`](../../../link/baremetal/image/README.md)) |
| | `VerifiedOnTheH5 limits crates main handlers good claim`: on each `good` revision, flashed with any such file, at every point of every run from reset up to the safe-state hook, the crates' MIR may do the same device accesses (`explained`), and they keep the claim and have no device fault (`keeps`) |
| | `on_the_h5` and `on_the_h5_with`: the second from what the verdict states, without and with interrupt handlers |
| `Weaker.antt` | A program that meets a claim meets a weaker one, which is how a claim in any universe gives the two facts that an image needs: the NMI stays quiet, and with no handlers no line is enabled |

## A program's own theorem

`rattle verdict --chip-theorem OnTheChip`, or `chip_theorem = "OnTheChip"` on a `rattle_baremetal_binary` whose `logic` is `//compiler/backend/link/baremetal/verified:verified_logic`, takes two names from the crate's `proofs/OnTheChip.antt`:

- `Statement`, a type for some limits, crates, `main` and handlers, which are the verdict's
- `on_the_chip`, which takes the verdict's theorem to `Statement` for them. That theorem is `IsVerifiedOnEveryCore` if the program has handlers, and `IsVerifiedOnEveryChip` if it has none

The verdict puts `on_the_chip : Statement ..` for its own MIR in the file that AnTT checks, and writes no MIR if AnTT refuses it. So the program's theorem is about the very terms that the MIR file holds, and nobody has to compare them. A theorem that leaves out some handlers is refused.

For a program with no handlers, the crate proves `SuitsTheH5`: its claim enables no line, keeps the NMI quiet and allows no access that faults.

```antt
abbrev pub Statement : CompilationConfig → List CrateCode → FunctionId → List (ℕ × FunctionId) → Type 0
Statement limits crates main handlers =
    VerifiedOnTheH5 limits crates main handlers Unfailing (chip_claim contracts.main-claim tt)

pub on_the_chip : {limits : CompilationConfig} {crates : List CrateCode} {main : FunctionId}
    → IsVerifiedOnEveryChip limits crates main (chip_claim contracts.main-claim)
    → Statement limits crates main []
on_the_chip = on_the_h5 (chip_claim contracts.main-claim tt) λ rev good. record {
  enables_none = no_line;
  calm = calm rev good;
  rules_out_faults = rules_out_faults rev;
}
```

With handlers, it proves what `on_the_h5_with` asks, as [`example_interrupt_h5`](../../../link/baremetal/program/example_interrupt_h5/proofs/OnTheChip.antt) does.
