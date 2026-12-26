# From the crates to the chip

`image` makes the image and the Intel HEX file of a program with its code in flash, with or without interrupt handlers. It declares the crates' items, specializes the program, loads the functions, assembles them, checks the statics and writes the file. Its contract (`IsBuilt`) is proved, so each step gets the results of the ones before it. The caller's `Plan` says how to lay the image out, and nothing in it is trusted: a plan that doesn't fit gets no image.

`flashed_verified` (`specs/Theorem.antt`) is about that file. If the verdict's program meets its claim (`IsVerifiedBareMetal`), then on an STM32H5 flashed with the file, at every point of every run from reset up to the safe-state hook:

- the crates' own MIR has a run with the same device accesses (`IsExplained`), though the build compiled the specializer's functions
- those accesses meet the claim (`KeepsClaim`)

That theorem is for a program with no handlers. `flashed_verified_on_core` is for any handlers, from the verdict on the runs of a core that takes interrupts (`IsVerifiedOnCore`). It says the same with that core's runs of the crates' MIR (`IsExplainedOnCore`). `flashed_verified_on_every_core` starts from what `rattle verdict` states of a program with handlers before a chip is picked (`IsVerifiedOnEveryCore`), which gives both of that theorem's premises about MIR.

Their other premises:

| Premise | Of | From |
|---|---|---|
| `IsBuilt` | Both | `image` |
| `ChipFits` | Both | The caller: the chip that it named has the H563's flash and SRAM, and a vector table of at most 146 entries after the first word |
| The claim allows no trace that leaves the NMI raised | Both | The caller. `ChipThumb.Nmi`'s `never_nmi` proves it of silicon revisions X and W |
| The claim allows no trace that enables a line | `flashed_verified` | The caller, since the program has no handlers |
| `ReturnsUnmasked`: each handler returns with interrupts unmasked, in every run of the crates' MIR on the core | `flashed_verified_on_core` | `IsVerifiedOnEveryCore` |
| `HandlesAll`: the program has a handler for each line that its claim lets it enable, and `RulesOutFaults`: none of the accesses that the claim allows faults | `flashed_verified_on_every_core` | The caller. [`Premises.antt`](../../../refinement/baremetal/built/README.md) proves both for a program that enables one line |

`image_verified` and `image_verified_on_core` say the same of the steps' results, before there is a file. They come from `specialize` ([`specialized/`](../specialized/README.md)), `load` ([`items/`](../items/README.md)), `assemble` ([`made/`](../made/README.md)) and `check` ([`statics/`](../statics/README.md)).

The logic is `made`'s and what a verdict says of a specialized program ([`refinement/baremetal/specialized`](../../../refinement/baremetal/specialized/README.md)).

## From the verdict, and to the board

`is_image_for` (`specs/Image.antt`) says what `image` proves of the HEX file without this crate's types: the file is an image of the crates' program (`IsImageFor`). Two theorems about the same terms meet there:

- A program's own theorem, `VerifiedOnTheH5`, starts from what `rattle verdict` states and speaks of every HEX file that is an image of its crates. `rattle verdict --chip-theorem` has AnTT check it for the MIR that the verdict writes, in the verdict's own file ([`refinement/baremetal/flashed`](../../../refinement/baremetal/flashed/README.md)).
- The tool that writes the HEX file has a verdict: the bytes that it read are the verdict's files, and those that it wrote are an image of the program in them ([`image/`](../image/README.md)).

What stays trusted between them is that the tool ran on the files which the verdict wrote.

## Open

- Handlers that aren't plain `#[total]` functions. `rattle verdict` states `IsVerifiedOnEveryCore` only when every handler is one, with no `requires`, ghosts or IO.
- The ELF file. `write_elf` is proved to hold the image, but the build then adds symbols and DWARF to it.
- Programs with their code in SRAM (`Code::Sram`), which have no theorem.

## Checking it

```
bazel run //compiler/backend/link/baremetal/verified:link_baremetal_verified.dev
bazel test //compiler/backend/link/baremetal/verified:link_baremetal_verified_test
```
