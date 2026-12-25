# What flashing an image writes

The bare-metal claim's stand-in for `execve` (`link/specs/Loading.antt`): what a flasher puts in the chip's memory when it programs a bare-metal ELF32 file or an Intel HEX file. [docs/backend/baremetal-image.md](../../../../../../docs/backend/baremetal-image.md) has the layout and the reasons. This library is **trusted**: the claim assumes that flashing works this way, so it is kept small enough to review by reading.

| Module | Says |
|---|---|
| `Runs` | bytes placed from an address on (`Run`), which byte a list of runs places at an address (`placed`), and that no two overlap (`disjoint`) |
| `Elf` | `runs_of_elf`: for an Arm ELF32 executable, each `PT_LOAD` program header's `p_filesz` file bytes at its `p_paddr`. Section headers, symbols and debug data play no part |
| `Hex` | `runs_of_hex`: data records at the current base plus their address. Types 2 and 4 set the base, types 3 and 5 are ignored, and the file has to end with type 1. Checksums and lengths are checked, and anything else is refused |

## Tested, not proved

`tests/images.py` lays out random sections at random addresses, including `.data` whose initial values sit in flash and sections that cross a 64 KiB boundary. It links them with `ld.lld`, writes the HEX file with `llvm-objcopy -O ihex`, and writes `tests/src/Images.antt`. For each image, `refl` proves that both readings place every section's bytes where they were put, and that both agree with a Python reading of the program headers around the sections. It also proves that the runs are disjoint and checks the entry point.

- The committed file has 4 images and 365 probe addresses (`--seed 1 --count 4`). A run with `--seed 5 --count 20` (1,974 probes) passed too.
- Deliberate bugs are caught. Reading `p_vaddr` instead of `p_paddr` fails 4 theorems, ignoring type 4 records fails 4, and a changed byte in a HEX file fails 1.

## Proved against the writer

`lemmas/` (`RattleBaremetalLoadingLemmas`) is proved, not trusted, and kept apart so that this library stays small. It describes the files that `link/baremetal` writes (`elf_file`, and `hex_records` with its `lines`) and proves what this reading makes of them: `elf_file-runs` gives exactly the two runs, and `hex_records-places` reads without error and places the same bytes. Neither uses an axiom. `link/baremetal`'s proofs tie its writers to these descriptions.
