# The Core Machine

The Core Machine (CM) is the small machine between MIR and an instruction set. The shared core lowers MIR to CM ops and proves that once. Each plug-in expands every CM op into its own instructions and proves that they do what the op does. This page fixes the ops and the shape of the plug-in record. The AnTT text is in [`rattle/compiler/backend/codegen/core/machine/`](../../rattle/compiler/backend/codegen/core/machine/README.md).

## Choices

**One image, one address space.** A CM program is not a separate bytecode. CM runs on the plug-in's own image: at each CM op's address the bytes are the encoding of that op's expansion, and a CM step moves the program counter past all of them. So code addresses, return addresses on the stack and function pointers are the same numbers in a CM run and an ISA run, and the two memories can agree byte for byte. This is what lets `Implements` over CM carry over to `Implements` over the ISA with no change to the memory relation.

**CM registers are a view of the ISA's.** A plug-in maps each CM register to one of its own. A CM step says what happens to those registers and to memory. Every other register may change, except the callee-saved ones that the plug-in lists. So an expansion may use its own temporaries (`ip` on Thumb), and the core can't see them.

**No flags.** Baseline always compares right before it branches, sets or selects (`JumpWhen` in `Internal/Codegen.antt`), so CM fuses them: `branch_if`, `set` and `select` take the condition and both operands. Wide additions, which need a carry, are one op on a pair of registers (`alu_pair`). Nothing in CM reads a flag that an earlier op left, so a plug-in may clobber its flags in any expansion.

**The word size is a parameter.** `W` is 32 or 64. Every register holds a number below `2^W`, and every op wraps at `2^W`. A width (8, 16, 32 or 64 bits) is valid when it is at most `W`. Values wider than a word are split into words by the core (M5), not by a plug-in.

**Capabilities pick fallbacks.** A plug-in says which widths it divides natively, whether it counts leading zeros, trailing zeros and set bits, and so on. The core emits a CM op only when the capability says so, and otherwise calls a routine. For the M33 in phase 3: 32-bit divide yes (`SDIV`, `UDIV`), 64-bit divide refused (D7), leading zeros yes (`CLZ`), trailing zeros by `RBIT` and `CLZ`, set bits by a routine. No float, no atomics beyond what `passes/atomics` makes plain (D4).

## Registers

| CM | Used for, in baseline | x86-64 | Armv8-M |
|---|---|---|---|
| `r0` | the accumulator | `rax` | `r0` |
| `r1` | the second operand, shift counts | `rcx` | `r1` |
| `r2` | the high half, remainders | `rdx` | `r2` |
| `r3` | sources of copies | `rsi` | `r3` |
| `r4` | destinations of copies | `rdi` | `r4` |
| `r5` | a spare | `r8` | `r5` |
| `fp` | the frame base | `rbp` | `r7` |
| `sp` | the stack | `rsp` | `sp` |

Arguments and results go by the core's calling convention (`Passes`, `Returns`), which it states over the view and memory. Baseline keeps every value in the frame.

## Ops

| Op | Meaning | Thumb-2 (wide encodings, D6) |
|---|---|---|
| `mov d s` | `d := s` | `MOV.W` |
| `constant d n` | `d := n`, for any `n < 2^W` | `MOVW`, then `MOVT` if `n ≥ 2^16` |
| `address d b k` | `d := b + k`, wrapping | `ADD.W`/`SUB.W` with an immediate, or `MOVW`/`MOVT` into `ip` and `ADD.W` |
| `load w d b k` | `d :=` the `w` bits at `b + k`, zero-extended | `LDRB.W`, `LDRH.W`, `LDR.W` |
| `store w b k s` | the `w` bits at `b + k` `:=` the low `w` bits of `s` | `STRB.W`, `STRH.W`, `STR.W` |
| `extend signed w d` | `d :=` the low `w` bits of `d`, extended | `SXTB.W`, `SXTH.W`, `UXTB.W`, `UXTH.W`; `NOP.W` for 32 bits |
| `alu op d s` | `d := d op s`: `add`, `sub`, `and`, `or`, `xor`, `mul` (low word) | `ADD.W`, `SUB.W`, `AND.W`, `ORR.W`, `EOR.W`, `MUL` |
| `alu_imm op d n` | the same with a constant | `MOVW`/`MOVT` into `ip`, then the same |
| `alu_pair op (dh, dl) (sh, sl)` | add or subtract two-word numbers | `ADDS.W` then `ADC.W`; `SUBS.W` then `SBC.W` |
| `multiply_wide signed (dh, dl) s` | `dh:dl := dl × s`, two words | `UMULL`, `SMULL` |
| `shift op d s`, `shift_imm op d n` | `shl`, `shr`, `sar`, by `s mod W` or `n mod W` | `AND.W ip, s, #31` then `LSL.W`, `LSR.W`, `ASR.W` by `ip`; by an immediate, or `NOP.W` for 0 |
| `divide op d s` | `udiv`, `sdiv`, `urem`, `srem`, when `caps` allows; the core has checked for zero and overflow | `UDIV`, `SDIV`, with `MLS` for remainders |
| `count op d` | `clz`, `ctz`, `popcount`, when `caps` allows | `CLZ`; `RBIT` then `CLZ` |
| `set c d a b` | `d := 1` if `a c b`, else `0` | `CMP.W`, `MOV.W d, #0`, `B<¬c>` over `MOV.W d, #1` |
| `select c d s a b` | `d := s` if `a c b` | `CMP.W`, `B<¬c>` over `MOV.W` |
| `jump t` | go to `t` | `B.W` |
| `branch_if c a b t` | go to `t` if `a c b` | `CMP.W`, `B<c>.W` (±1 MiB), or `B<¬c>` over `B.W` (±16 MiB) |
| `jump_register r` | go to the address in `r` | `ORR.W ip, r, #1`, `BX ip` |
| `call t`, `call_register r` | push `link next` below `sp`, then go to `t` or to `code_address r` | `SUB.W sp, sp, #4`, `MOVW`/`MOVT ip, next+1`, `STR.W ip, [sp]`, then `B.W t`, or `ORR.W ip, r, #1`, `BX ip` |
| `return` | pop a word and go to its `code_address` | `LDR.W ip, [sp]`, `ADD.W sp, sp, #4`, `ORR.W ip, ip, #1`, `BX ip` |
| `address_of_symbol d t` | `d :=` the address of `t`. Not an op in the AnTT text yet: at that level the address is known, so it is a `constant`. | `MOVW`/`MOVT` with relocations |
| `trap` | stop: the fault MIR asked for | `UDF.W` |
| `hint` | nothing, inside a spin loop | `YIELD.W` |
| `wfi` | wait for an interrupt, in the start code's final loop; nothing that CM sees changes | `WFI.W` |

The Thumb column is what [`codegen/plugins/armv8m`](../../rattle/compiler/backend/codegen/plugins/armv8m/README.md) emits, run on QEMU against each op's meaning.

Conditions are `eq`, `ne`, and `lt`, `le`, `gt`, `ge`, each signed or unsigned, which are the ten that baseline uses. No IT blocks (D6): a conditional move is a short branch around a move.

## The plug-in record

As written in AnTT (`Plugin.antt`, `Machine.antt`, `Isa.antt`), a `Plugin` holds:

- `word`, `target`, and `chip : Chip`: the instruction set's processor without a calling convention (`Registers`, `program_counter`, `MayRun`, `Step`).
- `register : chip.Registers → Register → ℕ`, the view, and `Keeps : (before after : chip.Registers) → Type 0`, what every op leaves alone outside the view, with `keeps_refl` and `keeps_trans`.
- `Inst`, `encode : Inst → List ℕ` and `expand : (at : ℕ) → Op → Option (List Inst)`, `none` when a target is out of reach and the assembler has to relax.
- `code_address`, which turns an address in a register into where a jump goes (Thumb clears bit 0), and `link`, the word that a call pushes to come back to `next` (Thumb sets bit 0), with `links_back : code_address (link next) ≡ next` for an even `next`.

The calling convention, tables and cache (an `Abi`) are the core's, read through the view, so the plug-in gives none. `machine_of p abi` is the instruction set's processor with them, and `cm p listing abi` is the Core Machine running a listing, the op that the core put at each address, with the same registers and `Abi`. Its `Step` holds where the listing has `op` at the program counter and the image holds there, inside the code range, the bytes of `expand pc op`, and `Performs` relates the two states: the view, memory and program counter are what the op makes them, and `Keeps` holds. Its `MayRun` adds that the rights are plain, cover what a load or store touches (a call's pushed word and a return's popped one included), that a divide's divisor is allowed (`Words.divides`), that the bytes a load or store touches end at or below the top of the address space (`fits_below`, so none wraps round to 0), that what an op writes to `sp` is a whole number of words and no load writes `sp` (`lands`: Armv8-M keeps the low bits of `sp` at 0), and that the op is not `trap`. The listing is there because expansions can share bytes: a `constant` that needs one instruction starts like one that needs two, so the bytes alone don't say which op runs.

`call` and `return` are the Core Machine's own, not the plug-in's: a call pushes `link next` as a word below `sp` and goes to its target, and a return pops a word and goes to its `code_address`. The core can't save a link register that lies outside the view, so the return address goes on the stack, as on x86.

An `Isa` is a plug-in with `simulates`: wherever an op's expansion lies and may run, the processor `Runs` it, one instruction or more, finitely many whichever way each goes (`Leads`), to a state where the op has been performed. `runs-cm` proves from it that every step of `cm` that may run is such a run of the processor, which is the shape that the refinement's `by_instruction` takes.

Not in the record yet: `decode` and `round_trip`, which a plug-in proves for itself (the Thumb ones are in `thumb/inst`), and `caps`. Until the core reads `caps`, a plug-in refuses an op that it can't expand by returning `none`.
