# The bare-metal routines and the start code on the STM32H563

`device_read`, `device_write`, `mask_interrupts` and `restore_interrupts` ([`runtime/baremetal/routines`](../../../runtime/baremetal/routines/README.md)) run on the chip, `chip rev` of [`model/source/chip/thumb`](../../model/source/chip/thumb/README.md): from a routine's first instruction, every run of the chip makes exactly the device accesses that the call's arguments ask for (one for a device routine, none for the other two), and gets back to the link as the core's `return` does, or stops where the chip has no step. `Convention` joins each routine's entry and return to the shared core's calling convention, which the simulation uses. On the way it stays inside the routine's code. This is the routines' part of the claim in [`docs/backend/baremetal-claim.md`](../../../../../../docs/backend/baremetal-claim.md). The start code ([`runtime/baremetal`](../../../runtime/baremetal/README.md)) runs on the chip too, from reset to `main` and from `main`'s end to the hook (`Boot`, below). It is an AnTT library, `RattleBaremetalH5`.

| Module | Has |
|---|---|
| `Leads` | `Leads chip Along Goal made s`: every run of the chip from `s` keeps `Along` at each state and either gets to a state where `Goal` holds, with `made` the accesses so far, or stops where the chip has no step |
| `Steps` | One step of the chip at an instruction that the processor can run: a memory step (`by-memory`), a load of a device (`by-load`), whose answer is any value the width holds, and a store to one (`by-store`). `load-done` and `store-done` are what the core is after the last two, for an access of the NVIC too |
| `Mask` | `execute-mask`: only `cpsid`, `cpsie` and `msr primask` change PRIMASK |
| `Script` | `Script`: a routine told instruction by instruction, with what each reads and writes. `leads` makes it every run of this chip, and [`preempted/`](../preempted/README.md) every run of the chip with interrupts |
| `Code` | Bytes of code taken out of a routine's listing, and what a write beside them leaves as it was |
| `Return` | `by-return`: the core's `return` as a script, from the link on the stack to `Returns` |
| `Ways` | What both routines use: `Called` (the frame in SRAM, the code apart from it), `At` (where a run is, with every register but `ip` and `r0` as on entry), a frame load, a test of `ip` against a size with its branch, and a branch |
| `Device` | `read-runs` and `write-runs` |
| `Lift` | Runs of the Core Machine as the Thumb processor's (`cm-leads`, through the plug-in's `Isa`), and runs of the processor as the chip's (`lift`, `lift-plain`). On the way: every Thumb instruction writes only the bytes that it lists (`execute-frame`), and every instruction is 2 or 4 bytes long (`decode-size`) |
| `Boot` | The start code on the chip: `boots`, `returns` and `panicked`, and the same with the chip kept plain (`-plain`) |
| `Start` | `main`'s entry as MIR's start, once the start code has run: `is-entry`, `is-valid`, `starts` (and `mir-starts` for MIR's own program), `calls-main`, `in-memory` |

`read-runs`: with `sp` at the link, the address `A` in the word above it, the size `z` in the next (1, 2 or 4), the word above that for the answer, and `A` not memory, every run makes `[device_read A z v]` for some `v` below `256 ^ z` and gets back to the link with `v` in the answer's word. `write-runs`: likewise with the value `V` above the size and below `256 ^ z`, every run makes `[device_write A z V]` and gets back with 0 in the answer's word and `r0` as it was. Both write nothing else, keep PRIMASK, and need the frame in SRAM with room for it below 2^32 and the routine's code apart from it.

`mask-runs-chip`: with the link and the result's word in SRAM, every run makes no access and gets back with PRIMASK set and its old value in the result's word (`Masked`). `restore-runs-chip`: likewise with the argument between them, and gets back with PRIMASK as bit 0 of the argument and 0 in the result's word (`Restored`). `mrs`, `msr` and `cpsid` touch only registers, so each is one memory step of the chip.

`Convention`, for the plug-in `thumb`:

- **Entry.** From `IsStart` for `device_read A z` (and the others), with arguments of integer types that fit a word (so each is below 2^32, `fits-word`), the frame is the link, the arguments' words and the result's word, inside the setting's stack. With the stack in SRAM below 2^32 (`StackInSram`) and the routine's code apart from it (`CodeApart`), that is `Called`, and the frame's words are `A` and `z`. `read-call` then gives `read-runs` with `A` and `z` themselves.
- **Return.** A routine's `Returned` with `word` in the result's place, where `word` stands for `result` (`Represents`), is `HasReturned` for an encoding `Encodes Describes memory` (`returns-word`): the result's little-endian bytes, back at the link, sp popped, fp and the plug-in's kept registers as they were. This needs the program's target to be `thumbv8m_main` (`OnThumb`), whose signed word is `i32`.
- **Memory.** The only word that a routine writes is the result's, which the caller lent, so memory may become what it leaves (`only-result`, `MayBecome` for the simulation's `is_kept`). Every other byte is as it was, and every byte stays below 256 (`word-only`).
- **Answers.** MIR's answer is `routine_result_on thumbv8m_main (system_call …) answer`: `from_bits i32 v` for a read of `v`, whose event is the read that the chip made (`read-answer`), PRIMASK's old bit for `mask_interrupts`, and 0 for the other two.

The proofs follow each routine's instructions as a `Script`, whose steps are the chip's own, so they need no lift of the processor's run to the chip's. All of them rest only on `Prim.Axiom.lem`:

```sh
export ANTT_CACHE_DIR=$(mktemp -d)
antt check src
antt-core --allow-native-ext nat,char,string --show RattleBaremetalH5.Device.read-runs $ANTT_CACHE_DIR
antt-core --allow-native-ext nat,char,string --show RattleBaremetalH5.Device.write-runs $ANTT_CACHE_DIR
antt-core --allow-native-ext nat,char,string --show RattleBaremetalH5.Interrupts.mask-runs-chip $ANTT_CACHE_DIR
antt-core --allow-native-ext nat,char,string --show RattleBaremetalH5.Interrupts.restore-runs-chip $ANTT_CACHE_DIR
```

`Start` takes the start code's `Entered` (`runtime/baremetal`, `Boot.antt`) for the chip's state at `main`'s first instruction, out of a reset (`Resets`) with `flash` flashed, and the layout as `Laid`: no generic instances, MIR's first memory `statics` (`initial_memory`) with each static where the image has it, off the stack, in flash or SRAM, and in SRAM if it is writable, each of its bytes the one that the start code leaves there (`Left`: copied from flash into `.data`, zeroed in `.bss`, or still in flash), `main` entered at the start code's `main`, `main`'s link and the word above it (its result's place) in the stack, the stack, `.data` and `.bss` in SRAM, the image's bytes flashed and its code in flash, and no cache. From these:

- `start c`, the simulation's state there, has `IsEntry` for MIR's call of `main` (`main_site`: no arguments, a `u8` result, called from the run's first thread), and is `IsValid`: every byte is a byte, the image's bytes are as flashed, and MIR's memory is `statics`, whose bytes the core's memory has (`in-sync`).
- `first main` is MIR's first state (`starts`, `mir-starts`): one thread about to call `main`, with `statics` as its memory and an empty trace. Its first step (`calls-main`) is that call, after which the thread is `start c`'s.
- The plain rights at `start c` read only the stack, the read-only statics and the image's bytes, and write only the stack, so they cover only flash and SRAM (`in-memory`), and the image's code is in flash (`code-in-memory`): what `ChipThumb.View.progress` asks.

`Statics` has what `Start` needs of MIR's first memory (`initially`): each block is a static's, starts where the placement puts it, lies inside the address space, and shares no byte with another. `StaticsExample` lays out three statics, one each in `.data`, `.bss` and `.rodata`, and proves that they meet `Laid`.

`initial_memory` has every static of the program, so the image has to have them all, even those that no code reaches.

The chip model has to be staged first, as [`model/source/chip/README.md`](../../model/source/chip/README.md) says.

## The start code

`Boot` takes the start code's Core Machine proofs (`RattleBaremetalRuntime.Boot`: `boot`, `main-returns`, `panics`) to `chip rev`. The plug-in's `Isa` makes each Core Machine step one or more instructions (`runs-cm`), and `lift` makes each of the processor's steps the chip's: where the plain rights read only memory and write only SRAM, every step of the chip makes no access and is the processor's (`ChipThumb.View.as_processor`). That needs the core's bytes to decode as the image does at the program counter. The code, with the three bytes after it that `decode` reads too, is in flash (`CodeInFlash`), which no instruction with those rights writes, so the chip's bytes keep agreeing with the image's code all the way (`Agrees`, `agrees-step`).

| Theorem | From | Every run of the chip gets to, or stops before, with no device access |
|---|---|---|
| `boots` | `(chip rev).Resets flash s`, with flash holding the code and the reset vector at the start code's first op (`Flashed`) | `main`'s entry with `.data` copied, `.bss` zeroed and the link to the hook's call on the stack (`AtMain`, the Core Machine's `Entered`) |
| `returns` | a `return` with `sp` and the link where the call to `main` left them, as `main-returns` asks | the hook's entry (`AtHook`, the Core Machine's `Hooked`) |
| `panicked` | the panic routine's first instruction, with room below `sp` for the call of `mask_interrupts` (`Lends`) | the hook's entry |

After `main` returns or panics, the start code calls `mask_interrupts` before the hook: `masks-cpu` runs `mask-runs` from the start code's call, given the routine where `settings.mask` says (`Masks`). Under interrupts, `Ends` takes the two ends to the hook's call (`Called`) whatever a handler leaves before each instruction (`Thumbs`, `RattleCoreMachine.Preempted.Anyway` over Thumb), each op's expansion included (`lifts`, from the plug-in's `RattleArmv8m.Preempted.Alone`), with `mask_interrupts` run so by `mask-returns` (`RattleBaremetalRoutines.Preempted`). Each end is two runs. Until interrupts are masked it writes only the eight bytes below its `sp` (`main-masks`, `panic-masks`), which matters because a handler's panic runs on a stack that isn't all its own. Then nothing can preempt it, and it pushes the link to the final loop at the stack's top (`main-calls`, `panic-calls`). Before `main` the core has made no device access, so no line but the NMI may start a handler (`no-entry-before-main`).

Each is stated with `Leads` as `Device` is: `Along` is `Quiet made`, no access since `made`, and the goal (`Lifted`) is the Core Machine's on the chip's core, no access since `made`, and the code still in place. The layout premises are those of the Core Machine proofs (`Placed`, `Fits`, `Grants`), the rights over memory only (`InMemory`) and the code in flash (`CodeInFlash`). These rest only on `Prim.Axiom.lem`.

`boots-plain`, `returns-plain` and `panicked-plain` say more: the chip is plain at every point (`Plain`; out of reset by `reset-plain`, and kept since the start code writes none of RCC, PWR and FLASH), so the chip has each step that the processor takes (`progress-plain`) and the run doesn't stop before the goal (`Moving`, `LiftedPlain`). `returns-plain` and `panicked-plain` need the chip plain when `main` ends. Keeping it plain is chip-model's translated proof that the H5's trees keep `State.plain` (`ChipThumb.Plain.step-plain`), so these also rest on `Stm32h5Lean.Base.Choice.eps`.

```sh
for t in boots returns panicked boots-plain returns-plain panicked-plain; do
  antt-core --allow-native-ext nat,char,string --show RattleBaremetalH5.Boot.$t $ANTT_CACHE_DIR
done
```

That the program counter is not the hook's address in the middle of the start code, which the chip-level claim needs since it follows a run only until the core first gets to the hook (`RunsTo`), is proved in [`chip/`](../chip/README.md) (`InCode.lift-code`): the processor fetches nothing from outside the image's code, and the hook is outside it.

The routines' and the start code's runs are joined into one thread on the chip, beside MIR's, in [`chip/`](../chip/README.md).
