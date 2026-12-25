# Bare-metal semantics: design note and target naming (WS1, D0)

Status: phase 1 design, 20 Dec 2026. Paths are relative to `rattle/`.

This note fixes the shapes that the other workstreams build against, so that WS2 (backend), WS3 (chip models), WS5 (HAL) and WS7 (showcase) can start before the semantics land. It records the decisions and says, for each, where in the tree it lands. Nothing here changes a proof yet.

## Settled

| Decision | Source |
|---|---|
| First chip: STM32H563ZI on one NUCLEO-H563ZI, silicon revision X (`DBGMCU_IDCODE` 0x10076484, `REV_ID` 0x1007) | 20 Dec |
| TrustZone off: the whole program runs Non-secure, with no Secure state, SAU or secure gateways in the semantics | 19 Dec; WS2 D8 |
| Integers and fixed point only. A crate that uses `f32` or `f64` is refused on the bare-metal target until float support lands after phase 4 | 19 Dec |
| The showcase monitor is proved never to panic. The `#[safe_state]` hook is defence in depth, not part of its claim | 19 Dec |
| No upstreaming. Changes stay additive where that is cheap, so upstream fixes still merge | 19 Dec |

## 1. Target naming (RFC)

Three things name what a proof is about, and they live at different levels.

| Level | Decides | Where | Example |
|---|---|---|---|
| ISA and ABI | codegen, `usize`, alignment, atomics, which intrinsics exist | `Target` (`logic/semantics/language/src/Target.antt`) | `thumbv8m_main` |
| Chip | which addresses are devices and how they answer, interrupt lines, priority bits | a `Chip` record that the platform carries, beside `system_calls` | `stm32h563` |
| Revisions | which errata behaviours a device may also show | a *set* of revisions inside the chip | `A, Z, X, W` |

**Source.** In a crate's root:

```rust
#![targets("thumbv8m.main-none")]
#![chip("stm32h563", revisions("A", "Z", "X", "W"))]
```

- `targets` keeps today's meaning (`compiler/resolve/src/collect/options.rt`). The new name `thumbv8m.main-none` becomes `BuildTarget::ThumbV8mMainNone`. It follows rustc's `thumbv8m.main-none-eabi` without the ABI suffix, since Rattle's ABI is its own, so the name reads the same to an embedded Rust engineer.
- `chip` is new and only allowed with a freestanding target. Without `revisions`, a crate claims every revision the chip model knows, so a proof is one proof over their union. WS3's `ProfileMonotone` then makes it hold on each revision.
- A crate that names a chip may depend only on crates whose targets include the same ISA. A library with no `chip` is chip-independent: its contracts can't mention device answers, only events.

**Logic.** `ThisTarget` (`logic/specs/src/ThisTarget.antt`) stays the instance that every contract takes. In D2 it gains a `platform` field that holds the chip, so a driver's contract can name `this.platform.chip`. Arithmetic goals keep reading only `this.target`, so a change of chip or revision never re-opens an arithmetic proof.

**Verdict.** The verdict (`compiler/proving/prover`, `compiler/driver`) prints all three: `target thumbv8m.main-none; chip stm32h563; revisions A, Z, X, W; evidence X measured, others manual`. The evidence levels come from WS3's model and are copied, never computed here. WS6 reads the same fields.

**Revision names.** The chip model owns the mapping from names to `REV_ID` (A 0x1000, Z 0x1001, X 0x1007, W 0x100F for the H563). The front end only checks that each name is one the model defines.

## 2. The freestanding target (D1)

`Target.antt` gets one new value, `thumbv8m_main`: 32-bit pointers aligned to 4, integers aligned to at most 8 (AAPCS aligns `u64` to 8), little-endian, `max_atomic_size = 4` (LDREX/STREX words; §9 below), no one-step bitwise `fetch`, and no system calls, mapping, threads or thread locals. `has_intrinsic` already allows `system_call "report"` on such a target, so a panic can still show its text, and refuses `spawn`, `wait`, `wake` and the page calls.

The page size is a placeholder (4096), since nothing on this target maps pages. Two more flags, `has_interrupts` and `has_device_memory`, come with D3 and D10, where something first reads them. Adding them earlier would change every `Target` literal for no gain.

On the compiler side, `BuildTarget::ThumbV8mMainNone` needs its encoding in the interface format (`compiler/resolve/specs/Formats/CollectOptionsBuildTarget.antt`) and its `Target` value in the prover (`compiler/proving/prover/src/target.rt`). That half needs a bootstrap to check, so it waits for the heavy runner.

## 3. MMIO as system calls (D3, D4)

**A volatile access is a system call** with a reserved name: a load is `device_read` with an address and a size, whose reply is the value read, and a store is `device_write` with the value too. Every target has these two calls (`is_device_access` in `Target.antt`), and the platform's table answers them from the chip's device model through two rows ([`src/Platform.antt`](src/Platform.antt)). So:

- MIR, `Builtin`, `StepBy` and `World` don't change. A new MIR operation would touch every proof that cases on builtins or steps: about 80 files, most of them the backend's (counted 20 Dec). The system-call route touches `has_intrinsic` and two lines of `logic/sep`.
- The request and the reply are events of the trace, in order with any other call, so `calls_of`, the `io.log` view and `io` clauses carry register sequences unchanged, and a backend that preserves the trace can't merge, split, reorder or drop an access.
- An access that no model owns faults (decision 4). It still has a footprint, as any access of 1, 2 or 4 bytes does, and the claim rules it out with the state-dependent faults below (`faults_in`), so the calls' signatures are the same on every chip.
- An operand whose type is wider than 32 bits has no footprint, so passing a `u64` to one of the calls is undefined, whatever its number. A register holds each operand, and the call's routine in the image couldn't tell a pair from two operands. Crates pass `usize`, which is a `u32` on `thumbv8m_main`.
- A read's reply must be a value the model allows after the device's view of the trace (`device_view`), and the model always has one (`can_answer`), so a model can't make a program stuck. The value travels as the `i32` result, in two's complement.
- A write always gets a reply. A write that the model doesn't allow, and doesn't name as a fault (below), takes the trace off the model, and from then on the device may answer anything, so a later read proves nothing.
- An access can also fault because of what the device has seen: a read of a peripheral whose clock is off, say (WS3, 20 Dec). The model says which with `faults`, and which writes fault because of their value with `faults_write`: changing a PLL's configuration while it runs, or a USART field locked while the USART is on. A chip model makes these stuck so that a driver that does one fails its proof. A row's footprint sees only the call's operands, not the trace, so this fault is not a stuck step. The row answers such a read with anything, and the bare-metal claim instead requires that no trace of the program asks for one (`faults_in` in [`src/Platform.antt`](src/Platform.antt), cited by D8). A proof that reaches one fails, as for an unowned access.
- Ticks, inputs and outputs (below) stay inside the model: a read's `allows` accounts for any of them since the last access. A machine that has them as events gets this by taking them as no-ops and answering for every state that they may lead to, as the chip bridge's `drifting` does (`compiler/backend/refinement/model/source/chip/src/Drift.antt`). They aren't events of the program's trace, so a requirement about an output, such as PWM forced off by a break input, is stated over the model's state. The showcase doesn't need outputs in the trace in phase 0 (WS7, 20 Dec): its device-side requirements are tested on the bench. Once the shell is proved against the chip model, an output call becomes a third row, for SR-040 (pins inactive from reset) and SR-045 (bytes leaving USART3) first.
- A request and its reply are adjacent: no handler starts between them (D10, §11), so a device access is one step to every other context.

The device model's own vocabulary:

```antt
pub data DeviceEvent : Type 0 where
  device_read : (address size value : ℕ) → DeviceEvent   -- the value the device answered
  device_write : (address size value : ℕ) → DeviceEvent  -- the value stored
  device_tick : DeviceEvent                               -- one internal step
  device_input : (code : ℕ) → DeviceEvent                 -- from outside the chip
  device_output : (code : ℕ) → DeviceEvent                -- to outside the chip
```

Only reads and writes come from the program (`is_access`). A machine takes the other three as steps of its own between accesses, so a free-running counter is one tick per count, not a closure over every count it may reach. The chip model picks the codes of inputs and outputs.

**The device model** is what a chip implements, and WS1 owns the record ([`src/Device.antt`](src/Device.antt)):

```antt
pub record DeviceModel : Type 0 where
  pub owns : (address size : ℕ) → Bool
  pub allows : (trace : List DeviceEvent) → DeviceEvent → Bool
  pub faults : (trace : List DeviceEvent) → (address size : ℕ) → Bool
  pub faults_write : (trace : List DeviceEvent) → (address size value : ℕ) → Bool
  pub can_answer : (trace : List DeviceEvent) → follows allows trace ≡ true
      → (address size : ℕ) → owns address size ≡ true → faults trace address size ≡ false
      → (value : ℕ) × (value < 256 ^ size) × (allows trace (device_read address size value) ≡ true)
```

- `owns` is the set of accesses the model covers. An access that no model owns **faults** (decision 4), so a proof that reaches one fails rather than passing vacuously.
- `allows` constrains what a read returns and which writes are accepted, given everything the device has seen. After a write it refuses, the device may do anything (see above).
- `faults` is the set of accesses that fault after a trace, on top of the unowned ones, and `faults_write` the writes that fault because of their value. The claim rules both out (above).
- `can_answer` is the device counterpart of `SystemCall.can_answer`: after any trace the model allowed (`follows`), an owned read that doesn't fault has some answer that fits its size, so a model can't make a program stuck by refusing every value, and so prove anything of it.
- `allows` is a `Bool`, as for system calls, so the record stays in `Type 0` and a platform can carry it as it carries its system calls.

**Peripherals as state machines.** WS3 describes peripherals as machines (`load/store(addr, size) → answer`, internal steps, IRQ lines). [`src/Machine.antt`](src/Machine.antt) has that shape, `DeviceMachine`, and `of_machine` turns any one into a `DeviceModel`, with `can_answer` proved once for all machines. A machine's `after` lists every state it may be in after one event, and the model tracks the set of states a trace can reach, so `allows` stays decidable while the machine is nondeterministic. `reset` is a list too: a proof over several silicon revisions is a machine whose reset states cover them all, and the state set keeps one run on one revision ([`tests/src/Gpio.antt`](tests/src/Gpio.antt) shows this). The same machine can answer MIR volatile events and ISA loads and stores, which is what WS3 needs, and WS3 never imports Rattle: `DeviceMachine` uses AnTT's libraries only, so `chip-model/` can define its machines in the same shape, and the bridge on the Rattle side wraps them. A machine's `refuses` names the accesses that fault in a state, and `refuses_write` the writes that fault because of their value, and the model faults when any state the trace may have left it in refuses ([`tests/src/Clocked.antt`](tests/src/Clocked.antt) gates a register behind a clock). Interrupt lines (`raises`) are in the machine from the start, and the core reads them through `raises_of_machine` (D10, §11).

In phase 4, a store to device memory may land after later instructions until a `DMB` or `DSB` (WS3's plan, decision 7). Before interrupts that is invisible at MIR level. With them, the case that matters is a handler that clears its peripheral's flag and returns before the write lands, so the line pends again: the core already allows that, since a line that was asserted while its handler ran may pend at any later step (§11). A barrier event for the other orderings is still open.

**Typed handles, not fixed-address statics, for registers** (decision 3). A register block is a linear zero-sized token, `Peripheral<GPIOA>`, whose methods do volatile accesses at constant addresses. `static mut` stays refused.

**Lowering rules for WS2.** A volatile access is never merged, split, widened, reordered with another volatile access or with a critical-section boundary, or removed. Its width is the width in MIR. These are the facts WS2's refinement theorem has to keep, since the trace is the behaviour.

**Device ranges are excluded from `Placement`** (D5, `logic/semantics/machine/src/Statics.antt`), so no block of memory overlaps a device, and a plain load or store to a device address faults: only a volatile access reaches a device.

**Contracts over device calls (D4).** An `io` clause sees a function's calls as exchanges, and a device access is one of them. [`src/Io.antt`](src/Io.antt) reads them as device events: `devices_of` is the events of some calls, in order, and `Did calls events` says that the calls were exactly those accesses and no other system call. Since `io.new` is the caller's calls once the function returns, after `io.old`, a driver states `Does io.old io.new events`: its own calls, appended to the caller's, were those. A driver states only the exact half, `ensures io { Does io.old io.new [ device_write (bsrr PORT) 4 (2 ^ pin) ] }`, and the abstract change of the peripheral's state follows from the chip model once (WS5's `Acts` and `Shows`, `docs/ws5/mmio-contracts.md`). A crate describes each call with a signature, the shared one in `RattleLinuxSignatures.Signatures` (`chip_shapes`), which the link checks against the host's table ([`logic/statements/src/Linking/Chip.antt`](../statements/src/Linking/Chip.antt)):

| Call | Signature | So a proof must show |
|---|---|---|
| `device_read(address, size)` | `returns_word [usize, usize]`, defined if `size` is 1, 2 or 4 | the size; that the model owns the access is the claim's, and nothing is known of the value, which the model and the claim constrain |
| `device_write(address, size, value)` | `returns_word [usize, usize, usize]`, likewise, and `value < 256 ^ size` | the same, and that the value fits |
| `mask_interrupts()` | `returns_word []` | nothing |
| `restore_interrupts(old)` | `returns_word [usize]`, defined if `old ≤ 1` | the value came from a mask |

**An access returns, and a mask may not.** A bus access completes or faults, and an access that faults is stuck already, so `usual_assumptions.returns` holds of `is_device_access`, and `#[total]` code may read and write registers. That is what lets an interrupt handler clear its peripheral's flag, since a handler has to be total. A target whose host doesn't answer the calls gains nothing trusted, since a program there can't make them. `mask_interrupts` and `restore_interrupts` stay calls that may block forever, so that total code can't make them: the chip's theorem needs every handler to return with interrupts unmasked (`ReturnsUnmasked`), and `../preemption/src/Masks.antt` proves that from it. So a handler has no critical section yet. It can share an atomic with `main` instead.

`known_chip model limits` is the chip's `KnownHost`: `thumbv8m_main`, no loader, no foreign code, the facts that every function asks for (`Supports`, `SupportsAtomicPointers`, `HasTarget`), and these four calls with `report`. It has no `SupportsSystemCalls`, since `thumbv8m_main.has_system_calls` is false. The signatures don't name the model, so one crate, `library/device`, declares the calls once for every chip, and a driver's `io` clauses say which registers it touches. Only that crate may declare them besides the library's own (`resolve`), and not `core`, since every Linux program links `core` whole and Linux answers none of them. Each wrapper ensures `Appends`, its one call after `io.old`, and the crate's `reads_as` and `writes_as` turn that into `Does io.old io.new [ … ]`, and `then` joins two calls in a row (`library/device/tests/device_calls` is a small driver that does all three). A verdict that uses `known_chip` comes with the chip's name in the crate (D2).

## 4. Statics in fixed places (D5)

`#[link_section = "..."]` is accepted on a static and on a function, and only for real memory: the vector table, `.noinit` and RAM functions. `Placement` gets an optional fixed address per static, and `LoadsAlone` (`logic/guarantees/src/Verified.antt`) requires the fixed ones to be where they say. The vector table is a `static` array of function pointers with `#[link_section = ".vector_table"]`. Its first entry is the initial stack pointer, which WS2's linker script supplies, so in source it's a table of handlers only.

## 5. Critical sections (D6)

**Masking is a pair of system calls**, as a volatile access is (§3), and for the same reasons: `World`, MIR and every proof that cases on builtins stay as they are, and the calls are events of the trace, so a backend that keeps the trace in order can't move a device access into or out of a critical section. `mask_interrupts` takes nothing, sets PRIMASK and replies with its old value. `restore_interrupts` takes that value back, and one that PRIMASK can't hold (above 1) is undefined. Every target has both (`is_interrupt_mask`, and `is_bare_metal_call` for all of the chip's calls, in `Target.antt`), and a bare-metal platform answers them through two rows ([`src/Interrupts.antt`](src/Interrupts.antt)). PRIMASK is a function of the trace (`is_masked`): 0 out of reset, 1 after a mask, and what a restore puts back. So a mask's reply is fixed by the trace, and nested sections unmask only at the outermost restore ([`tests/src/Masking.antt`](tests/src/Masking.antt)).

A driver whose accesses must not be split, such as a read-modify-write of RCC's AHB2ENR, which every driver shares, states `DoesMasked io.old io.new events` ([`src/Io.antt`](src/Io.antt)): the calls are a mask, exactly those accesses as `Did` reads them, and a restore of the value that the mask replied. Restoring that value, not 0, is what keeps a section nested in a caller's masked ([`tests/src/Contracts.antt`](tests/src/Contracts.antt)). In Rattle a driver calls `device::mask()`, which ensures that it gave 0 or 1 and never returns on any other reply, so its result can go straight to `restore_interrupts`, and `device`'s `masked` builds `DoesMasked` from the mask, the `Does` of the accesses and the restore (`set_pin_masked` in `library/device/tests/device_calls`).

This replaces the earlier plan of mask state in `World` with two new intrinsics, which would have touched the same 80 or so files as a MIR operation for MMIO.

`library/core` wraps the calls in a linear `CriticalSection<'a>` token, which is what WS5's `critical::with` hands to its closure; that half comes with the compiler side of the target (D1). WS2 lowers each call to a routine: `mrs r0, primask; cpsid i` for a mask and `msr primask, r0` for a restore. D10 reads the mask from the trace to decide when a handler may start (§11). BASEPRI can be added the same way if WS5 needs priority masking.

## 6. Panic and the safe-state hook (D7)

The showcase claim is "never panics", which today's claims already express (`logic/guarantees/README.md`). The hook only covers what lies outside the proof: on a freestanding target, `report` then `user_abort` jumps to the crate's one `#[safe_state]` function, which must be total, diverge and take no arguments.

**The semantics doesn't change for it.** A panic still ends the trace with `aborted user_abort`, and a claim that rules out panics rules that out. What the program does after `aborted` was never part of the semantics: on Linux the backend promises a trap, and on the freestanding target it promises a jump to the `#[safe_state]` function instead. That is the backend's statement (WS2) and the compiler's checks on the attribute (D1's compiler half), not a new `Outcome`. An earlier draft added an `Outcome.safe_state`, which would have touched the 80 or so files that case on outcomes for no gain in what a claim can say.

## 7. The bare-metal statement (D8)

`IsVerifiedBareMetal` ([`src/Verified.antt`](src/Verified.antt)) is `IsVerified` on `thumbv8m_main` with three things fixed, so that a proof can't choose them:

- **The table of system calls** is `chip_calls model`: the device model's two rows (`with_devices`), the two masking rows (`with_interrupts`), and a `report` that shows nothing and replies 0 (`silent_report`, the same row as `logic/statements/src/Linking/Bare.antt`'s). Any other name has no row, so it faults. `logic/statements/src/Linking/Chip.antt` proves the `report` fact that `core` asks of a host, so panicking code verifies as it does on the bare table.
- **The loader** gives no input and no statics (`no_input`).
- **The claim** is the crate's, with `always` strengthened by `faults_in model events ≡ false` (`without_device_faults`): no trace so far has asked a device for an access that may fault. A row can't say that, since its footprint doesn't see the trace (§3).

**The verdict is over every chip.** The compiler states `IsVerifiedOnEveryChip limits crates main claim`, which is `IsVerified thumbv8m_main limits (chip_calls model) no_input crates main claim` for every `model`. A crate's signatures for the chip's calls don't name the model (§3), so the link's checks on `known_chip model limits` look only at names and signatures, and `refl` proves each with the model a variable ([`logic/statements/src/Linking/EveryChip.antt`](../statements/src/Linking/EveryChip.antt), `verified_on_every_chip`). No chip's model has to be unfolded to check a verdict, and one verdict holds on every chip. The claim is `main`'s own, which can't see the device faults of a model it doesn't know, so `on_the_chip` ([`src/Proofs/OnTheChip.antt`](src/Proofs/OnTheChip.antt)) gives `IsVerifiedBareMetal` on one chip from `RulesOutFaults model claim`: where the claim's `always` holds, none of the accesses that have had their replies may fault on that chip. It can't ask that `always` rule out `faults_in`, which also looks at a request with no reply yet: `io` clauses see a call only once it has its reply, so no claim about `io` rules that out. The proof covers such a request too, because a device's row can always reply, and the run in which it does would break the claim.

It lives in `logic/baremetal` rather than beside `IsVerified` in `logic/guarantees`, so the guarantees don't depend on the chip's interface. Since device accesses and masking are system calls, a program that makes none has exactly today's runs, and the x86 proofs are untouched: `has_intrinsic` only gained four names, which have no row on Linux and so fault there. The model is one `DeviceModel` for the whole chip; joining several peripherals' machines into one is WS3's bridge's job, and the chip's revision set (D2) is the machine's `reset` list.

## 8. Later phases

- **Stack bounds (D9, phase 3).** As the semantics README sketches under "Not modeled": a size on each `reserve for_frame`, free stack per context in `World`, `stack_free` nameable in `requires`, and an unchecked mode. The worst case is main's depth plus, for each priority level, the deepest handler chain and its stacked frame: 32 bytes with no FP context, plus up to 4 bytes that align it to 8 (PM0264 §2.4.7). WS2 proves the frame sizes. WS2's plan proposes a backend-only bound first, which is compatible: it becomes the default precondition later.
- **Interrupts (D10, phase 4).** The logic half is in §11. The compiler half is `#[interrupt(line = N)]`, which §11 describes under "The compiler half". Priorities aren't in the attribute: they come from the program's IPR writes.
- **Static wakers and function-pointer contracts (D11, phase 4).** Following WS5's decision 5: `core`'s `Waker` stays, and a sealed `StaticTask` contract attaches to the `dyn`.

## 9. Atomics

`max_atomic_size = 4`. MIR atomics of at most a word stay one step. Until LL/SC is modelled, WS2 lowers them to short critical sections (phase 3), which is sound on one core. A build is for one target, chosen with `--//bazel:target=thumbv8m.main-none` (`rattle --target`): types are laid out, literals written and constants computed for it, so `-1isize` is `0xffffffff` in a Thumb build's MIR, and its theorem assumes 32-bit pointers, just as an x86 build that needs it assumes 64. The checker reads a negative `isize` written for 32 bits by the same rule as one written for 64 (`has_narrow_words`, host fact 7 `Has32BitPointers`). `core`'s `AtomicU64` and `AtomicI64` stay in a Thumb build, proved only for a host with 64-bit pointers (fact 2), which no chip exports, so a program for a chip that reaches them doesn't link. They don't type check on a chip either, so a sliced crate's whole-crate type check is skipped there, and each verdict type checks what it reaches.

## 10. Surface syntax for phase 0 (for WS7)

WS7's stripper deletes clauses, ghost items, `prove!` and marks, and hands the rest to rustc for `thumbv8m.main-none-eabihf`. To keep the phase-0 source valid when phase 1 lands, write only this:

| Write | rustc after stripping | Rattle, phase 1 |
|---|---|---|
| `#![targets("x86_64-linux")]` now; later `#![targets("thumbv8m.main-none")]` | stripped | as today; new name in D1 |
| `#![chip("stm32h563")]` | stripped (Rattle-only mark) | D2 |
| `core::ptr::read_volatile`, `write_volatile` on `*const u32` / `*mut u32` from a constant address, inside a register-block type's methods | unchanged | D3 un-refuses them |
| A zero-sized register-block type taken by value or `&mut` (`Peripheral<GPIOA>`) | unchanged | D3, typed handles |
| `#[link_section = ".vector_table"]` on a `static` | unchanged | D5 |
| `critical::with(\|cs\| ...)` from WS5's crate | WS5 ships a rustc twin over `cortex-m`'s `interrupt::free` | D6 |
| `#[safe_state] fn safe_state() -> !` | stripper maps it to `#[panic_handler]` | D7 |
| `#[interrupt(line = N)]` on a plain `fn name()` | stripper maps it to `cortex-m-rt`'s `#[interrupt]` on the device's name for line `N`; the program sets priorities through the NVIC | D10 |

Avoid `static mut`, `unsafe impl Sync`, `asm!`, `core::arch`, `repr(C)` unions, floats and `UnsafeCell` statics: phase 1 won't accept them either.

## 11. Interrupts (D10, logic half)

It is the library `RattleInterrupts` in [`interrupts/`](interrupts/), beside this one. The verdict of a program with handlers states it, so it is in `//bazel:stated_logic`: a change to it changes the logic key.

**The core is a layer over the machine, which doesn't change.** [`interrupts/src/Core.antt`](interrupts/src/Core.antt) runs a program and its handlers on one core. Its contexts are the machine's threads: `main` is thread 0 and the k-th nested handler is thread k. Only the innermost context steps, and each of its steps is a `StepBy` of the machine, so MIR, `World`, `Step` and every proof that cases on them stay as they are, as §3 and §5 kept them. [`interrupts/src/Proofs/Core.antt`](interrupts/src/Proofs/Core.antt) proves that a run of the core in which no handler starts is a run of the machine with the same states (`machine_steps`), so every trace and ending it has is the machine's (`machine_trace`, `machine_ending`), and a program that never enables a line keeps every proof about it.

A core step is one of:

| Step | When |
|---|---|
| `runs` | the innermost context takes a step of the machine |
| `pends` | the chip's `raises` says a device may assert the line; it then stays pending until it is taken or cleared |
| `enters` | a line may preempt (below), and the program has a handler for it; the handler starts as a new innermost context and the line stops pending |
| `enters_unhandled` | the same, with no handler: the default handler is undefined, so the run faults |
| `exits` | the innermost handler has returned, so the context it preempted goes on |
| `pauses` | nothing happens, so a run goes on after the program halts |

**Preemption** (`may_take_in`). A line may preempt if it is pending, not already active, its level is strictly above the core's, it is the NMI or is enabled while PRIMASK is clear, and the innermost context isn't between a system call's request and its reply. A level is the NMI's, a configured priority (lower numbers preempt higher ones), or thread mode. The core's level is the innermost handler's. Equal priorities don't preempt each other. All implemented priority bits are group priority, since the SCB (AIRCR.PRIGROUP) isn't modelled. Taking a line that may preempt can wait any number of steps, which covers late arrival; fairness bounds the wait (below).

**NVIC state** ([`interrupts/src/Nvic.antt`](interrupts/src/Nvic.antt)), agreed with WS3 on 20 Dec. Lines are NVIC IRQ numbers, and the NMI is a line whose code the chip picks (0x10000 on the H5). Enable bits and priorities are functions of the program's device trace, as PRIMASK is: ISER and ICER words set and clear enable bits, IPR bytes set priorities with their unimplemented low bits dropped, and every line is disabled at priority 0 out of reset. Pending bits live in the core: a raised line, an ISPR bit or STIR set one, and an ICPR bit or the line's entry clear it. `nvic_machine` is the `DeviceMachine` that answers the NVIC's registers: it accepts every write, since the core reads their effect from the trace, and its reads may answer anything, which over-approximates the registers. The H5's chip joins it with `join`: `xmodel rev = join (drifting (h5 rev)) (nvic_machine h5_nvic)` (`compiler/backend/refinement/model/source/chip/thumb/src/Nvic.antt`).

**What the chip gives** (`Chip`): its `DeviceModel`, the NVIC's `NvicConfig` (lines, implemented priority bits, NMI code) and `raises : device trace → line → Bool`, meaning the line may be asserted at some point between the trace's last access and the next. `raises_of_machine` gives it for a `DeviceMachine`: a line is raised when any state the trace may have left the machine in raises it. A level line still asserted when its handler returns, or asserted while it ran, may pend again; a handler that clears its flag runs at most once more, spuriously, which also covers a clearing write that lands after the return. Drivers check their status flags, as they must for lines that several flags share.

**What contexts see of each other.** A data race is undefined, as between threads, and a handler's accesses race with the context it preempted unless a critical section is between them. The views of `RattleMachine.History` carry it:

- A handler that starts has seen what every context had seen when it last unmasked (`released`) and what every handler that has returned had seen (`completed`).
- A context that masks interrupts learns `completed`.
- Nothing else passes. So a handler that reads what `main` wrote outside a critical section races, and so does `main` reading what a handler wrote outside one, since compiled code may keep either in a register. The NMI ignores PRIMASK, so its accesses race with critical sections, as they do on silicon.

**Fairness and bounded arrival** ([`interrupts/src/Runs.antt`](interrupts/src/Runs.antt)). `IsFairOnCore` replaces `IsFair`: the core doesn't stay idle while its innermost context could step, a line that may preempt doesn't wait forever, and from some time on no write is passed over. `BoundedArrival` is the assumption on the world: while `main` takes no step, each line starts its handler finitely often. Lines are finitely many (the chip's lines and the NMI), so this rules out a storm of interrupts. A handler that never returns still breaks termination, since it is then its line's only entry, so a claim of termination needs total handlers as it needs a total `main`. `TerminatesOnCore` is `Terminates` over the core's runs.

**The statement** ([`interrupts/src/Preemptive.antt`](interrupts/src/Preemptive.antt)). `IsCorrectOnCore` is `IsCorrect` with the machine's runs replaced by the core's, for `always`, `ends_well` and `terminates`, with `MeetsOnCore` (fairness, bounded arrival, and finitely many calls that `Assumptions` say are finite) as the assumption. `IsVerifiedOnCore` is `IsVerifiedBareMetal` and `IsCorrectOnCore` together, with the vector table given as `ℕ → Option FunctionId` and each handler `fn()`. WS2's M13 targets this statement.

**A handler that accesses registers** ([`guarantees/src/Handlers.antt`](../guarantees/src/Handlers.antt), [`interrupts/src/Registers.antt`](interrupts/src/Registers.antt)). A program declares the registers, address and width, that its handlers may access. Each is in device memory. The compiler writes `MayAccess` of a handler's own list into its contract as its `requires`, so a handler can make those accesses and no other call, and `main`'s contract stays about what `main` does: `once_enabled registers claim` says that `claim` holds of the trace without some of the accesses that a handler made of those registers, each of which comes after a write that enabled a line. So `main`'s clauses about what happens before it enables a line, such as turning on a peripheral's clock, come before every handler's access. With no registers declared, the claim is `claim` itself (`verified_on_core`). Nothing asks that `main` leave the declared registers alone: a value that `main` reads from one of them may have been changed by a handler, and `main`'s contract can't say otherwise. Two things are left for later. The line that was enabled may be any line, and not the one whose handler made the access: the proof knows a handler's thread by how deeply it nests, so this takes an invariant that ties each thread to its line. With that, a rule that a program opts in to could let `main` access a handler's registers only while the handler's line is disabled. It would allow clearing a stale flag before enabling the line, and refuse the lost update where `main` reads, changes and writes back a register that a handler writes too.

**The compiler half.** `#[interrupt(line = N)]` marks a plain `fn name()` (no parameters, result or generics but a level; not `main`, a method, `async`, `const`, `unsafe` or foreign) as the handler of NVIC line `N`, below 480, in a crate that lists `thumbv8m.main-none` (resolve; the line is `Signature::interrupt`). A handler may be `#[partial]`: termination on the core is the claim's business, and `TerminatesOnCore` only applies when the claim is total. Each crate's theorem lists its handlers, the verdict joins them into the table, refuses two handlers on one line, and keeps every handler's MIR, also in a sliced crate, so handlers are roots beside `main` (`Verdict::handlers`). `rattle verdict --mir OUT` writes the table to `OUT.handlers`, beside the MIR file, which the verified back end reads and which stays as it was. The bare-metal build ([`link/baremetal/program`](../../compiler/backend/link/baremetal/program/README.md)) puts a veneer per handler at vector `16 + N`, since the core's calling convention isn't the AAPCS, and adds each handler's stack to the bound. When every handler is plain (`#[total]`, with no `requires`, ghosts, lock guard, IO or allowance) and `main` is `#[partial]`, the Thumb verdict also states `IsVerifiedOnEveryCore` with the table, and `verified_on_core` in [`logic/preemption`](../preemption) proves it, or `verified_with_registers` if a handler lists some. Otherwise it states only what it does of `main` with no interrupts (`IsVerifiedOnEveryChip`), and a note says why.

**Tests.** [`interrupts/tests/src/Preemption.antt`](interrupts/tests/src/Preemption.antt) checks the NVIC's registers, the preemption rule and what contexts see, by computation. [`interrupts/tests/src/OnCore.antt`](interrupts/tests/src/OnCore.antt) is a runner that finds a run of the core with its steps, and [`interrupts/tests/src/Shared.antt`](interrupts/tests/src/Shared.antt) runs whole MIR programs on it: a counter that `main` and a handler share races without critical sections and reads 2 with them, a handler at a higher priority preempts one at a lower priority as soon as it is pended, and one at the same priority can't.

**Not yet.** SysTick, PendSV, SVCall and the SCB; BASEPRI; NMI pending set by software; `WFI` (on Armv8-M it may return at any time, so a program can loop instead for now, and the owed-wakes accounting of `docs/ws5/owed-wakes.md` is D11's); device liveness ("an armed line eventually pends"), which WS5 wants as a second assumption beside bounded arrival; the stacked exception frame, which D9's stack bound counts; and the progress statement for an endless `main`.

## Open questions

1. A revision *set* per build (recommended above), or exactly one revision per verdict?
2. Who reviews changes to the trusted semantics (`logic/semantics/`, `logic/guarantees/`)? `owners/ws1-semantics.toml` lists one person.
3. Does anyone need TrustZone Secure state before phase 5?
