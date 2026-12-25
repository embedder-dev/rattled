# What of Rattle's library survives with no heap and no OS

WS5 week 1, task 1. This audit reads the sources only: no Rattle compiler was available yet, so nothing below has been built for a bare target. The last section lists what a build still has to confirm.

Paths are relative to `rattle/`.

## How the semantics decides

A target is a record of facts (`logic/semantics/language/src/Target.antt`). Four of them say what a platform offers: `has_system_calls`, `has_mapping`, `has_threads` and `has_thread_locals`. `has_intrinsic` in the same file ties each OS-like intrinsic to one of them:

| Intrinsic | Needs |
|---|---|
| `system_call NAME` | `has_system_calls`, except the panic's `report`, which every target has |
| `map_pages`, `unmap_pages`, `remap_pages` | `has_mapping` |
| `spawn`, `wait`, `wake` | `has_threads` |
| every other one, atomics included | nothing |

The type checker refuses an intrinsic that the target lacks (`logic/semantics/README.md`, "The target is a parameter"). So "does this crate reach the OS" has a sharp answer: does its MIR call one of those intrinsics, name a thread local, or depend on a crate that does. `logic/statements/src/Linking/Bare.antt` already gives the table for such a platform: `report` exists and shows nothing.

## Result per crate

| Crate | System calls | Mapping | Threads, futexes | Thread locals | Atomics | Verdict |
|---|---|---|---|---|---|---|
| `core` | `report` only (`library/core/src/panicking.rt:7`) | declared in `library/core/src/operations.rt:83-92`, called nowhere in `core`, `arena` or `alloc` | none | none | yes, in `src/sync` | **survives**, with the 64-bit caveat below |
| `arena` | none | none | none | none | the shared `Arena` uses `atomic_load` and `compare_exchange` (`src/lib.rt`); `local::Arena` uses none | **survives** |
| `alloc` | none | none | none | none | none | **survives**, with explicit allocators only |
| `global` | none: `extern "Rattle"` declarations only (`src/lib.rt`) | | | | | **survives** as `alloc`'s dependency; nothing calls it unless the program reaches `Global` |
| `bump` | none | `map_pages` (`src/lib.rt:117`, `:137`) | none | `thread_local` (`src/lib.rt:156`) | | **doesn't** |
| `os` | | | `wait`, `wake` | 9 `ThreadLocal`s | | **doesn't** |
| `access` | | | | `thread_local!` | | **doesn't** (and depends on `os`) |
| `heap` | | `map_pages` | | `ThreadLocal` | | **doesn't** |
| `std` | `read`, `write`, `pwrite64`, `renameat2`, `unlinkat` and more | | | 9 `thread_local!`s | | **doesn't** |

So the bare-metal profile is `core` + `arena` + `alloc` + `global`, as the plan expected. It already has a working example on the host: `library/arena/tests/given` runs a `Vec` and a `Box` in an `Arena::from_block` with no `std`, fully proved. Its one host call is `map_pages` for the block, which a bare target has to replace (see "What still blocks").

## Findings that change the plan

1. **`core`'s theorem assumes 64 bits today.** A function with a 64-bit atomic makes its whole crate's theorem assume a 64-bit `usize` (`compiler/proving/statements/README.md`, "A `usize`'s width"), and `core` has `AtomicU64` and `AtomicI64` (`library/core/src/sync/atomic.rt`, `sync/atomic/plain.rt`; `library/core/README.md`, "The 64-bit atomics need a 64-bit target"). No other 64-bit constant turned up. `arena` and `alloc` have no `#![targets(..)]` line and no such atomic, so their proofs already hold for a 32-bit `usize`. **Ask for WS1/WS2:** gate the 64-bit atomics on the target (for example by `max_atomic_size`), so that `core`'s theorem holds for `thumbv8m` without forking `core`.
2. **Use `arena::local::Arena` for arena data on one core, which needed a `from_block` (added in PR 39).** `Arena::from_block` exists only on the shared, lock-free `Arena`, whose `allocate` is a compare-exchange loop. On the M33 that lowers to LDREX/STREX, which the semantics doesn't model (`logic/semantics/README.md`, Not modeled: "Load-linked and store-conditional loops"), so it would depend on WS2 lowering compare-exchange to a critical section. The task arena is filled once, in thread mode, before interrupts are enabled, so it needs no atomics at all. `local::Arena` keeps its free range in a `Cell` and is exactly that, but it can only be made with `new_in` from a parent allocator. **Done in PR 39:** `local::Arena::from_block`, mirroring `src/given.rt` (same `requires*`, `NoParent` parent), proved by hand, with the test `library/arena/tests/local_given`.
3. **Only the `try_` paths are abort-free.** `Box::try_new_in` and `Vec::try_push` and kin return an error when the allocator is full. `Vec::new_in` and the collections' `try_reserve` "may still abort by contract" (`library/alloc/README.md`). The executor's spawn path uses `Box::try_new_in` only, and proves the `Err` arm unreachable from the static arena size (plan, decision 4).
4. **A future boxed in an arena can't be polled (affects decision 4(c)).** A future is polled through `&pin mut`, and an `async fn`'s future isn't `Unpin`. `Box<F, A>` is a future only if `F` is `Unpin`, and the pinned box, `PinBox<T>`, exists only for `Global`, "since an arena could reuse the memory of one that was leaked" (`library/alloc/src/pin.rt`, top; `docs/REFERENCE.md`, the pinning bullets). **Resolved (20 Dec):** the startup arena is the program's global allocator, a bump over one block that frees nothing, and each task is `Box::pin`ned from it once at startup. That keeps decision 4(c) (one block, filled at startup) and reuses `PinBox`'s proofs, instead of proving that a leaked arena's boxes can be pinned. `library/executor/tests/pinned_task` shows it on the host, proved. On the chip, the block has to be a static (see "What still blocks").
5. **`Global` stays unreached.** `alloc` reaches `global`'s `extern` functions only through `Global`, which has no default and needs a `#[global_allocator]` static (`library/alloc/README.md`). A program that names an allocator for every `Box` and `Vec` links with no global allocator, as `library/arena/tests/given` does.

## What still blocks a real bare-metal build

These are already in the plan's interface table, and this audit confirms them.

- **A bare build target.** `#![targets(..)]` knows only `x86_64-linux`, and "Statics' first values and MIR's types are checked for just the build's target". Building `core` + `arena` + `alloc` for a `Target` with all four `has_*` false needs WS1's target work (their decision 1). Until then, WS5 builds on the x86 host and keeps the crates free of `#![targets]`, so their proofs hold for 32 bits.
- **Where the arena's bytes come from.** On the host, `map_pages` gives the block. On the chip, it has to be a static block whose ownership the startup code takes once. That needs WS1's fixed-address or mutable statics (no `static mut` today, `docs/GUIDE.md`, What is missing).
- **Atomics in `core::sync`.** Pointer-sized atomics are fine in the semantics (`max_atomic_size` is at least 4). Their lowering on the M33 is WS2's choice, and the executor avoids depending on it by using critical sections.

## To confirm once a compiler is available

1. Build `//library/core`, `//library/arena` and `//library/alloc` with `--unproved`, then proved, and record the verdicts' axioms.
2. Grep each crate's lowered MIR for `map_pages`, `spawn`, `wait`, `wake`, thread locals and system calls other than `report`, to check this reading.
3. List the functions that the compiler marks as assuming 64 bits in `core`, to check finding 1.
