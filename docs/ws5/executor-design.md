# The executor: design

Week 2, task 7 of the WS5 plan. This note covers the executor's parts, how each maps onto Embassy's, and the proof obligation that each part brings. The claim is the one decided on 19 Dec, "never stuck, no latency bound". [owed-wakes.md](owed-wakes.md) states it and gives the argument. This note is about the code that has to carry it.

## Shape

There is one thread-mode executor. It sleeps with `WFI` when no task is queued. All tasks are known at startup, and their futures are boxed once into the startup arena (decision 4: the program's global allocator, a bump over one block that never frees). Nothing allocates after `init`. Interrupt executors at other NVIC priorities are left for later (open question 1 in the plan). The parts:

| Part | Embassy | Here |
|---|---|---|
| Task storage | `TaskStorage<F>`, a `static` per task made by `#[task]` | `PinBox<F>` from the startup arena, filled by `init` (proved in `executor/tests/pinned_task`) |
| Task header | `TaskHeader`: state word, run-queue link, executor, `poll_fn`, timer fields | No header struct. Each part is an array indexed by task: the ready flags in `ReadySet<N>`, the deadlines in `Timers<N>`, and the run loop's own `done` flags |
| Calling a task's poll | `poll_fn` pointer, type-erased | `match` over an application enum of the task futures' types (below) |
| Run queue | Intrusive atomic stack, drained all at once | `ReadySet<N>` in `library/executor`: a ready flag per task and a round-robin cursor, changed only in critical sections |
| Waker | `RawWaker` whose data is the `&TaskHeader` | `core::task::Waker` over a sealed `StaticTask` whose data is the task's index (plan decision 5) |
| Pender | `__pender`: SEV in thread mode, NVIC pend for interrupt executors | None in thread mode. A wake in a handler pends nothing, because `WFI` returns on the interrupt itself (PM0264 2.7.2.1) |
| Timer queue | Integrated queue in the header, an alarm on one hardware timer | `Timers<N>` in `library/executor`: a deadline per task, which `expire(now, queue)` checks each tick, from the SysTick handler once there are handlers |
| Critical section | `critical-section` crate | WS1's `mask_interrupts` and `restore_interrupts` (D6: PRIMASK, nested by value), wrapped by `library/critical` |

## The parts

### Storage and dispatch

Embassy erases each task's type behind a function pointer. Calls through function pointers or `dyn` can't be proved to end yet (WS1 D11). So the first executor doesn't erase types. The application lists its tasks in one enum:

```rattle
enum Task {
    Blink(PinBox<blink::future>),
    Monitor(PinBox<monitor::future>),
}
```

`Task::poll` is a `match` with one arm per variant. Each arm is a direct call whose contract is the `async fn`'s own, so totality and `Owing` clauses carry through. A `macro_rules!` can write the enum and the spawn calls from a list of `async fn`s, which is the job Embassy's `#[task]` does. When D11 lands, the enum can become `PinBox<dyn Future<Output = ()> + Drop>` with no change elsewhere. The future of `async fn f` is the type `f::future` (REFERENCE.md), so the enum can name it.

**Obligations.** (S1) `init` never fails: the arena's block is at least the sum of the futures' sizes and their alignment padding. This is a static fact, discharged by a `const` assertion plus `Box::try_new_in`'s contract. (S2) Each variant's `poll` is total. That is the task's own `#[total]`.

### Header and run queue

Embassy's intrusive stack avoids sizing a queue, but it needs raw pointers in every proof, and it drains in LIFO batches. With N fixed at startup, a queue needs no order of its own. A ready flag per task and a cursor are enough, and E1 changed the plan from a ring of indices to this, because a ring needs a counting argument to show that it never overflows, and flags can't overflow:

```rattle
struct ReadySet {
    ready: [bool; N],
    cursor: usize,
}
```

`wake(i)` sets `ready[i]`, so waking a queued task twice does nothing. `next` takes the first ready task from `cursor` on, cyclically, clears its flag and moves `cursor` past it. It counts places from the cursor and wraps by subtracting N, so it needs no division. On the chip, with N at most 32, the flags can later be one word, and `next` a rotate and a count of leading zeros. Both run under a critical section. What the flags don't keep, the timer's deadline, is in `Timers<N>`, an array of the same length.

**Obligations.** (Q1) No index is out of bounds: `cursor < N`, and every index that `next` gives is below N and was ready. (Q2) The executor's invariant from owed-wakes.md: each task is queued, being polled, done, or owed a wake by some source. This is ghost state, changed only where a flag changes. In E1 its first half is proved: a queued task is pending, so a finished task is never polled again. (Q3) Round-robin: a queued task is polled before the cursor passes it, so after at most N - 1 polls of other tasks. With total polls, this gives the eventual re-poll without fairness. Q3 is proved over the ready set alone: `next` also promises `FirstFrom` (every task from the cursor to the one it took was not queued, and the cursor moves just past it). For any N, `served_within_n` (`library/executor/proofs/Fair.antt`) shows that a queued task is taken by one of the next N calls of `next`, whatever the wakes in between queue, as long as no wake takes it off. The proof is by the task's distance from the cursor, `gap`, which is below N and falls at each call that takes another task (`nears`). The two-task form, `served_within_two`, is in `executor/tests/run_queue/proofs/Fair.antt`.

### Waker

Plan decision 5 keeps `core`'s `Waker`. Its data is the task's index, and its `wake` calls `wake(i)` above. Until WS1's D11 lets a `dyn` call carry a contract, a driver that calls `waker.wake()` can't prove what the call does. So a waker's contract is the sealed `StaticTask` one: total, no panic, and it pushes this index.

**Obligations.** (W1) `wake` is total and never panics, from any context, including a handler. (W2) It keeps Q2: the obligation that the source held for this task is discharged exactly when the task becomes `Queued`.

### The loop and sleeping

```rattle
pub fn run(tasks: &mut [Task; N], queue: &Mutex<RunQueue<N>>) -> ! {
    loop {
        while let Some(i) = critical::with(|cs| queue.borrow(cs).pop()) {
            tasks[i].poll(&mut Context::from_waker(&waker(i)));
        }
        let masked = critical::mask();   // PRIMASK
        if critical::peek(&masked, queue).is_empty() {
            wfi();
        }
        critical::restore(masked);
    }
}
```

**Obligations.** (L1) `run` never panics: Q1, plus S2 for each poll. (L2) No lost wake-up: the emptiness check and `WFI` both happen with PRIMASK set, and `WFI` returns on a pending enabled interrupt with PRIMASK set (PM0264 2.7.2.1). This needs `WFI` as an intrinsic and its wake rule in the semantics (D10). (L3) `run`'s endless loop is the program, so its claim is safety plus the progress property, not termination. That needs WS1's liveness notion for programs that never end (D10).

### Timer queue

Embassy programs one alarm for the earliest deadline, which is efficient but racy to prove: the alarm can be reprogrammed while it fires. The first executor uses SysTick, which WS3 models, at a fixed tick (1 kHz). Its handler increments a `u64` tick count and calls `Timers::expire(now, queue)`, which queues every task whose deadline has passed and forgets that deadline. That takes N comparisons per tick, and N is small. `Timer::after(ticks)` will set the task's deadline with `Timers::set` in a critical section and return pending until the tick count passes it.

The logic half is done and proved without interrupts: `expire` queues exactly the tasks that are due and clears their deadlines, and leaves every other task as it was (`specs.Expired`). `executor/tests/n_tasks` drives it from a clock that counts the run loop's turns, and its invariant shows that a task with a deadline is still pending, which is the state half of T1.

**Obligations.** (T1) Every task with a deadline is owed a wake by the SysTick handler. This is the first kind of device obligation in owed-wakes.md, the one that fires unconditionally once the timer runs. (T2) The tick count never wraps. At 1 kHz a `u64` wraps after 5.8 × 10^8 years, so this is a requirement on uptime, stated in the claim, or else comparisons that tolerate wrapping. (T3) The handler's work is total and touches the headers only inside its own critical section.

A one-shot compare on a TIM channel can replace SysTick later, to save power. That is the plan's "one TIM channel". It needs T1 against a reprogrammable alarm, so it waits until the tick version is proved.

### Handlers and shared state

A driver's interrupt handler hands data to a task through a `Signal<T>`: a value slot and a waker slot, behind the critical-section `Mutex`. The handler stores the value and calls the waker. The task's future, when polled, takes the value, or stores its waker and returns `Pending`.

**Obligations.** (H1) No race: every access to state that a task and a handler share is inside a critical section or is an atomic of at most a word (WS1's D10 race definition, `max_atomic_size = 4`). (H2) No orphan wait: the future's `poll`, when it returns `Pending`, has moved its obligation to the handler's account (an `Owing` clause), and the handler's line is enabled. This is the clause from owed-wakes.md that a `Pause`-like future fails.

## Order of work, and what each step waits for

| Step | Proves | Waits for |
|---|---|---|
| E0 | One task boxed in the arena and polled with a no-op waker (`executor/tests/pinned_task`) | Nothing. Done |
| E1 | Two tasks of different types, the ready set and `run`, with a pending task queued again at once in place of a waker. Q1, the first half of Q2, and L1 on the x86 host (`executor/tests/run_queue`) | Nothing. Done |
| E1N | N tasks: `ReadySet<N>` and `Timers<N>` as the crate `library/executor`, Q3 for N (`served_within_n`), `expire`'s contract, and `run` over N pinned tasks of two future types in an enum, with the timer queue on a counted clock, with Q1, the first half of Q2 and L1 (`executor/tests/n_tasks`) | Nothing. Done |
| E2 | Real wakers through `core::task::Waker` with the `StaticTask` contract, W1, W2 | D11 (contracts on `dyn` calls) |
| E3 | `run` on `thumbv8m_main`, critical sections over PRIMASK. The critical sections are done: `executor/masked` takes and wakes the ready set between `device::mask` and `device::restore_interrupts`, proved to be `DoesMasked … []` with `ReadySet`'s contracts kept | `run` waits for `core` and the build to target Thumb, and for the start code to hold the system calls' routines (WS1, WS2, in progress on 21 Dec), D6 |
| E4 | Handlers, SysTick timer queue, `Signal`, with L2, T1 to T3, H1. Done so far: `executor`'s `Wakes`, one atomic flag per task, which a handler sets with one total store, and `executor/woken`'s `run`, a loop over those flags, proved never to poll a finished task whatever the handlers wake; and TIM1's update handler, a plain total `#[interrupt]` that lists TIM1's SR, clears UIF and wakes a task (`executor/tests/timer_wake`), with `executor` and the handler's crate listing the Thumb target. The critical section that `run` will still need is around "nothing queued, then `WFI`" | `alloc` on the Thumb target, for `run`'s pinned tasks, then a program for the chip that runs them, and in the semantics SysTick, `WFI` and device liveness, which `logic/baremetal/DESIGN.md` lists as not yet done. D10's logic half is on main (PR 71). The timer is TIM1, since the chip model has no TIM2 or SysTick yet |
| E5 | No orphan wait and deadlock freedom (H2 and the levels argument), and L3 | D10's liveness notion, per-handler accounts |

E1 fixed the data layout that every later step proves things about, and E1N made it N wide. E2 needs D11. E1N's `run` takes N tasks of two future types in an enum `Task<A, B>` and polls one with a `match` on its variant. A `Future` impl on the enum would be neater, but a generic impl's `poll` is total only if each variant's `poll` ends in every state, and an `async fn`'s future promises that only in the states its own polls reach. So `run` matches on the variant itself, and its contract says that each task stays in its variant and is where its polls took it (`EitherReaches`). For the same reason `main` takes the tasks out of the array and drops each one, since the array's drop needs every task's drop to end in any state. A `macro_rules!` can write the enum and the `match` for more than two types.

What D10's logic half (PR 71, `logic/baremetal/interrupts`) lets WS5 start: E3 needs nothing from it. Its critical sections are in `executor/masked`, over the `device` crate's mask (PR 85, PR 113), and `run` on the chip waits for a Rattle program to build for Thumb. E4's handlers wait for D10's compiler side, and its timer queue and sleep wait for SysTick, `WFI` and device liveness in the semantics. H1 for the ready set is checked in logic, as MIR programs on the core's runner (`logic/baremetal/interrupts/tests/src/Wakes.antt`): a handler sets a task's ready flag, and `main` takes it by reading and clearing it in one critical section. Taken that way, `main` sees the wake. A wake pended inside the section waits for the section's end, so `main` sees it once, at the next take. Read outside a critical section, the flag races with the handler's write. So on the core, `ReadySet::next` has to read and clear a flag inside a critical section. A handler's `wake` needs none while handlers of only one priority wake the set, since `main` can't preempt a handler.
