# Stating "owes a wake" for one core with interrupts

WS5 week 1, task 3. A proposal to WS1 for how the executor's "never stuck" claim could be stated on the logic that Rattle already has. It is a design note: nothing here is in AnTT yet, and every new name is a suggestion.

Paths are relative to `rattle/`.

## The claim we want

Decided on 19 Dec: "never stuck, no latency bound". Three parts:

1. **No lost wake-up.** A wake from a task or a handler, at any point before the executor sleeps, leads to a poll of that task.
2. **No orphan wait.** Every task that a poll left pending has registered its waker with a source that owes it a wake: a peripheral's interrupt, the timer queue, or another task.
3. **Assumed, not proved:** a peripheral that is armed eventually raises its interrupt, given its input. This comes from WS3's model and is tested on silicon (WS4).

Not claimed: fairness between tasks beyond what the queue gives, and any bound on latency.

## What Rattle has today

- **Obligations and levels for threads.** `logic/triples/src/Obligations.antt`: an `Obligation` is a promise to wake a `Futex`'s sleepers. A thread sleeps on a futex only below the level of everything it owes, and a promise moves through `quiet`, `awaited`, `due`, `forsaken` and `parting`. `logic/sep/src/Statements/Waiting.antt` is the step for a loop that waits for another thread. This is the Ghost Signals and Leino et al. argument (`README.md`, Acknowledgments).
- **Calls that change who owes what.** `logic/specs/src/Owing.antt`: an `Owing` contract adds or removes obligations from the caller's account. A lock's guard or a thread's handle works this way.
- **A one-task executor, proved for safety only.** `logic/contracts/tests/src/Async/Executor` parks on a futex until the waker's signal is set. `Async/Woken/Whole.antt` shows that if the sender only drops the waker, `main` sleeps forever, and "these contracts claim only safety". Outside `Async/Local`, async programs end only "because they poll a bounded number of times, with a waker that does nothing" (`logic/README.md`, Tests).
- **Termination is of fair runs, for threads.** `logic/semantics/README.md` lists "progress in a program that never ends" and "device memory and interrupts" as not modelled.

So the pieces for "a wake is owed" exist, but they belong to threads and futexes, and they give termination, not progress in an endless loop.

## The mapping

| Thread world today | One core with interrupts |
|---|---|
| A thread sleeping on a futex | The thread-mode context in `WFI` |
| The futex's word | "The run queue is not empty" |
| A thread that owes a wake | A **source**: a handler's line, the timer queue, or a task |
| Keeping the promise: `wake` on the futex | The handler or task calls the waker, which pushes the task's header onto the run queue under a critical section |
| Sleeping only below one's own debts' level | `WFI` only when no task is queued and every owed wake is held by a device, not by a sleeping task |

### The executor's invariant

Kept in ghost state beside the run queue, and changed only inside a critical section. For every task `T` exactly one holds:

- `T` is in the run queue;
- `T` is being polled;
- `T` has finished; or
- some source holds an obligation to wake `T`.

The executor's loop is:

```rattle
loop {
    while let Some(task) = critical::with(|cs| QUEUE.pop(cs)) {
        task.poll();
    }
    let masked = critical::mask();   // PRIMASK set
    if QUEUE.is_empty(&masked) {
        wfi();                       // still wakes on a pending interrupt
    }
    critical::unmask(masked);        // the pending handler runs here
}
```

**No lost wake-up** follows from the invariant plus one fact about the core: `WFI` with `PRIMASK` set still returns when an enabled interrupt becomes pending (PM0264, the Cortex-M33 programming manual, 2.7.2.1 "Wake-up from WFI or sleep-on-exit": with `PRIMASK` set and `FAULTMASK` clear, an enabled interrupt above the current priority wakes the core, and its handler runs once `PRIMASK` is cleared). The queue check and the sleep happen with interrupts masked, so a handler can't push between them unseen. It either ran before the mask, and the queue isn't empty, or it is pending, and `WFI` returns at once. So the mask before `WFI` has to be `PRIMASK` (`CPSID i`), not `BASEPRI`: an interrupt that `BASEPRI` holds back doesn't have the priority to wake the core, and the executor would sleep through it. Critical sections elsewhere may use either.

**No orphan wait** is a clause on the polls the executor accepts. A task's future, when `poll` returns `Pending`, has to leave the account with an obligation for the context's waker held by some source. That is an `Owing` contract on `poll` that moves an obligation from the task to the source. The driver's `poll` does this when it stores the waker and arms the interrupt in one critical section. A future like `Pause` in `tests/programs/cancel`, which returns `Pending` and registers nothing, fails that clause. With a no-op waker today, nothing notices.

**Deadlock freedom** is the levels argument, lifted to tasks. A task may wait for a signal from another task only below the levels that it owes itself. When every task is asleep, the lowest owed obligation is therefore held by a device, not by a task. So the executor only ever reaches `WFI` while a device owes a wake, and assumption 3 says that wake comes.

**Eventual re-poll without fairness.** If the run queue is FIFO and every poll is total, a task that is queued is polled after at most as many polls as there are tasks ahead of it. A task that wakes itself goes to the back. The round-robin ready set that the executor uses (executor-design.md) gives the same bound, at most N - 1 other polls. That gives "eventually polled" without a latency bound or a fairness assumption on tasks. It does rest on WS1's bounded-arrival assumption (D10), since handlers can't be allowed to preempt thread mode forever.

### Two kinds of device obligation

Not every armed peripheral will fire. A timer compare or an ADC end-of-conversion, once started, fires unconditionally. A USART receive fires only if a byte arrives on the wire. So the device side needs a condition on the environment, as Rattle already has for input: "a program that reads to the end of a file terminates only if it assumes that input to be finite" (`logic/README.md`). The claim then reads: every pending task is owed a wake by its source, given that source's input. That is the honest meaning of "never stuck": no task waits for something that can't come, whatever the environment does.

## What WS5 needs from WS1

1. **Accounts for contexts and devices.** Obligations live in a thread's account (`RattleSpecs.Accounts`). We need an account for each handler context, and one for each interrupt line that the chip model owns, so that an obligation can move from a task to a device and from a device to its handler.
2. **A device liveness assumption beside bounded arrival.** D10 assumes each line fires finitely often in any window in which thread mode must progress. We also need the dual for armed lines: once armed, and given its input condition, a line eventually becomes pending. Both are assumptions on runs, so both would sit in the claim's `Assumed`.
3. **`WFI` as a wait.** A step that blocks until some enabled line is pending, masked or not. For accounting it works like a futex `wait`, and is allowed only while a device holds an obligation that is due.
4. **A progress statement for an endless `main`.** Something like: in every run that meets the assumptions, a task that is queued is polled after finitely many steps. Today neither `Terminates` nor `Deadlocked` can say this (`logic/semantics/README.md`, Not modeled).
5. **One provable indirect call.** `Waker::wake_by_ref` is `#[partial]`, and `Waker`'s methods are `unrestricted` in `library/core/specs/Allows.antt`. We'd add a sealed `StaticTask` whose `wake_by_ref` is total, doesn't panic, and has the `Owing` effect "discharge this obligation, push this header". We need only "a call through this one known vtable", not general function pointers (plan, decision 5).

## Questions for WS1, and their answers

WS1 answered on 20 Dec. Their design note and device shapes are in `rattle/logic/baremetal/DESIGN.md` and `src/Device.antt` (PR 13).


- Should a handler be a context with its own account, or should obligations held by a line be part of the chip's state in the platform, as system calls' tables are?
  **A context with its own account** (WS1 decision 5). The platform's chip state holds only the NVIC's pending and enabled bits and priorities, not obligations.
- Can the device liveness assumption be stated per line, with WS3's model giving the input condition, or does it have to be one global assumption?
  **Per line.** Each line has its own bounded-arrival condition, and WS3's device machine gives the input side through its `raises : State → line → Bool` field. The global assumption is their conjunction.
- Is FIFO plus total polls enough for the progress statement in point 4, or would you rather state progress per task with a measure?
  **FIFO plus total polls is enough** for phase 4. A measure per task can come later, if tasks get priorities.

The 64-bit atomics in `core` will be gated on `max_atomic_size`, as `no-heap-profile.md` asked (WS1's design note, section 9).
