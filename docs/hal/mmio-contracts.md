# MMIO contracts: the style, on GPIO ODR and BSRR

This note shows how a HAL function's contract talks about registers. It uses the semantics' device events and machines (`rattle/logic/baremetal`), and is worked through on one GPIO port's ODR and BSRR. The proofs are in [`rattle/library/hal/model`](../../rattle/library/hal/model/README.md) (for any chip) and [`rattle/library/chips/stm32h5/model`](../../rattle/library/chips/stm32h5/model/README.md), and pass.

## The two halves

Each register access states its exact event, and each driver states an abstract change of the peripheral's state. Clients then depend only on the abstract one. In the semantics' terms, a peripheral is a `DeviceMachine`: a set of states, the reset states, and `after`, which lists the states that one event can lead to. A trace can reach a list of states (`possible`), with one entry per revision or per choice that the model leaves open. Two notions connect events to states ([`Acting.antt`](../../rattle/library/hal/model/src/Acting.antt)):

- **`Acts machine event f`.** From every state, the machine takes `event` in exactly one way, to `f now`. Then `possible-acts` gives `possible (seen ++ [event]) ≡ map f (possible seen)` for every trace `seen`. That equation is the abstract half: a driver promises `f`, and nothing about the trace before it.
- **`Shows machine address size view`.** A read gives `view now` in the state it reads. Then `reads-all` says: if every reachable state has a property through `view`, any value that the model allows a read to return has it too. That is the client's half: it learns what a later read returns without naming the writes in between.

For GPIO ([`Gpio.antt`](../../rattle/library/chips/stm32h5/model/src/Gpio.antt)), the state is ODR. A BSRR write `Acts` as `set_reset`: each BRy clears ODy, then each BSy sets it, so a set wins (RM0481 13.4.7). ODR `Shows` the state itself. Both facts are proved once, for every port and value, so a generated accessor gets them for free.

## A driver contract

[`Pins.antt`](../../rattle/library/chips/stm32h5/model/src/Pins.antt) states `set_high` as a driver would promise it:

| Half | What it says | Proved as |
|---|---|---|
| Exact | One write of `2^pin` to the port's BSRR, and no other device call | `set_high-event` (the clause below) |
| Abstract | ODR becomes `set_high pin ODR` | `set_high-acts` |
| Digit by digit | The pin is high, and the other 15 pins keep their level | `set_high-high`, `set_high-keeps` |
| For the client | A later read of ODR shows the pin high, after any trace | `high_after_set` |
| For the client | A pin read before keeps its level | `others_kept` |

In Rattle, the contract looks like this sketch, with a typed pin. The drivers in [`stm32h5_drivers`](../../rattle/library/chips/stm32h5/drivers/README.md) have the same clause, spelled `Does io.old io.new [ … ]`, over plain numbers:

```rattle
impl<const PORT: usize> Pin<PORT, Output> {
    pub fn set_high(&mut self)
        requires { self.pin < 16 }
        ensures io { specs.devices.Writes io.old io.new [ set_high-event PORT self.pin ] }
        panics_only_if { ⊥ }
    {
        unsafe { write_volatile(bsrr(PORT), 1 << self.pin) }
    }
}
```

The `ensures io` clause states only the exact half. The abstract half follows from it through `set_high-acts` and `possible-acts`, and is proved once in the model, not in each caller. So when a revision's erratum adds a step to a driver, its callers' proofs don't change.

## Why BSRR

[`Examples.antt`](../../rattle/library/chips/stm32h5/model/src/Examples.antt) has the case that matters with interrupts. Say a task sets pin 0 by reading ODR and writing it back, and a handler sets pin 1 through BSRR in between. Then the trace `[read ODR 0, write BSRR 2, write ODR 1]` leaves ODR at 1, and the model refuses a read of 3 (`lost_update`). With one BSRR write each, both pins are set in either order (`both_kept`). So the HAL's pin functions write BSRR only, and need no critical section, as RM0481 13.3.4 says. A read-modify-write of ODR is never offered.

## What is left out, and when it comes

- **The rest of the port.** MODER, OTYPER, IDR, AFR, LCKR and BRR aren't owned, so an access to them faults. That matches the chip model's rule that what isn't modelled is stuck. The H5 model has whole ports, and its `writeGpio` for BSRR is the same function as `set_reset`. A bridge that proves `Acts` and `Shows` against it is still to do.
- **Pin levels.** the chip model's model shows each change of a driven level as an event. Here the machine has no outputs, so a requirement about a pin's level is about ODR for now. Outputs could become a third platform row (DESIGN.md §3).
- **Revisions.** The GPIO's only erratum, ES0565 2.3.1 (PA1's input hysteresis on revision A), is electrical, so the machine has one reset state. A machine whose reset states differ per revision works unchanged, since `possible` tracks a list of states (`logic/baremetal/tests/src/Gpio.antt` shows this).
- **Generated lemmas.** The generated accessors state the exact half ([halgen-input.md](halgen-input.md)). One `Acts` per writable register and one `Shows` per readable one aren't generated yet.
