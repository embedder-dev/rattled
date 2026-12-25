# Errata tokens, tried on a made-up erratum

Week 2, task 5 of the WS5 plan. Decision 2 proposed two kinds of token for errata workarounds. This note tries both on a made-up erratum before WS3's overlays exist, and reports what works.

## The erratum

A peripheral has an enable register and a data register that holds 42. On the affected revision, the first read of the data register after its clock is enabled may give any value. Later reads are right. The workaround is one read after enabling, whose value is thrown away. The pattern, a step that has to follow another before the result can be trusted, is the common shape of a software workaround.

## In the device model

[`hal/model/src/Stale.antt`](../../rattle/library/hal/model/src/Stale.antt) states it as one of WS1's device machines. Its reset states are one per revision, so a proof over both revisions has to hold on each, and a proof for one revision is a machine with that reset state alone. Three facts are proved:

| Fact | What it means for a driver |
|---|---|
| `stale_first_read` | Over both revisions, the model allows "enable, then read 7". A driver without the workaround can't promise 42. |
| `workaround-reads_sample` | Over both revisions, after "enable, read anything", the next read gives 42. |
| `unaffected-reads_sample` | On the unaffected revision alone, the first read after enabling gives 42. |

This is the overlay rule WS3 uses: an erratum only adds behaviour, here the stale read, and only the affected revision's reset state allows it.

## In Rattle: the two kinds

[`hal/tests/fake_erratum`](../../rattle/library/hal/tests/fake_erratum/README.md) has the driver side. Until WS1's D4 lets contracts name device calls, the peripheral's state is a struct, and a spoiled read returns `noise`, which the driver doesn't choose. Every function in it is proved.

- **Obligation, `MustSettle`.** `enable` returns one. It is linear, so a driver that drops it doesn't compile (`errors/forgotten`). Only `settle` (the dummy read) takes it, or `waive`, whose precondition says the sensor is unaffected. It fits a step that has to follow within one call.
- **Evidence, `Settled`.** `settle` and `waive` return one. It is `Copy` with a private field, so only the driver module makes it, and `read` takes it. A handle can hold it across an `await` (`sample_later`).

The demo moment works as the plan wants it. In `first_sample`, which must give 42 on both revisions, replacing `settle` with `waive` makes the build fail at `waive`'s precondition. The prover prints the affected revision as the counterexample (`known.args.sensor.old.affected = true`). The same driver with `waive` proves when its precondition says the sensor is unaffected (`first_sample_unaffected`).

## What we learned

1. **Linear obligations can't cross an `await`, as the plan expected.** A local `MustSettle` kept across an `await` is refused (`errors/across_await`). So obligations stay inside synchronous driver calls, and evidence is what an async driver keeps. One surprise: a linear argument of an `async fn` does compile when the body awaits before using it. That is no hole: the future then holds the obligation and is itself linear, so dropping it doesn't compile either (checked). But the executor's tasks have to be `Drop`, since a task may be cancelled. So such a driver can't be spawned, and the rule "no obligations in async signatures" should be a lint in the HAL.
2. **The token is the API's mark, and the precondition is the proof.** `read`'s contract still says `stale ≡ false`. The prover checks that, not the token. The token makes the workaround visible in the types, so a caller can't reach `read` without `settle` or `waive`. Once D4 lands, the precondition becomes a fact about the device trace, which is what `workaround-reads_sample` gives.
3. **Revision as a runtime field is a stand-in.** Here `affected` is a field so that one program covers both revisions. With WS1's `#![chip(.., revisions(..))]` (D2) it becomes a fact of the build: `waive`'s precondition holds or fails for the chosen revision set, and the H5's rev X build gets the evidence for free where an erratum doesn't apply.
4. **No change to `core` was needed.** Linearity, `Copy` and privacy are enough. The plan's `library/hal` token machinery is a naming convention plus the lint in point 1, not new language features.

## Next

- Move the tokens into `library/hal` once there is a real driver to hang them on, after D4.
- Use the first real erratum in a modelled peripheral. On rev X that is USART 2.16.1 (`rxStopBitGlitch`) or TIM1 2.10.1 (`breakPinMissesShortPulse`). Both are "may also do X" overlays with no software workaround, so they become obligations on the application (for example "don't rely on the break pin"), not driver steps. 2.2.18 (FLASH and PWR, revisions A and Z only) has a sequencing workaround, "change VOS from SRAM", which fits an obligation token, and it is WS7's proof demo.
