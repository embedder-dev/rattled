# Errata tokens on a made-up erratum

The two kinds of token from [docs/ws5/errata-tokens.md](../../../../../docs/ws5/errata-tokens.md), on the erratum of [`hal/model/src/Stale.antt`](../../model/src/Stale.antt): on the affected revision, the first read after the clock is enabled may be wrong.

| Test | What it shows |
|---|---|
| `fake_erratum` | `first_sample` enables, settles and reads, and is proved to give 42 on both revisions. `first_sample_unaffected` waives the workaround and is proved only where `affected` is false. `sample_later` holds the evidence across an `await`. |
| `errors/forgotten` | A driver can't let the obligation go: it is linear. |
| `errors/across_await` | Nor can it keep a local obligation across an `await`. |

With `waive` in place of `settle` in `first_sample`, the build refuses it at `waive`'s precondition, and prints the affected revision as the counterexample:

```
goal waive-settled-requires, line 21 : ⟦self.now.affected ≡ false⟧ where self = { now = borrow-enable.new; }
  -- at `known.borrow-enable.new.affected` = `std.Bool.true`, `known.args.sensor.old.affected` = `std.Bool.true`, ...
```

```sh
bazel test //library/hal/tests/fake_erratum/...
```
