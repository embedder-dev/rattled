# What a verdict says of the specialized program

A verdict is about the program that the crates' MIR makes up. The build may compile another: the specializer inlines calls, and gives generic functions instances under new ids. The two programs differ, so the chip theorem's premises about the compiled program don't follow by equality.

`Follows new source main` is what the chip theorem needs of the pair. Whatever `new` may have done so far, `source` may have done with the same trace, and has returned or panicked if `new` has. No run of `new` faults. `always` then gives the claim's clause for every trace.

| File | Has |
|---|---|
| `Sound.antt` | `Follows`, `follows` for any `AreSpecialized source functions`, and `follows_the_verdict` for the program of a verdict on a chip (`checked`) |
| `Explained.antt` | `explained_by_source`: accesses that the chip theorem explains by a run of `new` on the core, with no handlers, are explained by `source`. `keeps_claim`: they meet the verdict's claim |
| `Traces.antt` | `run_of_source`: the optimizer's simulation, followed up to any state of a run. The optimizer's own theorem is about whole fair runs and runs that end |
| `Hides.antt` | The specializer's functions refine their origins. It copies a private lemma of `passes/quick-specialize/theory`. Changing that library would have every optimizing crate checked again |
| `Calls.antt` | `chip_ignores_ids`: the chip's system calls don't depend on the ids of memory's blocks, which the simulation asks of the platform |

With interrupt handlers the runs are the core's, and these files say the same of them:

| File | Has |
|---|---|
| `OnCore.antt` | `run_on_core`: whatever one core running `new` may have done, one running `source` may have done too, with the same handlers active and the same trace. The contexts are matched as the threads of the optimizer's simulation are, but only the innermost one has to have caught up. What contexts have released to later handlers is put aside (`Beside`), so that a store which the specializer dropped is never seen |
| `Views.antt` | The two cores' lists of what contexts have seen, side by side |
| `Handled.antt` | From a verdict on the source's core (`IsCorrectOnCore`): `sound_by_source` and `unmasks_by_source` are the chip theorem's premises about `new`, `explained_on_core_by_source` takes the theorem's result back to the source, and `keeps_claim_on_core` gives the claim. `unmasks_by_source` also takes `ReturnsUnmasked`, that the source's handlers return with interrupts unmasked |

These follow only runs in which no handler returns while it is asleep (`AwakeSteps`), as in every run that the chip theorem gives. `AreSpecialized` is a premise, which [`link/baremetal/specialized`](../../../link/baremetal/specialized/README.md) proves of what the specializer writes for a Thumb build.
