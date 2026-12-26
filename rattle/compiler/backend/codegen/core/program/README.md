# The core's program-level driver

What the shared core does with a whole bare-metal program, as opposed to one function at a time. [docs/backend/baremetal-claim.md](../../../../../../docs/backend/baremetal-claim.md) has the claim that it serves.

| Module | Does |
|---|---|
| `program` | `compile_program`: compiles each function with the core's generator (`cm_backend::compile`), gives the stack check each one's id, `frame_size` and the functions that it calls, and runs it with `link` = two words for a function that isn't listed |
| `specs/Lemmas/Shapes.antt` | `shapes_are_sound`: the shapes the generator plans with are sound in each call, given the layouts' soundness there (`AreSoundOn`, which the layout pass's `IsForOn` gives) |
| `specs/Lemmas/Results.antt` | `call_result`: the result type of each call in an item's listing is concrete in the item's context. The generator says that it has a home (`IsCompiled.has_results`), and the layouts are sound there |
| `specs/Image.antt`, `specs/Lemmas/Core.antt` | `is_core`: the driver's results (`Driven`) and where the image puts each listing (`Lays`) give the shared core's `IsCore` over the frames the stack check was given |
| `thumb/` | `cm_program_thumb`: the listings as Thumb-2 bytes, one function after another, with the plug-in's `emit`. See [thumb/README.md](thumb/README.md) |
| `stack` | `stack_bound`: the stack check. It takes each function's id, frame and callees, ranks the call graph so that each callee comes first, and works out what `main` needs, refusing recursion, an unlisted callee, a repeated id, and anything that doesn't fit in the stack |

## What is proved and what is tested

- **Proved** (`cm_program_test`, in `//compiler:proved`): when `stack_bound` gives a bound, `fits (frames_of link entries) (rank_of entries ranks) (ids entries) main stack_size ≡ true`, the check of `RattleBaremetalStack.Frames` that the stack-bound theorem (`thumb-stack-bound-region`) takes. The bound is `need` for that rank, every callee is listed, the ids are distinct and `main` is listed. The ranks themselves come from rounds that aren't proved to find one: `is_ranked` checks them, so a wrong rank is refused, not trusted. Dropping a callee's need from a round, or letting a callee share its caller's rank, makes the proof fail.
- **Proved** (same test): when `compile_program` gives a program, each function's listing meets `IsCompiled` for its item, the entry the stack check was given is `entry_for id code` (its id, `frame_size` and the functions that its calls may go to), and the stack check's results above hold for those entries. A call through a pointer may go to every function that some listing makes a pointer to (`callees_in`), so the bound covers each of them, and recursion through a pointer is refused. So the frames are the ones that `IsCore`'s `has_frame` and `has_calls` name. Giving the check the prologue's `depth` instead of `frame_size` makes the proof fail. This rests on the generator's contract, whose own proof (`cm_backend_test`) is checked by hand, not in CI.
- **Proved** (same test): each item comes with its own layouts, loaded with its terms. `compile_program` refuses a function that has generic parameters or doesn't start at the top, one whose terms don't all have values, or one whose result is neither `()` nor has a home (`IsPlain`). With that, `is_core` turns `Driven` and `Lays` into `IsCore host (frames_of link entries)`, the premise of `thumb-stack-bound-region`. For each call the image enters, the plan is the one the item was compiled with, its context is the instantiation of its terms with no arguments (`item_context`), whose values the layouts' `has_values` gives, its shapes are sound by `shapes_are_sound`, every local and the result have a layout (`can_start`), and its frame and calls are the entry's. `Lays` asks that the image enters only the items, with no generic arguments, at the start of their listings, and that each listing is placed (`IsPlaced`). A call that the image has no entry for can't be an `IsEntry`, so no plan is needed for unknown callees or generic arguments.
- **Tested** (`tests/`, in CI): `Graphs.antt`'s tree needs 72 bytes from `main` whichever order the list has, and 71 is refused; a chain of 200 calls; recursion, an unlisted callee, a repeated id and an overflow are refused.

## Where it runs

`rattle_baremetal_binary` runs it on a proved program's MIR, through [`link/baremetal/program`](../../../link/baremetal/program/README.md). `rattle build` doesn't run it yet.

## Checking it

```
bazel run //compiler/backend/codegen/core/program:cm_program.dev
bazel test //compiler/backend/codegen/core/program:cm_program_test //compiler/backend/codegen/core/program/tests:cm_program_tests_run
```
