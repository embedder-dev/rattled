# The stack on bare metal (M9)

On the Cortex-M nothing checks the stack while the program runs, and there is no guard region. So the shared core reports how much stack each function uses, the compiler refuses recursion and checks that the most that `main` can need fits in the chip map's stack region, and each function's proof is given that much room on entry. This replaces the x86 rule that the code may abort for lack of stack at any call.

| Module | Says |
|---|---|
| `Frames` | `Frames`, what the core reports: each function's `frame` (the most bytes its own code uses below the `frame_top` it was entered with) and its `calls` (every function it may call, directly or through a pointer). `Covers frames need`: room for each function's frame and, on top of it, for each callee. `need`, computed along an order with each callee first (`Ranked`), covers the frames (`need-covers`) and is the least amount that does (`need-least`), so any two such orders give the same amounts (`need-unique`). `fits` is the check that the compiler runs, and `fits-sound` says what it gives |
| `Within` | `ImplementsWithin`: today's `Implements`, given `HasRoom` on entry (`stack.start + need f ≤ frame_top`), and with every call that the function makes going to one of its listed callees with room for that callee (`CallsWithin`). `CoreImplements`: every function is `ImplementsWithin` for any `need` that covers the frames. This is what the shared core (M5) proves, over the Core Machine |
| `Compose` | `functions_compose_within`: functions that are implemented within their frames compose into a `WholeSimulation` of the thread, as `RattleFunction.Proofs.Compose` does for `Implements`. `functions_compose_in_room` adds that each point of the thread lies inside a call that began with room for its callee (`SimulationInRoom`) |
| `Bound` | The stack-bound theorem. `stack-bound`: given `CoreImplements` and the compiler's check (`fits … ≡ true`, with every caller listed), a call of `main` with `stack_size` bytes below its `frame_top` runs as a whole thread, each call in it entered with room for what its callee needs. `stack-bound-region` is the same with the check run for the stack region's size and `main` entered at the region's top, as the start code enters it. `room-for-frame`: such a call has room for the callee's own frame, so no function's code reaches below the stack's start |

Routines (device accesses, masking, `report`, `panic`) are not functions here: the runtime's stubs (M7) promise to use no stack below their `frame_top`. The image has no `overflow` routine, so no function's proof can end in `aborts`, and each one has to keep within its frame.

All of this is proved, with no axioms. `tests/` has small call graphs: the amounts the check computes, a build that fits exactly and one a byte short, recursion refused, and two orders of one graph that give the same bound.

```
antt check src && (cd tests && antt check src)
```
