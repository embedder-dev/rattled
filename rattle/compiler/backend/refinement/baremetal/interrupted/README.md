# The chip's runs with interrupts, explained by MIR's

On the STM32H563 with its exceptions, every state of every run from reset, up to the hook, is a point of a run of MIR's core with interrupt handlers, with the same device accesses in the same order. MIR has ended if the core is at the hook. A handler may start before any instruction that PRIMASK and the active handlers let it preempt, handlers may nest, and `main` and the handlers may share memory: atomics as they like, and plain accesses that don't race. It is an AnTT library, `RattleBaremetalInterrupted`.

`Theorem.explained`: for a build `b` that meets `Facts b`, every run of `xchip` that gets to a state with the accesses `made` is explained (`IsExplainedOnCore`, from the trusted [`RattleBaremetalClaim.Handlers`](../claim/README.md)). It rests only on `Prim.Axiom.lem`.

`explained_on_core` puts together three parts (`Parts`), one for each kind of code: compiled code (`CodePart`, by `Compiled`), the four routines (`RoutinePart`, by `Routine`), and the start code before `main` and after it (`StartPart`, by `Start`).

## What it takes as given

`Build` has the records. `Facts b` is about one program and its image:

| Fact | From |
|---|---|
| `layout`, `start_code`, `hook_off_code`, `hook_off_veneers`, `no_overflow`: the image's layout and its start code, as for [`chip`](../chip/README.md) | the linker |
| `has_lines`: each line with a handler has its vector, which names a veneer that calls the handler | the linker |
| `routines`: the image's routines are the program's functions, the panic routine and the four of a bare-metal program, and MIR calls them with arguments that they take | the linker, and WS1's verdict |
| `covers`, `code`: the generated code is `CoreImplementsAnyway` within its frames, on any part of the stack | the shared core, by [`thumb`](../thumb/README.md) |
| `on_nvic`, `raises`: MIR's chip has the H5's NVIC, and allows each line that a device raises | the chip that the program is verified for |
| `never_faults`: no run of MIR's core is undefined. An enabled line with no handler is, and so is a race between a handler and `main` | a verdict on the core with its handlers (`IsVerifiedOnCore`) |
| `no_nmi`: the NMI never pends. The H5 raises it on a flash ECC error, which its erratum 2.2.18 can cause on some revisions | a claim about the program on its revision |
| `has_room`: where a line may preempt, what the contexts below it leave has 76 bytes and what the handler needs: 36 for the frame, 24 for the veneer, 8 for what the preempted context's end uses below the `sp` that its code left, and 8 for the panic routine's own call. `main` leaves `spare_main`, and a handler leaves what it doesn't take itself (`spare_of`). A line is never active twice, so 8 and, for each line with a handler, 68 and what its handler needs is enough for `spare_main`, whatever priorities the program sets | the stack check |
| `unmasks`: a handler returns with interrupts unmasked, as it found them. `mask_interrupts` reads PRIMASK and sets it two instructions later, so it would answer wrongly if a handler between them changed it | a clause of the verdict |

The premises about MIR's core are all about cores that a run gets to with no handler returning asleep (`Reached`), and the run that explains the accesses is such a run too (`IsExplainedAwake`). So the program may stand for another that a verdict is about ([`specialized`](../specialized/README.md)). The Thumb verdict of today (`IsVerifiedOnEveryChip`) covers only runs with no handler, so for a program with handlers it gives neither `never_faults` nor `unmasks`.

## How a run is followed

The invariant (`Holds`) has three phases: the start code before `main`, the program (`Live`), and the start code's end with interrupts masked. While the program runs, the chip is beside MIR's core (`Scene`): what every context knows of memory is `Shared` ([`handlers`](../handlers/README.md)), and PRIMASK, the active handlers, the pending lines and the accesses match ([`preempted`](../preempted/README.md)'s `Matches`).

The contexts are a tower (`Tower`): `main` at the ground, and each handler over the one that it preempted. The innermost one is at an activity: in compiled code, in a routine, in its veneer, or ending. Each kind of activity says the same three things (`Carries`): what holds where a handler may start (`Rests`), that the core is in the image's code, and what a step of the chip leads to (`After`). An activity speaks only of its own context, so it still holds when a handler has come and gone.

| Module | Has |
|---|---|
| `Build` | the program and its image (`Build`), and the premises (`Facts`) |
| `Scene`, `Code`, `Parts` | the statements that the parts share |
| `Compiled` | `code_part`, for compiled code |
| `Routine` | `routines`, for a routine from its call to its return |
| `Start` | `start_part`, for the start code: `Booting` before `main`, `Ending` from a context's end until interrupts are masked, and `Masked` from there to the hook |
| `Follow` | how one step of the chip follows the code beside it |
| `Enter`, `Veneer`, `InVeneer`, `Call` | a handler starts, goes through its veneer, and is called |
| `Finish`, `Leave` | the handler's code returns to the veneer, and the exception returns to the context below |
| `Tower`, `Below` | the contexts, and that the preempted ones stay as they were |
| `Settle`, `Further`, `Onward`, `Step` | MIR's own steps up to the next activity, and one step of the chip in any of them |
| `Placed` | the veneers' code and the vectors in the chip's memory |
| `Theorem` | the invariant holds of every run, and explains it |

The chip model has to be staged first, as [`model/source/chip/README.md`](../../model/source/chip/README.md) says.

```sh
export ANTT_CACHE_DIR=$(mktemp -d)
antt check src
antt-core --allow-native-ext nat,char,string --allow-axioms Prim.Axiom.lem,Prim.Axiom.ac,Stm32h5Lean.Base.Choice.eps \
  --show RattleBaremetalInterrupted.Theorem.explained $ANTT_CACHE_DIR
```
