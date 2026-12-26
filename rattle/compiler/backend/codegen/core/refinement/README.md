# The shared core's refinement

The proof that the shared core's Core Machine code does what MIR does, for either word size, in AnTT. An interrupt may preempt the code before any op and overwrite the stack below `sp`, so each function is proved with [`ReachesAnyway`](../../../refinement/baremetal/handlers/README.md), which gives the statement with no interrupts too. It plays the part that `codegen/baseline/refinement` plays for baseline, over the Core Machine (`../machine`) in place of x86-64. [docs/backend/core-machine.md](../../../../../../docs/backend/core-machine.md) has the machine.

| Module | What it holds |
|---|---|
| `Ranges` | facts on ranges of numbers, copied from baseline's lemmas |
| `Values` | a scalar as the word a register holds: `word_type`, `to_word`, `IsWordSized` |
| `Integers` | Core Machine arithmetic agrees with MIR's on the integers that fit a word, for 32- and 64-bit words; the counterpart of baseline's `lemmas/Scalars/Integers` |
| `Convention` | the core's calling convention, as the `Abi` that both the Core Machine and the plug-in's processor take (`core_abi`) |
| `Fragments` | what a stretch of listed code is: `Is`, `IsWith`, `Binds`, `JumpTo`, `▹` and the rest |
| `Frame` | the frame plan: each type's `Repr`, and each local's home above or below `fp` |
| `Codegen` | homes, loads, stores and copies, and reading and writing a value of a local's type |
| `Place` | places, fields, elements and enum tags |
| `Number` | the scalar operators and casts on one word, `strict` ones with no check since MIR leaves their overflow undefined; two-word numbers' add, sub (`alu_pair`), mul (`multiply_wide`) and bitwise operators, with their loads and stores (`LoadLong`, `StoreLong`, `BinaryAssign`); saturating operators are refused for now |
| `Call` | calls, returns and the prologue |
| `Statement` | the code of each statement, and of a function |
| `Running` | `From`: a goal is reached from every state that shows a core view, and the lemmas that run MIR's moves and one Core Machine op at a time (`run_op`, `run_is`) |
| `Preempting` | what a handler may do to a function's code: nothing of the function's lies below `sp`, so its frame stands, and the code reads none of it |
| `Activation` | one call of a function on the Core Machine, and `At`: the goal is reached from here |
| `Top` | the bytes that the core may read or write lie below the top of the address space, so a load's or store's `fits_below` holds (`fits_of_each`, `fits_of_le`) |
| `Invariant` | what holds of the frame between statements: `Scope`, `IsFrame`, `HasValue`, `Ready` |
| `Homes` | where each home is, and that homes are apart |
| `Holding` | what keeps a value held as memory grows |
| `Changes` | the frame invariant survives writes to scratch and to one local's home |
| `Addresses` | an `fp`-relative address, modulo the word |
| `Stores` | the worked example: `run_store_scalar` runs `StoreScalar` and gives the new `Ready` |
| `Room` | a `with_storage` block's room in the fixed part, the scope that holds it (`holding`), and what MIR does after its body (`after_storage`) |
| `Scalars.Operators` | the word that each operator's code computes represents MIR's result (`binary_agrees`, `unary_agrees`) |
| `Scalars.Words` | the code for each operator leaves that word in `r0` (`run_word_binary`, `run_word_unary`) |
| `Scalars.Rvalues` | a unary or binary rvalue's value in `r0`, and its assignment (`unary_performs`, `word_binary_performs`) |
| `Scalars.Casts` | a cast keeps the word and a truncating one extends its low bits, and their assignments (`cast_performs`, `truncate_performs`) |
| `Scalars.Pairs` | the words that each two-word operator's code computes represent MIR's result, for 32- and 64-bit words (`long_agrees`) |
| `Scalars.Longs` | a two-word number's words from its home or a constant (`run_load_long`), each two-word operator's code (`run_long_operator`), the store into a home (`run_store_long`), and every binary assignment, two-word or not (`binary_performs`) |
| `Representing` | a scalar's word and its little-endian bytes (`Represents`, `byte_of`, `holds_of_represents`) |
| `Constants` | a constant's word and bytes, and that they hold its value |
| `Operands` | loading an operand into a register (`run_load_scalar_at`, `run_load_home_at`, `run_load_constant_at`) |
| `Copies` | copying a fixed number of bytes from a home (`run_copy_fixed`) |
| `Transfers` | `Read` and `Write` of an operand: `run_read`, `run_write_in`, and the bytes a write leaves (`source_bytes`, `source_holds`) |
| `Locating` | `run_place`: the place's pointer in the base register, as MIR's `with_place` finds it (`Located`) |
| `Statics` | a pointer to a static: `StaticAddress` leaves the address that the image gives the static, which is MIR's pointer (`static_pointer_performs`) |
| `FunctionPointers` | a pointer to a function: `FunctionAddress` leaves the address where the image enters the function when it is called through a pointer (`function_pointer_performs`) |
| `Accesses` | MIR's load and store through a pointer, as the core sees them (`after_load`, `after_store`) |
| `Typing` | a value's own type and layout (`own_layout`, `by_option`) |
| `Aggregates` | aggregates' encodings and what they hold |
| `Fitting` | a value moves just its type's bytes (`repr_size`, `typed_as`, `value_moves`) |
| `Loads` | store, load and address-of through a place, and their `CorrectStatement` (`store_correct`, `load_correct`, `address_of_correct`) |
| `Passing` | the calls leaf's `Moves`: `writes_out`, `passes_out`, `reads_in`, `has_room`, `fits_type`, `result_fits` |
| `Fields` | `Extract`: a field read from its static offset in a local's home (`extract_performs`) |
| `Constructs` | `Construct`: each field written in place, then the tag (`construct_performs`) |
| `Variants` | `ReadVariant` decodes a tag at any address (`run_read_variant`), and `VariantOf` and `VariantAt` (`variant_of_performs`, `variant_at_performs`) |
| `Assigns` | an operand assigned to a local: a scalar's whole word through `r0`, any other value's bytes by `Write` (`operand_performs`) |
| `Continuations` | where a statement runs (`Position`, `Fits`), what follows it (`Continuation`, `Continues`, `Leaves`, `Returns`), the loop invariant and `goal_in`; jumps, blocks, loops and exits |
| `Correct` | `CorrectStatement` and `CorrectBody`; `LeafProofs`, the obligations of the leaves; `statement_correct` and `body_correct` from them |
| `Function` | `FunctionLeaves`, what the leaves owe (statements, the return, the prologue); `simulates`: an activation's code simulates its MIR, with every call meeting `Allowed` |
| `Prologue` | the prologue: its four instructions save the caller's `fp` and take the fixed part, while MIR picks the callee, reserves, checks the result's and the arguments' types and starts the body; `prologue_correct` is `FunctionLeaves.prologue` |
| `Branches` | `abort_correct` and `cond_correct`; `go_branch` runs a `branch_if`, `run_load_word` a `LoadWord` |
| `Switches` | `switch_correct`: the scalar in `r0` is compared with each arm's keys, and `key_test` shows a key's word matches just when its bits do |
| `Storage` | `storage_correct`: MIR makes the block in its room on any target, the code stores its address, and the body runs in a scope that holds it; `frees_storage` (`FunctionLeaves.storage`) frees it however MIR leaves |
| `SystemCalls` | an assignment from a system call: the arguments passed as for a call, a call of the linker's routine for it, which the simulation takes as one step (`by_routine`), and its answer, a signed word, read into the target's home (`system_call_performs`). The room includes the link that the call pushes (`rvalue_room`) |
| `Synchronizing` | an atomic access runs as one step of the core, before and after which others may have changed the memory that they share (`go_atomic`) |
| `Atomic`, `Atomics` | an atomic load or store: the pointer in `r3`, then one load or store through it, for a scalar no wider than the word (`atomic_load_performs`, `atomic_store_performs`). The other atomic operations and fences are refused |
| `Leaves` | every leaf together: `assign_correct` for each assignment the core compiles, `leaf_proofs` (`LeafProofs`) and `function_leaves` (`FunctionLeaves`), for any activation and whatever its calls must meet |

On a 32-bit word, `u64` and `i64` take two words, as `u128` does on x86-64, so baseline's lemmas for two-word numbers carry over as the 64-bit path.

## Checking it

```
antt check src
```

Bazel: `bazel build //compiler/backend/codegen/core/refinement` from `rattle/`.
