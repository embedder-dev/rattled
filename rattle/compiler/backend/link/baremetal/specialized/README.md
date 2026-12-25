# The specializer, for a Cortex-M chip

The Thumb build has no shared generic code, so each generic function that a program calls needs an instance of its own. `specialize` runs [the specializer](../../../passes/quick-specialize/README.md) from the program's roots and lists the functions that it wrote: new versions of the crates' functions, which may inline others, and instances under new ids.

The contract (`AreVersionsFor`): the crates' linked program with these functions in place of its own is a specialization of it (`AreSpecialized`), whatever the system calls do. [`refinement/baremetal/specialized`](../../../refinement/baremetal/specialized/README.md) takes that, and gives what a verdict on the crates says of the new program.

| File | Does |
|---|---|
| `src/walk.rt` | Specializes each function that the roots reach and writes each instance that waits, until none does |
| `src/check.rt` | Checks that all the specializer read is the crates', that no instance has the id of a function, and that each instance that is called was written. The specializer's contract only holds of a program that has what it read |
| `src/shelf.rt` | The crates' items, as the specializer looks them up |
| `lemmas/` | `Working` and `Walking` follow the specializer's session, like those of [`build/specializing`](../../../build/specializing), which are about its own worker and x86-64. `Theorem` gives `AreVersionsFor` |

It refuses crates in which two items share an id, and a program that needs an instance too large to write. It buys no copies of callees behind a `dyn` or a function pointer.

## Checking it

```
bazel run //compiler/backend/link/baremetal/specialized:link_baremetal_specialized.dev
bazel test //compiler/backend/link/baremetal/specialized:link_baremetal_specialized_test
```
