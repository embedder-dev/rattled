# The items of a bare-metal image

`assemble` ([`made/`](../made/README.md)) compiles a list of items: an id, a function and the layouts of its types. The chip theorem asks that each item is the function that the image's program has under that id, with layouts that are sound there. This crate loads such items and proves both. A function comes from the versions that the specializer wrote ([`specialized/`](../specialized/README.md)), or else from its crate.

| Item | Does |
|---|---|
| `declared_items` | What the crates declare, for working out layouts. It refuses crates in which two declarations share an id |
| `load` | The functions with the given ids, in order, each with its layouts for the Thumb target. It refuses crates or versions in which two functions share an id, an id with no function, and a type with no layout |
| `items_of` | The loaded functions as the driver's `Item`s |
| `specs/Program.antt` | `built`: the linked program with the new versions, which with none is the linked program itself. `IsFrom`: the function that it has under the id, and sound layouts (`IsForOn`) for what it declares |
| `lemmas/Given.antt` | `on_target`, `has_functions` and `are_sound`: the fields of `MirGiven`, for any program equal to `built limits calls crates versions`, whatever `calls` is |

The caller picks the ids, and nothing here says that they are enough. The driver refuses a program that calls a function which isn't among its items.

[`program/`](../program/README.md) compiles these items. What a verdict on the crates says of `built` is in [`refinement/baremetal/specialized`](../../../refinement/baremetal/specialized/README.md).

## Checking it

```
bazel run //compiler/backend/link/baremetal/items:link_baremetal_items.dev
bazel test //compiler/backend/link/baremetal/items:link_baremetal_items_test
```
