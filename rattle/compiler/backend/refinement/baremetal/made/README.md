# What `rattle build` makes

`Made` is what the build makes, as the proofs see it: what flash holds, the range that may be
executed, where each routine and static starts, `main`'s stack, the start code with its settings,
the stack check's frames and needs, and each line that has a handler with its veneer.
`setting_of` is the `Setting` that the generated code runs in.

`Linked.antt` is what the linker's crates give of it, also with no chip model: `lay_out`'s image
(`LaidOut`), what flash holds (`flashed`), the start code's bytes (`laid`), and how they set
`Made`'s flash, code, stack, settings and entries. Its definitions restate the crates' specs.

It names nothing of the chip model, so the compiler's crates can state what their results give of
it. [`built`](../built/README.md) reads the chip theorem's `Build` off it.
