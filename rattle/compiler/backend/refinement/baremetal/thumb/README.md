# The bare-metal claim on the Cortex-M33

The target-generic parts of [`../compose`](../compose/README.md), made specific to the Cortex-M plug-in ([`codegen/plugins/armv8m`](../../../codegen/plugins/armv8m/README.md)). It is an AnTT library, `RattleBaremetalThumb`.

| Module | Says |
|---|---|
| `Core` | `thumb-implements`: for a host whose plug-in is `thumb`, what the shared core proves over the Core Machine (`core_implements`), lifted by the plug-in's `Simulates` (`lift-core`), holds over the Thumb processor with the core's calling convention (`machine_of thumb (core_abi thumb)`). `thumb-implements-anyway` is the stronger statement, for code that an interrupt may preempt before any instruction ([`handlers`](../handlers/README.md)), from the plug-in's `simulates-anyway`. `thumb-widens` is what gives the other from it. Also the parts of `Host` that are about the plug-in alone, proved for `thumb`: little-endian, a pointer is a word, pages are not empty, and every address MIR uses is below 2^32 |
| `Bound` | The stack bound on the Cortex-M33 (M9). `thumb-stack-bound-region`: from `IsCore` for the program and the compiler's check passed for the stack region's size (`fits frames rank functions main setting.stack.size ≡ true`, every caller listed), `main` entered at the top of the stack region runs on the Thumb processor as a whole thread, each call in it entered with room for what its callee needs (`SimulationInRoom`). `thumb-stack-bound` takes any size below `main`'s `frame_top` |

`thumb-implements`, `thumb-stack-bound` and `thumb-stack-bound-region` use no axioms:

```sh
export ANTT_CACHE_DIR=$(mktemp -d)
antt check src
antt-core --allow-native-ext nat,char,string --show RattleBaremetalThumb.Core.thumb-implements $ANTT_CACHE_DIR
```

[`chip`](../chip/README.md) joins the start code's run to `main`'s, which gives one thread on the chip, and [`interrupted`](../interrupted/README.md) does it with interrupt handlers. Still to come: the rest of `Host` for an image (`links_after`, that code lies at even addresses with a link below 2^32, and `has_target`).
