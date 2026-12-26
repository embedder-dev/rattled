# lean2antt

Translates a chip's Lean model to AnTT, so that the Lean model stays the only source. It runs the translator that brought Lean's Mathlib to AnTT ([`antt/mathlib/tools/translate`](../../../antt/mathlib/tools/translate/README.md)) on a built Lake project, and AnTT checks the result again, in both of its kernels.

```bash
tools/lean2antt/translate.sh chips/stm32h5/lean Stm32h5Lean chips/stm32h5/lean2antt.txt chips/stm32h5/antt
```

The arguments are the Lake project, after `lake build`; the AnTT library's name; a file of the Lean constants to take, one on each line, which bring all that they use; and the folder whose `src/` it writes. That folder's `antt-project.json` is written by hand. It needs Lean 4.35.0, which the projects' `lean-toolchain` files pick; Cargo, for the translator; and AnTT built with `antt` and `antt-core`, in `ANTT_HOME` (default: this repository's `antt/`). Set `WORK` to keep the translator's work.

What to know about the output:

- **It is checked, not trusted.** A translation that AnTT refuses fails the script, and so does a root that doesn't check. CI translates again and fails if the committed `src/` differs; the output doesn't depend on the number of threads.
- **Propositions and types are encoded.** Lean's `Prop` is `Ω` and its types carry codes, as the translator's README explains. Lean's `Nat` and `Bool` are AnTT's own `ℕ` and `Bool`, and its pairs are `×`.
- **Arithmetic has twins.** Lean's `Nat.add` and its kin keep Lean's unary clauses. Where the model computes on large numbers, the translator adds twins over native arithmetic (`platform-nat`), each with a proof that it equals the original. Compute with the twins.
- **Axioms.** The library rests on excluded middle, choice and the translator's choice function `eps`, which `eps_exists` justifies from choice. Lean's three standard axioms map to these.
- **Limits.** AnTT's checker has 1 GiB of stack and 8 GiB of memory a declaration. A Lean proof that builds a very deep term can pass in Lean and not here; restate it in smaller lemmas, or leave it out of the roots.
