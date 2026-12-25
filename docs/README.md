# Inside the repository

Rattled is Embedder's fork of [anthropics/rattle](https://github.com/anthropics/rattle), extended for embedded targets. Start with [the README](../README.md); this page is the map for people who work on the code. It holds the Rattle tree as upstream lays it out, plus a folder for each workstream that lives outside the compiler.

| Folder | Contents | Stream |
|---|---|---|
| `rattle/`, `antt/`, `x86-model/`, `skills/` | Rattle, AnTT and the x86 model, from upstream, with our changes | WS1, WS2, WS5 |
| [`chip-model/`](../chip-model/README.md) | Chip models in Lean and AnTT, starting with the STM32H5 | WS3 |
| [`validation/`](../validation/README.md) | The case format, generators and run records that check models against silicon | WS4 |
| [`reqproof/`](../reqproof/README.md) | The requirements-to-proof CLI | WS6 |
| [`poc/`](../poc/README.md) | The phase 0 showcase on STM32H5 | WS7 |
| `bazel/` | Settings and scripts for the shared build: the remote cache and the compiler store | WS2 |
| `ci/`, `.github/` | CI scripts and the workflow | WS2 |
| `owners/` | One owners file per workstream; `.github/CODEOWNERS` is generated from them | WS2 |

- [rattle-readme.md](rattle-readme.md): upstream Rattle's own README
- [repository.md](repository.md): branches, commits, reviews, upstream merges and licence headers
- [ci.md](ci.md): what CI runs, the path filters, runners, and the one-time setup
- [build-cache.md](build-cache.md): the shared Bazel cache and compiler store, and who may write them
- [backend/](backend/README.md): the backend for embedded targets (WS2): the x86 inventory and the Core Machine
- [ws5/](ws5/README.md): notes from the HAL and executor stream
