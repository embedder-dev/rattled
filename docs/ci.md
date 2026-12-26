# CI

One workflow, [`.github/workflows/ci.yml`](../.github/workflows/ci.yml), checks the whole repository. A pull request runs only the jobs that its diff reaches. A push to `main` and a manual run run every job.

| Job | Runs when the diff touches | Runner | What it does |
|---|---|---|---|
| Repository checks | always | light | Layout, owners files and `CODEOWNERS`, the chip-model boundary, and the tests of the CI scripts (`ci/check-repo.sh`) |
| Rattle compiler | `rattle/`, `antt/`, `x86-model/`, `bazel/`, `poc/` | heavy | Gets a compiler for the tree: from the store, by rebuilding from main's, or by a full bootstrap (`ci/compiler.sh`) |
| Wait for main's cache | when the compiler job ran | light | On a pull request whose compiler main is still checking every proof with, waits for main's results (`bazel/compiler-store.sh wait`). See [below](#warm-compilers) |
| Rattle tests and compiler proofs | `rattle/`, `antt/`, `x86-model/`, `bazel/` | heavy | `bazel test --define checked=off //...`, then `//compiler:proved` and `//compiler:verdicts` (`ci/rattle-tests.sh`) |
| Chip models | `chip-model/`, `antt/` | light | `chip-model/ci.sh`: `lake build --wfail` for every Lake project |
| Validation | `validation/` | light | `validation/ci.sh`: the format's checks and the generators' tests, on QEMU |
| reqproof | `reqproof/` | light | `reqproof/ci.sh`: types, lint, tests and the single-binary build |
| Compiler release | main, after the compiler job | light | Puts it in a draft release tagged `compiler-KEY`, with its sha256, logic key and provenance (`ci/release-compiler.sh`) |
| Showcase | `poc/` and everything Rattle reads | heavy | `poc/ci.sh`, with the compiler in place: the evidence report's tests, the showcase's build and its evidence |
| CI passed | always | light | Fails if any job above failed or was cancelled. This is the check that branch rules require |

The path filters are in [`ci/areas`](../ci/areas). A change to the workflow, its actions, `ci/areas`, `ci/changes.sh` or `ci/stream.sh` runs every job.

Each folder has its own checks: CI runs `<folder>/ci.sh` from that folder. The script finds its own tools, as `chip-model/ci.sh` installs elan. In the Showcase job, `BAZEL_CACHE_FLAGS` holds the flags that turn the shared cache on.

## Runners

Rattle is heavy. The upstream README asks for 12 cores and 32 GiB for a bootstrap that takes four to six hours, and 100 GB of disk for the tests, which take about 90 and 45 minutes. GitHub's standard runners for private repositories are far smaller, and GitHub-hosted jobs stop after six hours.

| Variable | Used for | If unset |
|---|---|---|
| `LIGHT_RUNNER` | the quick jobs | `ubuntu-24.04` |
| `HEAVY_RUNNER` | the compiler, Rattle and Showcase jobs | those jobs are skipped, and the run says so in a warning |

A heavy runner needs at least 12 cores, 32 GiB of memory and 100 GB of disk, with x86-64 Linux, rustup and the Google Cloud CLI. Register it as a self-hosted runner, and never on a public repository that takes pull requests from strangers. With the shared store, most runs fetch the compiler and take cached proof results, so the long jobs are rare: one full bootstrap on `main` each time the compiler's sources change.

Heavy jobs don't run for pull requests from forks.

## One-time setup

1. Set up the shared cache bucket and its two keys ([build-cache.md](build-cache.md#setting-it-up)).
2. Set up a heavy runner, and then set `HEAVY_RUNNER`. Do this after step 1, or every run that touches Rattle bootstraps on its own.
3. Add the branch rules on `main` ([repository.md](repository.md#branches-and-merges)).

## How a compiler gets into CI

A compiler checks every proof against the AnTT it links and the logic whose hashes it was built with, and it refuses any other logic (`compiler/proving/known-logic`). So `bazel/compiler-key.sh` computes two keys: the **compiler key** (every folder the bootstrap reads, apart from tests, examples, docs and library crates the compiler doesn't link) and the **logic key** (`antt/`, `x86-model/`, `rattle/bazel/`, `rattle/third_party/` (which those libraries link into), and the `src/` of each logic library that `//bazel:compiler_logic` and `//bazel:stated_logic` list, which are the ones whose hashes the compiler holds). `ci/compiler.sh` then:

| Situation | Pull request | Main |
|---|---|---|
| This tree's compiler is stored and [warm](#warm-compilers) | fetch it (seconds) | fetch it |
| Another compiler with this logic key is warm | fetch the newest such (seconds) | as below |
| A compiler is stored under this tree's compiler key | fetch it (seconds) | fetch it |
| Same logic key as main's last compiler | use main's last compiler as it is (seconds). It checks the PR's proofs, including those of changed compiler crates | rebuild from main's last compiler and publish it (about 45 minutes) |
| Different logic key | rebuild from main's last compiler (about 45 minutes) | rebuild and publish |
| No compiler stored yet, or a manual run with `full_bootstrap` | bootstrap from AnTT (4 to 6 hours) | bootstrap and publish |

The first two rows are skipped on a pull request labelled `rebuild-compiler`.

A rebuild takes about 28 minutes, and half of that was Cargo: building antt (stage 0), and linking antt into the image that every later stage joins to the compiler, with fat LTO. Neither changes unless antt, the bootstrap or the compiler's shims of antt do. So a rebuild takes each from the store when it's stored under a hash of all that it's built from, and main stores those that it builds (`bazel/bootstrap-cache.sh`, `cached` in `rattle/bootstrap/steps.sh`). A bootstrap from AnTT never takes them.

On a pull request that changes compiler crates but not the logic, the proofs of the changed crates are checked, but the new compiler itself isn't built or run until main rebuilds it. Add the label `rebuild-compiler` to a pull request to rebuild there too, for example when it changes what the compiler emits and tests should run through it.

Each stored compiler's `provenance.json` says whether it was `bootstrapped` from AnTT or `rebuilt` from an earlier compiler. A rebuilt compiler trusts the one it started from and has no theorem of its own. Before citing a verdict as evidence, use a bootstrapped compiler: start a manual run on main with `full_bootstrap` (`gh workflow run ci.yml --ref main -f full_bootstrap=true`). It bootstraps even when a compiler is stored for the tree. On another branch it does the same and publishes nothing.

To use main's compiler where the store can't be reached (a container with no cache key), take it from its draft release, which people with write access can see: `gh api repos/OWNER/REPO/releases --jq '.[] | select(.tag_name | startswith("compiler-")) | [.tag_name, .name, .body] | @tsv'` lists them, newest first. The release body gives the logic key, which must match `bazel/compiler-key.sh --logic` for your tree, and the sha256 to check the download against.

Once main's CI passes, the **Checked proofs** workflow (`.github/workflows/checked.yml`) checks the logic and every library crate again with that compiler and no cache (`rattle/bootstrap/pack-checked.sh`), and adds the results to the compiler's release as `checked.tar.gz`, with its sha256. It runs once per compiler, apart from CI, so main's next run doesn't wait for it. To take those proofs instead of checking std and everything below it, put the release's `rattle` in `rattle/build/`, then `tar -xzf checked.tar.gz -C rattle/build` and build with `--define checked=take`. Taken results are trusted as they are (`rattle/docs/THREAT_MODEL_DETAILS.md`), so cite nothing built that way as evidence.

Changing the compiler also changes an input of every Bazel action, so the first Rattle test run after it takes the full 90 plus 45 minutes. A pull request that uses main's compiler as it is keeps every cached result that its diff doesn't touch.

### Warm compilers

The compiler can't be left out of an action's key: every file that a compiler writes carries the hash of its sources, and another compiler refuses it. So each new compiler starts with an empty cache, and only main fills it. Before this, a pull request that started while main was filling it checked every proof again beside main, on the same runners, and threw its results away.

So the Rattle job on main marks its compiler in the store: `filling` when it starts, and `warm` once every test and proof has passed and been cached. Main also records, for each logic key, the newest warm compiler with that logic. Then:

- A pull request whose logic key matches a warm compiler uses it, even when main has published a newer one that isn't warm yet. This is what main's compiler as it is already means (above): a compiler checks the proofs of any tree with its logic. A compiler change that keeps the logic, such as a change in the backend, then costs pull requests nothing; main checks everything with the new compiler, and pull requests move to it once that's done.
- A pull request whose compiler main is filling the cache for, after a change of logic, waits for main in the Wait for main's cache job, on a light runner, and then takes main's results. It stops waiting four hours after main started, or when main fails or is cancelled, and checks everything itself.

The warm compiler can be older than the newest one. If a pull request needs what only a newer compiler has (main just added a language feature and uses it), label it `rebuild-compiler`.

## Testing the CI scripts

```sh
ci/check-repo.sh       # everything the Repository checks job runs
ci/tests/run.sh        # the tests of ci/changes.sh and ci/owners.py
git diff --name-only main | ci/changes.sh   # which jobs a branch would run
```
