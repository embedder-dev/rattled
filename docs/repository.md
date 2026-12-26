# Working in this repository

## Branches and merges

- `main` takes changes only through pull requests. Nobody pushes to it directly, force-pushes it or deletes it.
- A pull request merges when the **CI passed** check is green and it has been reviewed. That check is the only one branch rules require. It passes when every job that the diff reaches has passed, and skipped jobs count as passed.
- Work happens on short-lived branches, one per task. Agents use `claude/<topic>`.
- `.github/CODEOWNERS` routes each path to its reviewers (see [Owners](#owners)). There is one maintainer for now, and agents commit under the maintainer's GitHub identity, so GitHub won't count an approval on those pull requests. The rules therefore require none.

Branch rules to set on `main` (Settings, then Rules, then Rulesets): require a pull request before merging with 0 approvals, require the status check `CI passed`, block force pushes, and restrict deletions.

## Commits and pull requests

Claude Code agents do the implementation work. Their commits are authored under the maintainer's GitHub identity and end with this trailer:

```
Co-Authored-By: Embedder-Agent <agent@embedder.dev>
```

Pull request descriptions end with `Generated with [Embedder](https://github.com/Embedder-Agent)`.

## Owners

Each part of the code has an owners file in [`owners/`](../owners), such as `chips.toml`, whose `stream` is the file's name. It lists the part's paths, its reviewers, and its *trusted* paths: code that a proof relies on without proving, such as the semantics, the bare-metal claim, the chip models and the validation records. A person reads every change to a trusted path. `backend.toml` has `default = true`, so it owns every path that no other file claims.

After editing an owners file, run `ci/owners.py` to regenerate `.github/CODEOWNERS`. CI fails if the two disagree, if two files claim the same path, or if a trusted path lies outside its file's paths.

## Upstream

Upstream is a research preview that doesn't accept contributions, and we don't send changes back. We take upstream fixes only through a deliberate merge in its own pull request:

```sh
git remote add upstream https://github.com/anthropics/rattle.git
git fetch upstream main
git switch -c claude/merge-upstream-$(git rev-parse --short upstream/main) && git merge upstream/main
```

Keep our changes in new crates and folders where we can (for example `compiler/backend/codegen/core` and `codegen/plugins/armv8m`), so that these merges stay small.

## Licence headers

Upstream files keep their Apache-2.0 header, and the top-level `NOTICE` keeps upstream's text, with Embedder's attribution above it. When we change an upstream file, we add a line under its header that says so, as Apache-2.0 section 4(b) asks:

```
# Modified by Embedder, 2026: <what changed>
```

Many changed files don't have that line yet, so [`MODIFICATIONS.md`](../MODIFICATIONS.md) lists every upstream file that we changed or removed. Run `ci/modifications.sh` to write it again.

New files follow Embedder's convention and have no header, unless they're adapted from a file of upstream's. Those keep upstream's header.

## Chip models stay separable

`chip-model/` depends only on Lean and AnTT's libraries, so it can be split out later. `ci/check-repo.sh` fails if a source file there names a Rattle path or module. The bridge to the compiler lives on the Rattle side.
