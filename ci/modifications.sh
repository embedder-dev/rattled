#!/bin/bash
# Writes MODIFICATIONS.md: the files of upstream Rattle that this repository changes or removes, as
# Apache-2.0 section 4(b) asks. It compares the working tree with upstream's release commit, which
# is an ancestor of main.
set -euo pipefail

cd "$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"
upstream=3237c1496bb7566637d2bacf51c67d8c984d4e56
git cat-file -e "$upstream^{commit}" 2> /dev/null || git fetch --quiet --depth=1 origin "$upstream"

list() { git diff --no-renames --name-only --diff-filter="$1" "$upstream" -- . ':!MODIFICATIONS.md' | sed 's/.*/- `&`/'; }
{
  cat <<MD
# Changes to Rattle's files

Rattled is a modified version of [Rattle](https://github.com/anthropics/rattle), Copyright 2026 Anthropic PBC, under the Apache License 2.0. Embedder Tech Inc. changed or removed the files below in 2026, starting from upstream's commit \`$upstream\`. Every other file is either upstream's, unchanged, or new in Rattled.

\`ci/modifications.sh\` writes this page.

## Changed

$(list MT)

## Removed

$(list D)
MD
} > MODIFICATIONS.md.new
mv MODIFICATIONS.md.new MODIFICATIONS.md
