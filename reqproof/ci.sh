#!/bin/bash
# reqproof's CI: lint, format and types, the tests, and a compiled binary's smoke test.
# Installs Bun if it's missing.
set -euo pipefail

bun_version=1.4.4
cd "$(dirname "$0")"

if ! command -v bun > /dev/null; then
  curl -fsSL https://bun.sh/install | bash -s "bun-v$bun_version"
  export PATH=$HOME/.bun/bin:$PATH
fi

bun install --frozen-lockfile
bun run check
bun test
bun run build
./dist/reqproof --version
