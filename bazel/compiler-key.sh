#!/bin/bash
# Prints the key of the Rattle compiler that ./bootstrap.sh would build from the committed tree.
# Two trees with the same key build the same compiler.
#
# With --logic [COMMIT], it prints instead the key of what a compiler holds fixed when it checks proofs: AnTT,
# which it links, and the logic libraries whose hashes it is built with (compiler/proving/known-logic
# refuses any other versions of them). Two trees with the same logic key can share a compiler for checking proofs, even when
# the compiler's own sources differ.
# It hashes antt/, x86-model/ and rattle/,
# leaving out rattle's tests, examples and docs, and every library crate that the compiler doesn't
# link: so a change to, say, library/hal doesn't cost a bootstrap. The bootstrap's own crates()
# lists the ones it links. Bump the salt to throw away every stored compiler.
set -euo pipefail

salt=1
cd "$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"

if [[ ${1:-} == --logic ]]; then
  commit=${2:-HEAD}
  # The libraries of //bazel:compiler_logic and //bazel:stated_logic, as bootstrap/steps.sh's hash_logic
  # reads them, and rattle/third_party, where some of their files are links to. Other logic libraries,
  # such as new ones, don't change what a compiler accepts.
  mapfile -t pinned < <(git show "$commit:rattle/bazel/BUILD.bazel" |
    sed -En '/name = "(compiler|stated)_logic"/,/^\)/ s|.*"//([^"]*)": "[^"]*",|\1|p' | cut -d: -f1 | grep -v '^antt$' | sort -u)
  [[ ${#pinned[@]} -gt 0 ]] || { echo "error: found no pinned logic libraries in rattle/bazel/BUILD.bazel" >&2; exit 1; }
  {
    echo "logic salt $salt"
    git ls-tree "$commit" -- antt x86-model rattle/bazel rattle/third_party
    for folder in "${pinned[@]}"; do git ls-tree "$commit" -- "rattle/$folder/src"; done
  } | sha256sum | cut -c1-24
  exit 0
fi

if ! git diff --quiet HEAD -- antt x86-model rattle; then
  echo "warning: antt, x86-model or rattle has uncommitted changes, which the key leaves out" >&2
fi

linked=$(cd rattle && bash -c 'source <(sed -n "/^name()/,/^)/p" bootstrap/steps.sh)
  for crate in compiler/cli/rattle compiler/cli/bootstrap; do crates "$crate"; done' | grep '^library/' | sort -u)
[[ -n $linked ]] || { echo "error: found no library crate that the compiler links" >&2; exit 1; }

{
  echo "salt $salt"
  git ls-tree HEAD -- antt x86-model
  git ls-tree HEAD:rattle | grep -v -P '\t(tests|examples|docs|library)$'
  for crate in $linked; do git ls-tree HEAD "rattle/$crate"; done
} | sha256sum | cut -c1-24
