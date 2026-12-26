#!/bin/bash
# Puts a Rattle compiler for this tree in rattle/build/rattle, for CI.
#
#   ci/compiler.sh main   the stored one for this tree; else rebuild from main's last one and publish it;
#                         else bootstrap from AnTT and publish it
#   ci/compiler.sh pr     unless REBUILD_COMPILER is true, a warm one with the same AnTT and logic
#                         (bazel/compiler-key.sh --logic): this tree's own, else the newest. Else the stored
#                         one for this tree; else main's last one as it is, when it was built with the same
#                         AnTT and logic and REBUILD_COMPILER isn't true; else rebuild from main's last one;
#                         else bootstrap
#
# With FULL_BOOTSTRAP=true, both bootstrap from AnTT whatever is stored, and main publishes the result.
#
# A compiler is warm once CI on main has cached every proof's result with it (bazel/compiler-store.sh).
# Each new compiler changes an input of every Bazel action, so with a cold one a pull request checks
# every proof again, while main is doing the same. With a warm one it checks only what its diff changes.
#
# Every proof is checked by a compiler that holds AnTT and the logic fixed. When a pull request changes
# neither, main's compiler checks its proofs, including those of changed compiler crates, and only
# main rebuilds. A rebuild (./bootstrap.sh build/rattle) takes about 45 minutes instead of hours, but
# trusts the compiler it starts from. Its provenance says "rebuilt", and evidence builds want a
# compiler that says "bootstrapped" (docs/build-cache.md).
# Prints the way it got the compiler to $GITHUB_OUTPUT as source=stored|warm|main|rebuilt|bootstrapped,
# and compiler=KEY, the key that the compiler is stored under, unless it isn't stored.
set -euo pipefail

mode=${1:?usage: ci/compiler.sh main|pr}
root=$(git -C "$(dirname "$0")" rev-parse --show-toplevel)
cd "$root"
key=$(bazel/compiler-key.sh)
logic=$(bazel/compiler-key.sh --logic)
echo "Compiler key: $key, logic key: $logic"
output=${GITHUB_OUTPUT:-/dev/null}

have_store() {
  command -v gcloud > /dev/null && [[ -n $(gcloud auth list --filter=status:ACTIVE --format='value(account)' 2> /dev/null) ]]
}

prepare() {
  (cd antt && rustup target add x86_64-unknown-linux-musl)
}

# A rebuild takes antt and the image that links it into the compiler from the store when nothing they're built
# from has changed (bazel/bootstrap-cache.sh), and main stores those that it builds. A bootstrap takes nothing.
rebuild() {
  prepare
  (
    export BOOTSTRAP_CACHE=$root/bazel/bootstrap-cache.sh
    if [[ $mode == main ]]; then export BOOTSTRAP_CACHE_PUT=true; fi
    cd rattle && ./bootstrap.sh build/rattle
  )
  echo "source=rebuilt" >> "$output"
  if [[ $mode == main ]]; then
    bazel/compiler-store.sh publish rebuilt
    echo "compiler=$key" >> "$output"
  fi
}

bootstrap() {
  prepare
  (cd rattle && ./bootstrap.sh)
  echo "source=bootstrapped" >> "$output"
  if [[ $mode == main ]] && have_store; then
    bazel/compiler-store.sh publish bootstrapped
    echo "compiler=$key" >> "$output"
  fi
}

# use SOURCE KEY fetches the stored compiler KEY.
use() {
  bazel/compiler-store.sh fetch "$2"
  echo "source=$1" >> "$output"
  echo "compiler=$2" >> "$output"
}

if ! have_store; then
  echo "warning: no access to the compiler store, so this bootstraps from AnTT" >&2
  bootstrap
  exit 0
fi

if [[ ${FULL_BOOTSTRAP:-} == true ]]; then
  bootstrap
  exit 0
fi

if [[ $mode == pr && ${REBUILD_COMPILER:-} != true ]]; then
  if bazel/compiler-store.sh is-warm "$key"; then
    use stored "$key"
    exit 0
  fi
  warm=$(bazel/compiler-store.sh warm-for "$logic")
  if [[ -n $warm ]]; then
    echo "Using compiler $warm, the newest with this logic whose proofs main has cached. Label the pull request rebuild-compiler to build its own."
    use warm "$warm"
    exit 0
  fi
fi

status=0
bazel/compiler-store.sh fetch "$key" || status=$?
if [[ $status == 0 ]]; then
  echo "source=stored" >> "$output"
  echo "compiler=$key" >> "$output"
  exit 0
fi
[[ $status == 3 ]] || exit "$status"

if ! bazel/compiler-store.sh latest; then
  bootstrap
  exit 0
fi

if [[ $mode == pr && ${REBUILD_COMPILER:-} != true ]]; then
  latest_logic=$(bazel/compiler-store.sh latest-logic)
  if [[ $latest_logic == "$logic" ]]; then
    echo "Using main's last compiler as it is: this pull request keeps AnTT and the logic. Label it rebuild-compiler to rebuild."
    echo "source=main" >> "$output"
    echo "compiler=$(bazel/compiler-store.sh latest-key)" >> "$output"
    exit 0
  fi
  echo "Main's last compiler was built with other logic (${latest_logic:-unknown}), so this rebuilds from it."
fi
rebuild
