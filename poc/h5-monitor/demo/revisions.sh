#!/bin/bash
# Demo moment (b): the same clock setup, built for revisions A, Z and X of the STM32H563.
# ES0565 2.2.18 affects A and Z, so there the plain driver's proof fails and the workaround's holds.
# On X, our board's revision, both hold. Each build is on a copy of the module.
#   revisions.sh [BAZEL FLAGS..]
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
status=0
for revision in A Z X; do
  work=$(mktemp -d)
  mkdir -p "$work/poc"
  cp -r "$here" "$work/poc/h5-monitor"
  rm -rf "$work/poc/h5-monitor"/bazel-*
  ln -s "$here/../../rattle" "$work/rattle"
  ln -s "$here/../../bazel" "$work/bazel"
  sed -i "s/^revision = X$/revision = $revision/" "$work/poc/h5-monitor/clocks/specs/Lib.antt"
  if output=$(cd "$work/poc/h5-monitor" && bazel build "$@" //clocks 2>&1); then
    verdict="proved"
  else
    verdict="refused"
  fi
  failing=$(grep -oE '\b(plain_200|workaround_200)-[A-Za-z0-9_-]*-goal\b' <<< "$output" | sed 's/-goal$//' | sort -u | tr '\n' ' ' || true)
  printf 'Revision %s: %s %s\n' "$revision" "$verdict" "${failing:+(open goals in: $failing)}"
  case $revision:$verdict in
    A:refused | Z:refused | X:proved) ;;
    *) echo "error: revision $revision should not be $verdict" >&2; status=1 ;;
  esac
  if [[ $verdict == refused && $failing == *workaround_200* ]]; then
    echo "error: the workaround's proof fails on $revision" >&2
    status=1
  fi
  rm -rf "$work"
done
exit "$status"
