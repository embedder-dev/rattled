#!/bin/bash
# Runs a stream folder's own checks: FOLDER/ci.sh, from that folder, if it has one.
set -euo pipefail

folder=${1:?usage: ci/stream.sh FOLDER}
cd "$(git -C "$(dirname "$0")" rev-parse --show-toplevel)/$folder"
if [[ -x ci.sh ]]; then
  ./ci.sh
elif [[ -e ci.sh ]]; then
  echo "error: $folder/ci.sh is not executable" >&2
  exit 1
else
  echo "$folder has no ci.sh yet, so there is nothing to check."
fi
