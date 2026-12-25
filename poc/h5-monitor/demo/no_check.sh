#!/bin/bash
# Demo moment (a): delete the overcurrent check from monitor::step, and the build fails on SR-042.
# It works on a copy of the module, so the checkout stays as it is.
#   no_check.sh [BAZEL FLAGS..]
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/poc"
cp -r "$here" "$work/poc/h5-monitor"
rm -rf "$work/poc/h5-monitor"/bazel-*
ln -s "$here/../../rattle" "$work/rattle"
ln -s "$here/../../bazel" "$work/bazel"
source=$work/poc/h5-monitor/monitor/src/lib.rt

# The branch that trips on an overcurrent, from its `else if` to the closing brace before `else if sample.reset`.
python3 -I - "$source" <<'PY'
import sys
path = sys.argv[1]
text = open(path).read()
start = text.index("    } else if magnitude as u32 >= state.config.delta {")
end = text.index("    } else if sample.reset {")
open(path, "w").write(text[:start] + text[end:])
PY
echo "Deleted from monitor::step:"
diff -u "$here/monitor/src/lib.rt" "$source" | sed -n '/^@@/,$p' || true

cd "$work/poc/h5-monitor"
if output=$(bazel build "$@" //monitor 2>&1); then
  echo "error: the build passed without the overcurrent check" >&2
  exit 1
fi
if ! grep -q 'returns-clause-sr_042' <<< "$output"; then
  grep -vE '^(\[|Analyzing|Loading|Computing)' <<< "$output" | tail -40 >&2
  echo "error: the build failed, but not on returns-clause-sr_042" >&2
  exit 1
fi
grep -E '^error|returns-clause' <<< "$output" | head -20 || true
echo "As expected: without the check, the goal returns-clause-sr_042 (SR-042) is not proved."
