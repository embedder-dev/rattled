#!/bin/bash
# Demo moment (c): edit SR-042's spec, and only what depends on it is verified again.
# It edits the English reading above `over` in trip/specs/Lib.antt, builds twice on a copy of the
# module, and lists the packages whose actions the second build ran. The edit leaves the spec's
# meaning as it was, so //trip is checked again and its dependents are not; an edit to the formula
# would also check //monitor and //host again, and never //status.
#   edit_sr_042.sh [BAZEL FLAGS..]
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/poc"
cp -r "$here" "$work/poc/h5-monitor"
rm -rf "$work/poc/h5-monitor"/bazel-*
ln -s "$here/../../rattle" "$work/rattle"
ln -s "$here/../../bazel" "$work/bazel"
cd "$work/poc/h5-monitor"

bazel build "$@" //... > /dev/null 2>&1
sed -i 's/^-- The measured current exceeds I_max (strictly)\.$/-- The measured current exceeds I_max (strictly), as SR-042 reads./' trip/specs/Lib.antt
echo "Edited trip/specs/Lib.antt (SR-042):"
diff -u "$here/trip/specs/Lib.antt" trip/specs/Lib.antt | sed -n '/^@@/,$p' || true
bazel build "$@" --explain="$work/explain.txt" //... > /dev/null 2>&1
echo
echo "Packages verified again:"
grep -oE "Executing action '[^']*'|action '[^']*//[a-z_]+[:/][^']*'" "$work/explain.txt" | grep -oE '//[a-z_]+' | sort -u | sed 's/^/  /'
for package in status; do
  if grep -q "//$package[:/]" "$work/explain.txt"; then
    echo "error: //$package was verified again, but nothing in it depends on SR-042" >&2
    exit 1
  fi
done
echo "Untouched: //status (SR-045), whose crate doesn't depend on SR-042's spec, and the dependents of //trip, since the spec means what it did."
