#!/bin/bash
# The showcase's checks. CI runs this with the Rattle compiler in rattle/build/rattle.
# With EVIDENCE_OUT set, it then collects the evidence bundle and report there, with the build a report
# cites: proofs checked again, and chip images written by the image tool that its own verdict built.
set -euo pipefail
cd "$(dirname "$0")"

python3 -I -m unittest discover -s evidence/tests
if [[ -x h5-monitor/check.sh ]]; then
  h5-monitor/check.sh "$@"
fi
if [[ -n ${EVIDENCE_OUT:-} ]]; then
  evidence/collect.sh evidence/h5-monitor.toml "$EVIDENCE_OUT" "$@" --config=evidence --config=proved-image
  cat "$EVIDENCE_OUT/report.md"
fi
