#!/bin/sh
# End-to-end tests on the synthetic fixtures: extract or read the bundle, translate, build with
# Lean, run.
set -e
cd "$(dirname "$0")/.."

# The machine-readable bundle: reader and translator checks, then a Lean build of the result.
python3 tests/test_bundle.py
python3 bundle.py tests/fixture_bundle -o /tmp/armspec-bundle.json
python3 run.py /tmp/armspec-bundle.json -o lean/Armv8m/Generated.lean
(cd lean && lake build && lake build diff --wfail)

# The M33 test machine that tests/difftest.py compares with QEMU, on two fixture cases. QEMU itself
# stays out of CI.
cat > /tmp/armspec-diff.in <<'CASES'
exec_ADD_immediate_T1 2 1cc2 imm3=3,Rn=0,Rd=2 7fffffff 0 0 0 0 0 0 0 0 0 0 0 0 38000800 0 38001000 1000000
exec_PUTB_T1 4 f2c12a7f Rn=1,lane=2,imm8=7f 0 38000100 0 0 0 0 0 0 0 0 0 0 0 38000800 0 38001004 1000000
CASES
cat > /tmp/armspec-diff.want <<'WANT'
ok 7fffffff 0 80000002 0 0 0 0 0 0 0 0 0 0 38000800 0 38001002 91000000  0 0 0 0 0 0 0 0
ok 0 387f0100 0 0 0 0 0 0 0 0 0 0 0 38000800 0 38001008 1000000  0 0 0 0 0 0 0 0
WANT
lean/.lake/build/bin/diff < /tmp/armspec-diff.in | diff -u /tmp/armspec-diff.want -

# The PDF path: extract from layout text, translate, build, run.
python3 extract.py tests/fixture_layout.txt -o /tmp/armspec-fixture.json
python3 run.py /tmp/armspec-fixture.json -o lean/Armv8m/Generated.lean
cd lean && lake build && lake exe run-tests | tee /tmp/armspec-test.out
! grep -q FAIL /tmp/armspec-test.out
