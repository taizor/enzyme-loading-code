#!/usr/bin/env bash
# Build Theorems 5 and 25, audit the axioms and run the tests.  Exit code 0 only if everything is as expected.
set -u
cd "$(dirname "$0")"
FAIL=0; : > build.log
echo "== forbidden words"
if grep -rnE '(^|[^A-Za-z_`])(sorry|admit|native_decide|ofReduceBool|unsafe def|implemented_by|extern)([^A-Za-z_]|$)|^ *axiom |maxHeartbeats 0( |$)|skipKernelTC' \
    --include='*.lean' EnzymeLoadingLean EnzymeLoadingLean.lean; then echo "FAIL: forbidden word"; FAIL=1; else echo ok; fi
echo "== build"
# one module at a time: several modules need 8 to 13 GB, and two of them at once can exhaust the memory
LEAN_NUM_THREADS=1 lake build >> build.log 2>&1 || { echo "FAIL: build, see build.log"; FAIL=1; }
echo "== axioms"
lake env lean audit/AllAxioms.lean || { echo "FAIL: axioms"; FAIL=1; }
echo "== tests"
for f in tests/*.lean; do
  if lake env lean "$f" > /dev/null; then echo "PASS $f"; else echo "FAIL $f"; FAIL=1; fi
done
[ $FAIL = 0 ] && echo "ALL PASS" || echo "SOMETHING FAILED"
exit $FAIL
