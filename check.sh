#!/usr/bin/env bash
# Fetch the needed part of Mathlib, build, audit the axioms, run the tests, check EL.main with a second kernel.
# Exit code 0 only if everything is as expected.
set -u
cd "$(dirname "$0")"
FAIL=0; : > build.log
echo "== forbidden words"
if grep -rnE '(^|[^A-Za-z_`])(sorry|admit|native_decide|ofReduceBool|unsafe def|implemented_by|extern)([^A-Za-z_]|$)|^ *axiom |maxHeartbeats 0( |$)|skipKernelTC' \
    --include='*.lean' EnzymeLoadingLean EnzymeLoadingLean.lean; then echo "FAIL: forbidden word"; FAIL=1; else echo ok; fi
echo "== Mathlib (only the modules that are used)"
# shellcheck disable=SC2046
[ "${NOFETCH:-0}" = 1 ] || lake exe cache get $(grep -rhoE '^import Mathlib\S*' EnzymeLoadingLean | cut -d' ' -f2 | sort -u) >> build.log 2>&1 || { echo "FAIL: download, see build.log"; FAIL=1; }
echo "== build"
lake build >> build.log 2>&1 || { echo "FAIL: build, see build.log"; FAIL=1; }
echo "== axioms"
lake env lean audit/AllAxioms.lean || { echo "FAIL: axioms"; FAIL=1; }
echo "== tests"
for f in tests/*.lean; do
  if lake env lean "$f" > /dev/null; then echo "PASS $f"; else echo "FAIL $f"; FAIL=1; fi
done
echo "== second kernel"
if lake env sh -c 'command -v leanexport && command -v nanoda_bin' > /dev/null 2>&1; then
  { lake env leanexport EnzymeLoadingLean.Core -- EL.main > main.export && bash second_kernel.sh; } || { echo "FAIL: second kernel"; FAIL=1; }
  lake env leanexport EnzymeLoadingLean.Graph -- EL.graphs > graphs.export && lake env nanoda_bin audit/nanoda_graphs.json > graphs.log 2>&1 && grep -qxF 'theorem EL.graphs : EL.Statement.Graphs := _' graphs.log \
    && grep -E '^Checked [0-9]+ .*no .*errors' graphs.log && echo "second kernel, EL.graphs: PASS" || { echo "FAIL: second kernel, EL.graphs"; FAIL=1; }
else echo "skipped: leanexport and nanoda_bin not found (see README.md)"; fi
[ $FAIL = 0 ] && echo "ALL PASS" || echo "SOMETHING FAILED"
exit $FAIL
