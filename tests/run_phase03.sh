#!/usr/bin/env bash
# Phase 03 build, audit and tests, one heavy Lean process at a time; fail-closed.
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$PATH
FAIL=0
python3 tools/memtime.py lake build > tests/build_phase03.log 2>&1 || FAIL=1
echo "build: $(grep memtime tests/build_phase03.log) $(grep -cE '^error' tests/build_phase03.log) errors" >> tests/phase03_progress.log
python3 tools/memtime.py lake env lean audit/AxiomAudit3.lean > audit/axiom_audit.log 2>&1 || FAIL=1
echo "axioms: $(grep -c 'propext, Classical.choice, Quot.sound' audit/axiom_audit.log) std, $(grep -c 'does not depend' audit/axiom_audit.log) none, $(grep -c 'sorryAx\|ofReduceBool' audit/axiom_audit.log) bad" >> tests/phase03_progress.log
bash tests/run_tests.sh > tests/run_tests.out 2>&1 || FAIL=1
echo "tests: $(tail -1 tests/run_tests.out)" >> tests/phase03_progress.log
echo "phase03 overall: $([ $FAIL -eq 0 ] && echo PASS || echo FAIL)" >> tests/phase03_progress.log
exit $FAIL
