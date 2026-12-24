#!/usr/bin/env bash
# Phase 34 build, audit (Phase 03 to 34 declarations) and tests, one heavy Lean process at a time; fail-closed.
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$PATH
# frozen v2.31 review directory (main = tag v2.31 = 3e68c6e); override with REVIEW / REVIEWDIR
export REVIEW=${REVIEW:-$(cd .. && pwd)/enzyme-loading-code/review}
export REVIEWDIR=${REVIEWDIR:-$REVIEW}
FAIL=0
LOG=tests/phase34_progress.log; : > $LOG
python3 tools/memtime.py lake build > tests/build_phase34.log 2>&1 || FAIL=1
echo "build: $(grep memtime tests/build_phase34.log) $(grep -cE '^error' tests/build_phase34.log) errors" >> $LOG
{ python3 tools/memtime.py lake env lean audit/AxiomAudit3.lean || FAIL=1; python3 tools/memtime.py lake env lean audit/AxiomAudit4.lean || FAIL=1; python3 tools/memtime.py lake env lean audit/AxiomAudit5.lean || FAIL=1; python3 tools/memtime.py lake env lean audit/AxiomAudit6.lean || FAIL=1; python3 tools/memtime.py lake env lean audit/AxiomAudit7.lean || FAIL=1; python3 tools/memtime.py lake env lean audit/AxiomAudit8.lean || FAIL=1; python3 tools/memtime.py lake env lean audit/AxiomAudit9.lean || FAIL=1; python3 tools/memtime.py lake env lean audit/AxiomAudit10.lean || FAIL=1; python3 tools/memtime.py lake env lean audit/AxiomAudit11.lean || FAIL=1; python3 tools/memtime.py lake env lean audit/AxiomAudit11b.lean || FAIL=1; python3 tools/memtime.py lake env lean audit/AxiomAudit12.lean || FAIL=1; python3 tools/memtime.py lake env lean audit/AxiomAudit13.lean || FAIL=1; python3 tools/memtime.py lake env lean audit/AxiomAudit14.lean || FAIL=1; python3 tools/memtime.py lake env lean audit/AxiomAudit15.lean || FAIL=1; python3 tools/memtime.py lake env lean audit/AxiomAudit16.lean || FAIL=1; python3 tools/memtime.py lake env lean audit/AxiomAudit17.lean || FAIL=1; python3 tools/memtime.py lake env lean audit/AxiomAudit18.lean || FAIL=1; python3 tools/memtime.py lake env lean audit/AxiomAudit19.lean || FAIL=1; python3 tools/memtime.py lake env lean audit/AxiomAudit20.lean || FAIL=1; python3 tools/memtime.py lake env lean audit/AxiomAudit21.lean || FAIL=1; python3 tools/memtime.py lake env lean audit/AxiomAudit23.lean || FAIL=1; python3 tools/memtime.py lake env lean audit/AxiomAudit24.lean || FAIL=1; python3 tools/memtime.py lake env lean audit/AxiomAudit25.lean || FAIL=1; python3 tools/memtime.py lake env lean audit/AxiomAudit26.lean || FAIL=1; python3 tools/memtime.py lake env lean audit/AxiomAudit27.lean || FAIL=1; python3 tools/memtime.py lake env lean audit/AxiomAudit28.lean || FAIL=1; python3 tools/memtime.py lake env lean audit/AxiomAudit29.lean || FAIL=1; python3 tools/memtime.py lake env lean audit/AxiomAudit30.lean || FAIL=1; python3 tools/memtime.py lake env lean audit/AxiomAudit31.lean || FAIL=1; python3 tools/memtime.py lake env lean audit/AxiomAudit32.lean || FAIL=1; python3 tools/memtime.py lake env lean audit/AxiomAudit33.lean || FAIL=1; python3 tools/memtime.py lake env lean audit/AxiomAudit34.lean || FAIL=1; } > audit/axiom_audit.log 2>&1 || FAIL=1
echo "axioms: $(grep -c 'propext, Classical.choice, Quot.sound' audit/axiom_audit.log) std, $(grep -c 'does not depend' audit/axiom_audit.log) none, $(grep -c 'sorryAx\|ofReduceBool' audit/axiom_audit.log) bad" >> $LOG
[ "$(grep -c 'sorryAx\|ofReduceBool' audit/axiom_audit.log)" -eq 0 ] || FAIL=1
bash tests/run_tests.sh > tests/run_tests.out 2>&1 || FAIL=1
echo "tests: $(tail -1 tests/run_tests.out)" >> $LOG
echo "phase34 overall: $([ $FAIL -eq 0 ] && echo PASS || echo FAIL)" >> $LOG
exit $FAIL
