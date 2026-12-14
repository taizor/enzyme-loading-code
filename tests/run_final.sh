#!/usr/bin/env bash
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$PATH
for m in EnzymeLoadingLean.Batch.Coverage EnzymeLoadingLean.S88Cover EnzymeLoadingLean.Batch.Family EnzymeLoadingLean.S88UPart EnzymeLoadingLean.S88Align; do
  python3 tools/memtime.py lake build $m > tests/build_final_$m.log 2>&1
  echo "$m: $(grep memtime tests/build_final_$m.log) $(grep -cE '^error' tests/build_final_$m.log) errors" >> tests/final_progress.log
done
python3 tools/memtime.py lake env lean audit/AxiomAudit.lean > audit/axiom_audit_phase01_regression.log 2>&1
python3 tools/memtime.py lake env lean audit/AxiomAudit2.lean > audit/axiom_audit.log 2>&1
echo "axioms done" >> tests/final_progress.log
bash tests/run_tests.sh > tests/run_tests.out 2>&1
echo "tests done" >> tests/final_progress.log
