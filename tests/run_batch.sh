#!/usr/bin/env bash
# Builds the batch blocks one at a time (2 CPUs / 8 GB: one heavy Lean process at a time) and records time and memory.
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$PATH
# fail-closed: the script exits 1 if any block fails to build (the failure is not hidden by later blocks)
FAIL=0
for b in "$@"; do
  python3 tools/memtime.py lake build EnzymeLoadingLean.Batch.Check$b > tests/build_Check$b.log 2>&1 || FAIL=1
  echo "block $b: $(grep -E 'memtime' tests/build_Check$b.log) $(grep -cE '^error' tests/build_Check$b.log) errors" >> tests/batch_progress.log
done
exit $FAIL
