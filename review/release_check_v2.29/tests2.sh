#!/bin/bash
# v2.29: negative tests, short ones first (the test_core_* tests rerun their verifier for every damage, 3-50 min each)
cd /tmp/v229nc/tree
export PYTHONDONTWRITEBYTECODE=1
for t in $(ls review/tests/test_*.py | sort | grep -v test_core_) $(ls review/tests/test_core_*.py | sort); do
  b=$(basename $t .py)
  grep -q "^$b EXIT" /tmp/v229nc/tests.log 2>/dev/null && continue
  s=$(date +%s); timeout 14400 python3 $t > /tmp/v229nc/tests_$b.log 2>&1; rc=$?
  echo "$b EXIT $rc SECONDS $(( $(date +%s) - s ))" >> /tmp/v229nc/tests.log
done
echo ALLDONE >> /tmp/v229nc/tests.log
