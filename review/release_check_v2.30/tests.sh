#!/bin/bash
# usage: TREE=<copy of the archive> LOGDIR=<log folder> bash tests.sh
# v2.30: the five remaining test_core_* negative tests, one at a time (8 GB), resumable: a test with an EXIT line is skipped
cd "$TREE"
export PYTHONDONTWRITEBYTECODE=1
for b in test_core_b23 test_core_s1 test_core_d23 test_core_t1 test_core_t23; do
  grep -q "^$b EXIT" "$LOGDIR"/tests.log 2>/dev/null && continue
  echo "$b START $(date -Iseconds)" >> "$LOGDIR"/tests.log
  s=$(date +%s); python3 review/tests/$b.py > "$LOGDIR"/$b.log 2>&1; rc=$?
  echo "$b EXIT $rc SECONDS $(( $(date +%s) - s )) $(date -Iseconds)" >> "$LOGDIR"/tests.log
done
echo ALLDONE >> "$LOGDIR"/tests.log
