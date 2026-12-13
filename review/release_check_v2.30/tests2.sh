#!/bin/bash
# usage: TREE=<copy of the archive> LOGDIR=<log folder> bash tests.sh
# v2.30: second sequential runner on the other CPU (light memory: about 0.1-1 GB per verifier run); same log format
cd "$TREE"
export PYTHONDONTWRITEBYTECODE=1
for b in test_core_t23 test_core_t1; do
  grep -q "^$b EXIT" "$LOGDIR"/tests.log 2>/dev/null && continue
  echo "$b START $(date -Iseconds) (runner 2)" >> "$LOGDIR"/tests.log
  s=$(date +%s); python3 review/tests/$b.py > "$LOGDIR"/$b.log 2>&1; rc=$?
  echo "$b EXIT $rc SECONDS $(( $(date +%s) - s )) $(date -Iseconds)" >> "$LOGDIR"/tests.log
done
echo RUNNER2 DONE >> "$LOGDIR"/tests.log
