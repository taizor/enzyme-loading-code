#!/bin/bash
# run ksp_dk2_certify.sh in CM chunks (chunk i/CM = U parts i, i+CM, ...), skipping chunks already finished (survives restarts).  Usage: ksp_dk2_chunks.sh FAMD JPAR CM
set -eo pipefail   # stop at the first failing step (also when started on its own)
F=$1; JP=$2; CM=$3; cd "$(dirname "$0")"
for ((ci=0; ci<CM; ci++)); do
  if [ -n "$SKIP8" ] && [ $((ci % 8)) = 0 ]; then continue; fi     # SKIP8: chunk i/32 with i = 0 mod 8 lies inside chunk 0/8 (done)
  L=${OUT:-$PWD/out}/dk2fin_${F}_${JP}_${ci}_${CM}.log
  if [ -f $L ] && grep -q "^FINAL:" $L && tail -n 1 $L | grep -q "failing U parts 0, failing cases 0$"; then continue; fi
  ./ksp_dk2_certify.sh $F $JP $ci $CM
done
