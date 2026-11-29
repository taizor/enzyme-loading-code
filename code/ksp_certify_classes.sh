#!/bin/bash
# Run the certificate cascades of Propositions 144 (d1b) and 145 (t1b) for one parity class in CM strided chunks,
# skipping chunks whose log already ends with the final merge line (so a restart loses at most one chunk).
# Usage: ksp_certify_classes.sh JPAR TPAR CM   (DRIVERS="d1b" or "t1b" for one of them; logs in out/)
JP=$1; TP=$2; CM=$3; cd "$(dirname "$0")"
for drv in ${DRIVERS:-d1b t1b}; do
  for i in $(seq 0 $((CM-1))); do
    L=${OUT:-$PWD/out}/${drv}fin_${JP}${TP}_${i}_${CM}.log
    if [ -f $L ] && tail -n 1 $L | grep -q "failing U parts .*, failing cases"; then continue; fi
    bash ksp_${drv}_certify.sh $JP $TP $i $CM
  done
done
echo "ALL DONE $JP $TP" >> ${OUT:-$PWD/out}/done_${JP}${TP}.txt
