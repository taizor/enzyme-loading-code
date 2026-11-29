#!/bin/bash
# (C1) certificate of Proposition 128: core tails of kinds (a)-(c) lacking a K or a P row, suffix of exactly two tiers (T = j + 4),
# with ksp_core_c1.py (FAM=k2).  Cascade on the U parts that still fail: Bj -> Bj1 -> Blast -> B0 -> BlastOdd (j odd) / BlastEven (j even).
# (Written for the public release; it replays the order of domains of the original runs recorded in NOTES part 54-55.)
# Usage: ksp_k2_certify.sh JPAR      (records and logs in $OUT, default ./out; the last line of the log gives the failing count)
set -eo pipefail   # stop at the first failing step (also when started on its own)
CPL=${ROWS:+_cpl}; JP=$1; O=${OUT:-$PWD/out}; mkdir -p $O; R=$O/c1rec_gen_k2_0_4_${JP}_; L=$O/k2fin_${JP}${CPL}.log
cd "$(dirname "$0")"; export FAM=k2 JPAR=$JP
if [ "$JP" = odd ]; then LASTD=BlastOdd; else LASTD=BlastEven; fi
echo "== k2 $JP" > $L
DOM=Bj TAG=_fin python3 -u ksp_core_c1.py gen 0 1 >> $L 2>&1
PREV="${R}Bj_new_0_1_fin${CPL}.pkl"; k=1
for D in Bj1 Blast B0 $LASTD; do
  python3 ksp_k3b_merge.py $O/k2bad_${JP}_$k${CPL}.pkl $PREV >> $L
  ONLY=$O/k2bad_${JP}_$k${CPL}.pkl DOM=$D TAG=_fin python3 -u ksp_core_c1.py gen 0 1 >> $L 2>&1
  PREV="$PREV ${R}${D}_new_0_1_fin${CPL}.pkl"; k=$((k+1))
done
echo "FINAL:" >> $L
python3 ksp_k3b_merge.py $O/k2bad_${JP}_final${CPL}.pkl $PREV >> $L
