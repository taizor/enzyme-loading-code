#!/bin/bash
# (C1) for the kind-d core tails with a two-tier suffix (j = L-3), ksp_core_dk2.py.  Usage: ksp_dk2_certify.sh FAMD(j1|top) JPAR [i m]
set -eo pipefail   # stop at the first failing step (also when started on its own)
F=$1; JP=$2; CI=${3:-0}; CM=${4:-1}; O=${OUT:-$PWD/out}; mkdir -p $O; R=$O/dk2rec_${F}_${JP}_; L=$O/dk2fin_${F}_${JP}_${CI}_${CM}.log
cd "$(dirname "$0")"; export FAMD=$F JPAR=$JP
if [ "$JP" = odd ]; then LASTD=BlastOdd; else LASTD=BlastEven; fi
echo "== $F $JP chunk $CI/$CM" > $L
DOM=Bj TAG=_fin python3 -u ksp_core_dk2.py gen $CI $CM >> $L 2>&1
PREV="${R}Bj_${CI}_${CM}_fin.pkl"; k=1
for D in Bj1x BL1x $LASTD B0 Blast; do
  python3 ksp_k3b_merge.py $O/dk2bad_${F}_${JP}_${CI}_$k.pkl $PREV >> $L
  ONLY=$O/dk2bad_${F}_${JP}_${CI}_$k.pkl DOM=$D TAG=_fin python3 -u ksp_core_dk2.py gen 0 1 >> $L 2>&1
  PREV="$PREV ${R}${D}_0_1_fin.pkl"; k=$((k+1))
done
echo "FINAL:" >> $L
python3 ksp_k3b_merge.py $O/dk2bad_${F}_${JP}_${CI}_final.pkl $PREV >> $L
