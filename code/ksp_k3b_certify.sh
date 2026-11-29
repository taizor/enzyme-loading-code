#!/bin/bash
# Final (C1) certificate for the k3 family (>= 3 suffix tiers) with ksp_core_c1b.py (single script version).
# Usage: ksp_k3b_certify.sh JPAR TPAR      (records and logs in $OUT (default ./out), tag _fin)
set -eo pipefail   # stop at the first failing step (also when started on its own)
CPL=${ROWS:+_cpl}; JP=$1; TP=$2; O=${OUT:-$PWD/out}; mkdir -p $O; R=$O/c1rec_gen_k3b_0_4_${JP}${TP}_; K=K3$TP; L=$O/k3bfin_${JP}${TP}${CPL}.log
cd "$(dirname "$0")"
echo "== $JP $TP" > $L
DOM=Bj JPAR=$JP TPAR=$TP TAG=_fin python3 -u ksp_core_c1b.py gen 0 1 >> $L 2>&1
python3 ksp_k3b_merge.py $O/k3bfin_bad1_$JP$TP${CPL}.pkl ${R}Bj_new_0_1_fin${CPL}.pkl >> $L
ONLY=$O/k3bfin_bad1_$JP$TP${CPL}.pkl DOM=$K JPAR=$JP TPAR=$TP TAG=_fin python3 -u ksp_core_c1b.py gen 0 1 >> $L 2>&1
python3 ksp_k3b_merge.py $O/k3bfin_bad2_$JP$TP${CPL}.pkl ${R}Bj_new_0_1_fin${CPL}.pkl ${R}${K}_new_0_1_fin${CPL}.pkl >> $L
QQ=1 ONLY=$O/k3bfin_bad2_$JP$TP${CPL}.pkl DOM=Mix:Bj:$K:3:4 JPAR=$JP TPAR=$TP TAG=_fin python3 -u ksp_core_c1b.py gen 0 1 >> $L 2>&1
python3 ksp_k3b_merge.py $O/k3bfin_bad3_$JP$TP${CPL}.pkl ${R}Bj_new_0_1_fin${CPL}.pkl ${R}${K}_new_0_1_fin${CPL}.pkl ${R}Mix-Bj-$K-3-4_new_0_1_fin${CPL}.pkl >> $L
QQ=1 ONLY=$O/k3bfin_bad3_$JP$TP${CPL}.pkl DOM=Mix:Bj:$K:2:3 JPAR=$JP TPAR=$TP TAG=_fin python3 -u ksp_core_c1b.py gen 0 1 >> $L 2>&1
echo "FINAL:" >> $L
python3 ksp_k3b_merge.py $O/k3bfin_bad4_$JP$TP${CPL}.pkl ${R}Bj_new_0_1_fin${CPL}.pkl ${R}${K}_new_0_1_fin${CPL}.pkl ${R}Mix-Bj-$K-3-4_new_0_1_fin${CPL}.pkl ${R}Mix-Bj-$K-2-3_new_0_1_fin${CPL}.pkl >> $L
