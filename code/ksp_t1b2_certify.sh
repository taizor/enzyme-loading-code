#!/bin/bash
# (C1) for the top-tier kind d with a lower word of exactly two tiers (j = L-4; only the parity classes with j, T of different parity occur).
# Cascade on the U parts that still fail: Bj, BL1x (rule form of tier L-1) (exact rule form of tier j+1, ksp_d1b_domcheck.py), K3odd/K3even, a mixture.
# Usage: ksp_d1b_certify.sh JPAR TPAR [i m]    (records and logs in $OUT (default ./out), tag _fin)
set -eo pipefail   # stop at the first failing step (also when started on its own)
JP=$1; TP=$2; CI=${3:-0}; CM=${4:-1}; O=${OUT:-$PWD/out}; mkdir -p $O; R=$O/t1rec2_${JP}${TP}_; K=K3$TP; L=$O/t1b2fin_${JP}${TP}_${CI}_${CM}.log
cd "$(dirname "$0")"; export G12=1 MIRROR=1 S1TWO=1
echo "== $JP $TP chunk $CI/$CM" > $L
DOM=Bj JPAR=$JP TPAR=$TP TAG=_fin python3 -u ksp_core_t1b.py gen $CI $CM >> $L 2>&1
python3 ksp_k3b_merge.py $O/t1b2fin_bad1_$JP${TP}_$CI.pkl ${R}Bj_${CI}_${CM}_fin.pkl >> $L
ONLY=$O/t1b2fin_bad1_$JP${TP}_$CI.pkl DOM=BL1x JPAR=$JP TPAR=$TP TAG=_fin python3 -u ksp_core_t1b.py gen 0 1 >> $L 2>&1
python3 ksp_k3b_merge.py $O/t1b2fin_bad1b_$JP${TP}_$CI.pkl ${R}Bj_${CI}_${CM}_fin.pkl ${R}BL1x_0_1_fin.pkl >> $L
ONLY=$O/t1b2fin_bad1b_$JP${TP}_$CI.pkl DOM=$K JPAR=$JP TPAR=$TP TAG=_fin python3 -u ksp_core_t1b.py gen 0 1 >> $L 2>&1
python3 ksp_k3b_merge.py $O/t1b2fin_bad2_$JP${TP}_$CI.pkl ${R}Bj_${CI}_${CM}_fin.pkl ${R}BL1x_0_1_fin.pkl ${R}${K}_0_1_fin.pkl >> $L
QQ=1 ONLY=$O/t1b2fin_bad2_$JP${TP}_$CI.pkl DOM=Mix:Bj:$K:3:4 JPAR=$JP TPAR=$TP TAG=_fin python3 -u ksp_core_t1b.py gen 0 1 >> $L 2>&1
echo "FINAL:" >> $L
python3 ksp_k3b_merge.py $O/t1b2fin_bad3_$JP${TP}_$CI.pkl ${R}Bj_${CI}_${CM}_fin.pkl ${R}BL1x_0_1_fin.pkl ${R}${K}_0_1_fin.pkl ${R}Mix-Bj-$K-3-4_0_1_fin.pkl >> $L
