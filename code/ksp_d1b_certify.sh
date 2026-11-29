#!/bin/bash
# (C1) certificate for the four-letter kind-d core tails (word above tier j+1 with >= 2 tiers) with ksp_core_d1b.py.
# Cascade on the U parts that still fail: Bj, Bj1x (exact rule form of tier j+1, ksp_d1b_domcheck.py), K3odd/K3even, a mixture.
# Usage: ksp_d1b_certify.sh JPAR TPAR [i m]    (records and logs in $OUT (default ./out), tag _fin)
set -eo pipefail   # stop at the first failing step (also when started on its own)
JP=$1; TP=$2; CI=${3:-0}; CM=${4:-1}; O=${OUT:-$PWD/out}; mkdir -p $O; R=$O/d1rec_${JP}${TP}_; K=K3$TP; L=$O/d1bfin_${JP}${TP}_${CI}_${CM}.log
cd "$(dirname "$0")"; export D4=1
echo "== $JP $TP chunk $CI/$CM" > $L
DOM=Bj JPAR=$JP TPAR=$TP TAG=_fin python3 -u ksp_core_d1b.py gen $CI $CM >> $L 2>&1
python3 ksp_k3b_merge.py $O/d1bfin_bad1_$JP${TP}_$CI.pkl ${R}Bj_${CI}_${CM}_fin.pkl >> $L
ONLY=$O/d1bfin_bad1_$JP${TP}_$CI.pkl DOM=Bj1x JPAR=$JP TPAR=$TP TAG=_fin python3 -u ksp_core_d1b.py gen 0 1 >> $L 2>&1
python3 ksp_k3b_merge.py $O/d1bfin_bad1b_$JP${TP}_$CI.pkl ${R}Bj_${CI}_${CM}_fin.pkl ${R}Bj1x_0_1_fin.pkl >> $L
ONLY=$O/d1bfin_bad1b_$JP${TP}_$CI.pkl DOM=$K JPAR=$JP TPAR=$TP TAG=_fin python3 -u ksp_core_d1b.py gen 0 1 >> $L 2>&1
python3 ksp_k3b_merge.py $O/d1bfin_bad2_$JP${TP}_$CI.pkl ${R}Bj_${CI}_${CM}_fin.pkl ${R}Bj1x_0_1_fin.pkl ${R}${K}_0_1_fin.pkl >> $L
QQ=1 ONLY=$O/d1bfin_bad2_$JP${TP}_$CI.pkl DOM=Mix:Bj:$K:3:4 JPAR=$JP TPAR=$TP TAG=_fin python3 -u ksp_core_d1b.py gen 0 1 >> $L 2>&1
echo "FINAL:" >> $L
python3 ksp_k3b_merge.py $O/d1bfin_bad3_$JP${TP}_$CI.pkl ${R}Bj_${CI}_${CM}_fin.pkl ${R}Bj1x_0_1_fin.pkl ${R}${K}_0_1_fin.pkl ${R}Mix-Bj-$K-3-4_0_1_fin.pkl >> $L
