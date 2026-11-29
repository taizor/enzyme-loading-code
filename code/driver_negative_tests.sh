#!/bin/bash
# Negative tests of the cascade machinery: ksp_k3b_merge.py must refuse empty or short similarity lists and keys outside
# the full record; a cascade driver must stop when a step fails; the chunk runner must rerun a chunk whose log ends with
# failures and skip one that ends clean.  Runs in a scratch directory; prints one verdict line per test.
set -o pipefail
H="$(cd "$(dirname "$0")" && pwd)"; T=$(mktemp -d); cd $T
python3 -c "
import pickle
pickle.dump({1: []}, open('empty.pkl','wb')); pickle.dump({1: [True]}, open('short.pkl','wb'))
pickle.dump({1: [True, False]}, open('full.pkl','wb')); pickle.dump({9: [True, True]}, open('extra.pkl','wb'))
pickle.dump({1: [True, True]}, open('later.pkl','wb'))"
v() { if [ "$1" = "$2" ]; then echo "PASS: $3"; else echo "FAIL: $3 (got $1, expected $2)"; fi; }
python3 $H/ksp_k3b_merge.py o.pkl empty.pkl >/dev/null 2>&1; v $? 1 "merge refuses an empty similarity list"
python3 $H/ksp_k3b_merge.py o.pkl short.pkl >/dev/null 2>&1; v $? 1 "merge refuses a short similarity list"
python3 $H/ksp_k3b_merge.py o.pkl full.pkl extra.pkl >/dev/null 2>&1; v $? 1 "merge refuses a key outside the full record"
python3 $H/ksp_k3b_merge.py o.pkl full.pkl | tail -n 1 | grep -q "failing U parts 1, failing cases 1$"; v $? 0 "merge reports an uncertified case"
python3 $H/ksp_k3b_merge.py o.pkl full.pkl later.pkl | tail -n 1 | grep -q "failing U parts 0, failing cases 0$"; v $? 0 "merge accepts a complete pair of records"
mkdir sh; cp $H/ksp_d1b_certify.sh $H/ksp_k3b_merge.py $H/ksp_certify_classes.sh sh/
printf 'import sys\nprint("stub core: failing on purpose")\nsys.exit(3)\n' > sh/ksp_core_d1b.py
OUT=$T/out bash sh/ksp_d1b_certify.sh even even 0 1 >/dev/null 2>&1; r=$?; n=$(grep -c '^checked' out/d1bfin_eveneven_0_1.log)
[ $r -ne 0 ] && [ $n = 0 ]; v $? 0 "a cascade driver stops at a failing step"
mkdir -p out2; printf 'x\n698 U parts, 1396 cases; failing U parts 5, failing cases 10\n' > out2/d1bfin_oddodd_0_1.log
printf '#!/bin/bash\necho "$3/$4" >> %s/reran.txt\n' $T > sh/ksp_d1b_certify.sh; printf '#!/bin/bash\nexit 0\n' > sh/ksp_t1b_certify.sh
OUT=$T/out2 bash sh/ksp_certify_classes.sh odd odd 1 >/dev/null 2>&1; grep -q "0/1" reran.txt 2>/dev/null; v $? 0 "the chunk runner reruns a chunk whose log ends with failures"
printf 'x\n698 U parts, 1396 cases; failing U parts 0, failing cases 0\n' > out2/d1bfin_oddodd_0_1.log; rm -f reran.txt
OUT=$T/out2 bash sh/ksp_certify_classes.sh odd odd 1 >/dev/null 2>&1; [ ! -f reran.txt ]; v $? 0 "the chunk runner skips a clean chunk"
cd /; rm -rf $T
