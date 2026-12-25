#!/usr/bin/env bash
# Fail-closed test runner (Phase 03; Phase 04 adds refute4 and positive4; Phase 05 adds refute5, positive5, F3, F4; Phase 06 adds refute6, positive6, F5, F6; Phase 07 adds refute7, positive7, F7, F8; Phase 08 adds refute8, positive8; Phase 09 adds refute9, positive9; Phase 10 adds refute10, positive10; Phase 11 adds negative11, refute11, positive11 and the test-ID uniqueness check; Phase 12 adds negative12, refute12, positive12; Phase 13 adds negative13, refute13, positive13; Phase 14 adds negative14, refute14, positive14; Phase 15 adds negative15, refute15, positive15; Phase 16 adds negative16, refute16, positive16; Phase 17 adds negative17, refute17, positive17; Phase 18 adds negative18, refute18, positive18; Phase 19 adds negative19, refute19, positive19; Phase 20 adds negative20, refute20, positive20; Phase 21 adds negative21, refute21, positive21; Phase 23 adds negative23, refute23, positive23; Phase 24 adds negative24, refute24, positive24; Phase 25 adds negative25, refute25 and moves N19, N20 to R16, R17; Phase 26 adds refute26, positive26; Phase 27 adds refute27, positive27; Phase 28 adds refute28, positive28; Phase 29 adds refute29, positive29; Phase 30 adds refute30, positive30; Phase 31 adds refute31, positive31; Phase 32 adds refute32, positive32; Phase 33 adds refute33, positive33; Phase 34 adds refute34, positive34; Phase 35 adds refute35, positive35; Phase 36 adds refute36, positive36; Phase 37 adds refute37, positive37; Phase 38 adds refute38, positive38; Phase 39 adds refute39, positive39; Phase 40 adds refute40, positive40; Phase 41 adds refute41, positive41; Phase 42 adds refute42, positive42; Phase 43 adds refute43, positive43; Phase 44 adds refute44, positive44; Phase 45 adds refute45, positive45).  Every test has an expected outcome:
#   decide-false : Lean rejects because `decide` evaluates the proposition to false (the intended mathematical reason)
#   type-error   : Lean rejects the input at elaboration (N1: a negative natural-number multiplier)
#   accept       : Lean accepts the file without errors
#   refuted      : (Phase 04) Lean accepts a kernel proof of the NEGATION of a truly false claim (the file must
#                  contain `theorem refute : ¬`); counted as a mathematical negative test
# A rejection for any other reason (syntax error, import failure, timeout, heartbeat limit, out of memory, other
# errors) is ERROR, never PASS.  The script exits 1 unless every test is PASS.
set -u
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$PATH
OUT=tests/results; mkdir -p "$OUT"
TSV=$OUT/TEST_RESULTS.tsv
printf 'test\texpected\texit\tobserved\tverdict\twall_s\tmaxrss_MB\n' > "$TSV"
FAIL=0
classify() {  # log exitcode -> observed class
  local log=$1 ex=$2
  if [ "$ex" -eq 137 ] || grep -qiE 'out of memory|std::bad_alloc' "$log"; then echo out-of-memory; return; fi
  if [ "$ex" -eq 124 ]; then echo timeout; return; fi
  if grep -qE 'maximum number of heartbeats|deterministic\) timeout' "$log"; then echo heartbeat-limit; return; fi
  if grep -qE "unknown module prefix|object file .* does not exist|unknown package|could not resolve import" "$log"; then echo import-failure; return; fi
  if grep -qE 'unexpected token|unexpected identifier|expected term' "$log"; then echo syntax-error; return; fi
  if [ "$ex" -eq 0 ] && ! grep -q 'error' "$log"; then echo accepted; return; fi
  local nerr; nerr=$(grep -cE ':[0-9]+:[0-9]+: error' "$log")
  if [ "$nerr" -eq 1 ] && grep -q 'Tactic `decide` proved that the proposition' "$log" && grep -q 'is false' "$log"; then echo decide-false; return; fi
  if [ "$nerr" -ge 1 ] && grep -q 'failed to synthesize' "$log" && ! grep -q 'Tactic `decide`' "$log"; then echo type-error; return; fi
  echo other-error
}
run() {  # name file expected [label]
  local name=$1 f=$2 exp=$3 log="$OUT/$1.log" lab=${4:-$3}
  timeout 900 python3 tools/memtime.py lake env lean "$f" > "$log" 2>&1; local ex=$?
  local mt; mt=$(grep '\[memtime\]' "$log" | tail -1)
  local wall; wall=$(sed -n 's/.*wall=\([0-9.]*\)s.*/\1/p' <<<"$mt"); local rss; rss=$(sed -n 's/.*maxrss=\([0-9]*\)MB.*/\1/p' <<<"$mt")
  local obs; obs=$(classify "$log" "$ex")
  local v; if [ "$obs" = "$exp" ]; then v=PASS; else v=FAIL; FAIL=1; fi
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$name" "$lab" "$ex" "$obs" "$v" "$wall" "$rss" >> "$TSV"
}
# Phase 11: test IDs (file names without extension) must be unique over all test directories (fail-closed)
DUP=$(for d in tests/negative tests/negative2 tests/negative3 tests/negative11 tests/negative12 tests/negative13 tests/negative14 tests/negative15 tests/negative16 tests/negative17 tests/negative18 tests/negative19 tests/negative20 tests/negative21 tests/negative23 tests/negative24 tests/negative25 tests/positive tests/consistency tests/positive3 tests/positive4 tests/positive5 tests/positive6 tests/positive7 tests/positive8 tests/positive9 tests/positive10 tests/positive11 tests/positive12 tests/positive13 tests/positive14 tests/positive15 tests/positive16 tests/positive17 tests/positive18 tests/positive19 tests/positive20 tests/positive21 tests/positive23 tests/positive24 tests/positive26 tests/positive27 tests/positive28 tests/positive29 tests/positive30 tests/positive31 tests/positive32 tests/positive33 tests/positive34 tests/positive35 tests/positive36 tests/positive37 tests/positive38 tests/positive39 tests/positive40 tests/positive41 tests/positive42 tests/positive43 tests/positive44 tests/positive45 tests/refute4 tests/refute5 tests/refute6 tests/refute7 tests/refute8 tests/refute9 tests/refute10 tests/refute11 tests/refute12 tests/refute13 tests/refute14 tests/refute15 tests/refute16 tests/refute17 tests/refute18 tests/refute19 tests/refute20 tests/refute21 tests/refute23 tests/refute24 tests/refute25 tests/refute26 tests/refute27 tests/refute28 tests/refute29 tests/refute30 tests/refute31 tests/refute32 tests/refute33 tests/refute34 tests/refute35 tests/refute36 tests/refute37 tests/refute38 tests/refute39 tests/refute40 tests/refute41 tests/refute42 tests/refute43; do [ -d "$d" ] && ls "$d" | grep '\.lean$' | sed 's/\.lean$//'; done | sort | uniq -d)
if [ -n "$DUP" ]; then echo "duplicate test IDs: $DUP"; printf 'UNIQUE_TEST_IDS\tunique\t1\tduplicates\tFAIL\t-\t-\n' >> "$TSV"; FAIL=1
else printf 'UNIQUE_TEST_IDS\tunique\t0\tunique\tPASS\t-\t-\n' >> "$TSV"; fi
for f in tests/negative/*.lean tests/negative2/*.lean tests/negative3/*.lean tests/negative11/*.lean tests/negative12/*.lean tests/negative13/*.lean tests/negative14/*.lean tests/negative15/*.lean tests/negative16/*.lean tests/negative17/*.lean tests/negative18/*.lean tests/negative19/*.lean tests/negative20/*.lean tests/negative21/*.lean tests/negative23/*.lean tests/negative24/*.lean tests/negative25/*.lean; do
  [ -e "$f" ] || continue; run "$(basename "$f" .lean)" "$f" decide-false; done
for f in tests/positive/*.lean tests/consistency/*.lean tests/positive3/*.lean tests/positive4/*.lean tests/positive5/*.lean tests/positive6/*.lean tests/positive7/*.lean tests/positive8/*.lean tests/positive9/*.lean tests/positive10/*.lean tests/positive11/*.lean tests/positive12/*.lean tests/positive13/*.lean tests/positive14/*.lean tests/positive15/*.lean tests/positive16/*.lean tests/positive17/*.lean tests/positive18/*.lean tests/positive19/*.lean tests/positive20/*.lean tests/positive21/*.lean tests/positive23/*.lean tests/positive24/*.lean tests/positive26/*.lean tests/positive27/*.lean tests/positive28/*.lean tests/positive29/*.lean tests/positive30/*.lean tests/positive31/*.lean tests/positive32/*.lean tests/positive33/*.lean tests/positive34/*.lean tests/positive35/*.lean tests/positive36/*.lean tests/positive37/*.lean tests/positive38/*.lean tests/positive39/*.lean tests/positive40/*.lean tests/positive41/*.lean tests/positive42/*.lean tests/positive43/*.lean tests/positive44/*.lean tests/positive45/*.lean; do
  [ -e "$f" ] || continue; run "$(basename "$f" .lean)" "$f" accepted; done
for f in tests/refute4/*.lean tests/refute5/*.lean tests/refute6/*.lean tests/refute7/*.lean tests/refute8/*.lean tests/refute9/*.lean tests/refute10/*.lean tests/refute11/*.lean tests/refute12/*.lean tests/refute13/*.lean tests/refute14/*.lean tests/refute15/*.lean tests/refute16/*.lean tests/refute17/*.lean tests/refute18/*.lean tests/refute19/*.lean tests/refute20/*.lean tests/refute21/*.lean tests/refute23/*.lean tests/refute24/*.lean tests/refute25/*.lean tests/refute26/*.lean tests/refute27/*.lean tests/refute28/*.lean tests/refute29/*.lean tests/refute30/*.lean tests/refute31/*.lean tests/refute32/*.lean tests/refute33/*.lean tests/refute34/*.lean tests/refute35/*.lean tests/refute36/*.lean tests/refute37/*.lean tests/refute38/*.lean tests/refute39/*.lean tests/refute40/*.lean tests/refute41/*.lean tests/refute42/*.lean tests/refute43/*.lean tests/refute44/*.lean tests/refute45/*.lean; do
  [ -e "$f" ] || continue
  if grep -q '^theorem refute : ¬' "$f"; then run "$(basename "$f" .lean)" "$f" accepted refuted
  else printf '%s\taccepted\t-\tmissing-refute\tFAIL\t-\t-\n' "$(basename "$f" .lean)" >> "$TSV"; FAIL=1; fi; done
# N1: a negative multiplier cannot be written (numerators are natural numbers); generated by the converter
python3 converter/s88_upart_to_lean.py "${REVIEW:-/home/claude/preprint/repo/review}" "$(cat converter/SELECTED_KEY.txt)" \
  tests/results/N1_data.lean /dev/null --damage negmult > /dev/null || FAIL=1
sed -e 's/^namespace EL.S88/namespace EL.S88N1/' -e 's/^open Expr/open Expr EL.S88/' tests/results/N1_data.lean > tests/negative_generated_N1.lean
run N1_negative_multiplier tests/negative_generated_N1.lean type-error
# Python-side alignment (A2): the true data pass; a selection with one damaged key must be rejected
ZIPV=${CODEZIP:-/mnt/user-data/outputs/enzyme-loading-code-v2.31.zip}
python3 converter/check_frozen.py "$ZIPV" > $OUT/frozen_ok.log 2>&1; ex=$?
printf 'F1_frozen_alignment\taccepted\t%s\t%s\t%s\t-\t-\n' $ex "$([ $ex -eq 0 ] && echo accepted || echo rejected)" "$([ $ex -eq 0 ] && echo PASS || echo FAIL)" >> "$TSV"; [ $ex -eq 0 ] || FAIL=1
sed '2s/W\*\*2/W**3/' selection/SELECTION.tsv > $OUT/SELECTION_damaged.tsv
SEL=$OUT/SELECTION_damaged.tsv python3 converter/check_frozen.py "$ZIPV" > $OUT/frozen_bad.log 2>&1; ex=$?
printf 'F2_frozen_damaged_key\trejected\t%s\t%s\t%s\t-\t-\n' $ex "$([ $ex -eq 1 ] && echo rejected || echo accepted)" "$([ $ex -eq 1 ] && echo PASS || echo FAIL)" >> "$TSV"; [ $ex -eq 1 ] || FAIL=1
# Phase 05: letter data alignment with the frozen DB (true data accepted; a damaged copy rejected)
python3 -I converter/letters_to_lean.py "$ZIPV" check EnzymeLoadingLean/LetterData.lean > $OUT/letters_ok.log 2>&1; ex=$?
printf 'F3_letter_alignment\taccepted\t%s\t%s\t%s\t-\t-\n' $ex "$([ $ex -eq 0 ] && echo accepted || echo rejected)" "$([ $ex -eq 0 ] && echo PASS || echo FAIL)" >> "$TSV"; [ $ex -eq 0 ] || FAIL=1
sed '0,/⟨-1, -1, 0, 0, 0, -1⟩/s//⟨-1, -1, 0, 0, 0, 0⟩/' EnzymeLoadingLean/LetterData.lean > $OUT/LetterData_damaged.lean
python3 -I converter/letters_to_lean.py "$ZIPV" check $OUT/LetterData_damaged.lean > $OUT/letters_bad.log 2>&1; ex=$?
printf 'F4_letter_damaged_carrier\trejected\t%s\t%s\t%s\t-\t-\n' $ex "$([ $ex -eq 1 ] && echo rejected || echo accepted)" "$([ $ex -eq 1 ] && echo PASS || echo FAIL)" >> "$TSV"; [ $ex -eq 1 ] || FAIL=1
# Phase 06: the stored 20-state letters and the certificates against the frozen ZIP (true data accepted, damaged rejected)
python3 -I converter/tierdb_to_lean.py "$ZIPV" check EnzymeLoadingLean > $OUT/tierdb_ok.log 2>&1; ex=$?
printf 'F5_tierdb_alignment\taccepted\t%s\t%s\t%s\t-\t-\n' $ex "$([ $ex -eq 0 ] && echo accepted || echo rejected)" "$([ $ex -eq 0 ] && echo PASS || echo FAIL)" >> "$TSV"; [ $ex -eq 0 ] || FAIL=1
mkdir -p $OUT/damaged && cp EnzymeLoadingLean/TierDBData.lean EnzymeLoadingLean/ConeCertData.lean EnzymeLoadingLean/ConeCertAll.lean $OUT/damaged/
sed -i '0,/144115188075855872/s//144115188075855873/' $OUT/damaged/TierDBData.lean
python3 -I converter/tierdb_to_lean.py "$ZIPV" check $OUT/damaged > $OUT/tierdb_bad.log 2>&1; ex=$?
printf 'F6_tierdb_damaged_term\trejected\t%s\t%s\t%s\t-\t-\n' $ex "$([ $ex -eq 1 ] && echo rejected || echo accepted)" "$([ $ex -eq 1 ] && echo PASS || echo FAIL)" >> "$TSV"; [ $ex -eq 1 ] || FAIL=1
# Phase 07: the generator hints against the frozen code (true hints regenerate identically; a damaged hint file differs)
python3 -I converter/lettergen_hints.py "${REVIEWDIR:-/tmp/v231/x/enzyme-loading-code-v2.31/review}" $OUT/LetterGenData_regen.lean > $OUT/hints_ok.log 2>&1 && cmp -s $OUT/LetterGenData_regen.lean EnzymeLoadingLean/LetterGenData.lean; ex=$?
printf 'F7_hints_regeneration\taccepted\t%s\t%s\t%s\t-\t-\n' $ex "$([ $ex -eq 0 ] && echo accepted || echo rejected)" "$([ $ex -eq 0 ] && echo PASS || echo FAIL)" >> "$TSV"; [ $ex -eq 0 ] || FAIL=1
sed '0,/\[2, 9, 7, 2\]/s//[2, 9, 7, 3]/' EnzymeLoadingLean/LetterGenData.lean > $OUT/LetterGenData_damaged.lean
cmp -s $OUT/LetterGenData_regen.lean $OUT/LetterGenData_damaged.lean; ex=$?
printf 'F8_hints_damaged\trejected\t%s\t%s\t%s\t-\t-\n' $ex "$([ $ex -ne 0 ] && echo rejected || echo accepted)" "$([ $ex -ne 0 ] && echo PASS || echo FAIL)" >> "$TSV"; [ $ex -ne 0 ] || FAIL=1
cat "$TSV"
echo "overall: $([ $FAIL -eq 0 ] && echo PASS || echo FAIL)"
exit $FAIL
