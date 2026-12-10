# Release check v2.29: no-cache full verification of the publication candidate

Tree: `git archive 007a310` (the verifiers, lib/, certificates, tests and verify.py are identical to those of the final commit;
only documentation, the ledger and the dependency files changed after 007a310) in a fresh directory with no `out/` and no
`.vcache`. Command: `python3 review/verify.py --certificates --mode full` (run.sh). Environment: env.txt.

Result: 43 PASS, 1 FAIL in 19405 s wall time (5.39 h summed).
The one FAIL, verify_composition.py, was killed by the memory limit of the container (dmesg: oom-kill, 3.6 GB resident) while
stale processes of an interrupted earlier session ran beside it; those were stopped. It was rerun alone in the same tree
(composition_rerun.log: VERIFIED, exit 0, reads nothing under code/), and `verify.py --mode incremental` in the same tree then
reused the 43 results of this full run and ran verify_composition.py again: 44 of 44 verifiers passed (completion.log,
RUN_completed.json with the SHA-256 of every input read and every output written).

Ledger and closure from this run (a fresh copy of the final commit with this out/, LaTeX of the source archive):
ledger 90 INDEPENDENT_VERIFIED; closure STRUCTURE CLOSED, REQUIRED-OPEN 0; outputs identical to the committed ledger files
(EVIDENCE.tsv up to the run time stamps).

Negative tests (tests/): every test except the five test_core_* of the large cascades (b23, d23, s1, t1, t23) was rerun in
the same tree; all damaged inputs were rejected, except one stale damage of test_deps.py (a ROUTE over P103_verify, which is
proved since v2.28), renewed and rerun on the final commit (tests_test_deps_HEAD.log: 18 of 18). test_core_d1 was also
rerun (11 of 11). The five other test_core_* rerun their verifier (9-70 min) for every damage, about 40 h in all; they were
not rerun in v2.29 (their tests and verifiers are unchanged since 2-4 December 2026, when all their damages were rejected,
BENCHMARKS_v2.1x.md).

| verifier | verdict | seconds |
|---|---|---|
| regress_theorem18_small.py | PASS | 116.4 |
| verify_boxes.py | PASS | 1.0 |
| verify_charts.py | PASS | 3.2 |
| verify_composition.py | FAIL | 66.7 |
| verify_core_a1.py | PASS | 759.4 |
| verify_core_b23.py | PASS | 533.6 |
| verify_core_bj1.py | PASS | 920.4 |
| verify_core_bt1.py | PASS | 180.3 |
| verify_core_d1.py | PASS | 1551.4 |
| verify_core_d23.py | PASS | 1506.5 |
| verify_core_t1.py | PASS | 3154.5 |
| verify_core_t23.py | PASS | 4058.2 |
| verify_exit.py | PASS | 248.6 |
| verify_generator_cones.py | PASS | 0.1 |
| verify_h1.py | PASS | 1004.1 |
| verify_kindbc.py | PASS | 2072.2 |
| verify_letter_algebra.py | PASS | 52.5 |
| verify_levels.py | PASS | 0.1 |
| verify_mapk.py | PASS | 1.7 |
| verify_modules.py | PASS | 177.2 |
| verify_nonexit.py | PASS | 1662.5 |
| verify_phaseC.py | PASS | 81.7 |
| verify_prefix_end.py | PASS | 0.1 |
| verify_premises.py | PASS | 0.9 |
| verify_rise2.py | PASS | 143.1 |
| verify_uparts.py | PASS | 285.2 |
| verify_coupled.py | PASS | 162.3 |
| verify_s88.py | PASS | 37.7 |
| verify_short.py | PASS | 22.9 |
| verify_shared.py | PASS | 117.3 |
| verify_theorem18.py | PASS | 8.6 |
| verify_transport.py | PASS | 163.5 |
| verify_wlemma.py | PASS | 4.1 |
| verify_word_grammar.py | PASS | 0.1 |
| verify_s137.py | PASS | 3.6 |
| verify_s139.py | PASS | 75.4 |
| verify_s140.py | PASS | 58.5 |
| verify_letters.py | PASS | 0.6 |
| verify_s141.py | PASS | 6.2 |
| verify_extbound.py | PASS | 0.8 |
| verify_s145.py | PASS | 32.3 |
| verify_bounce.py | PASS | 1.6 |
| verify_vertex.py | PASS | 101.9 |
| verify_firstfam.py | PASS | 25.6 |
