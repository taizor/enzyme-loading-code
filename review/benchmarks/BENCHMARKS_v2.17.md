# Benchmarks v2.17 (2026-12-05, 2 CPUs, python-flint)

| verifier | rows | time | archived estimate |
|---|---|---|---|
| verify_wlemma.py (v2.15) | threshold lemma (analytic S134_threshold) | 3 s | - |
| verify_nonexit.py (v2.16-v2.17) | C157_d1, C157_d1bnb, C157_cover | 1,894 s (1,989 layouts, 1,995 leaves) | 604 base runs + splits (73 bases, 142,536 words) |
| verify_kindbc.py (v2.17) | C157_b4, C157_btop, C157_cb3, C157_cb12, C157_cpre, C157_charts | 1,635 s (2,592 layouts) | 4 + 6 + 24 + 266 + 70 runs and the chart checks |

Ledger: 46 of 116 needed computational obligations independently verified (v2.16: 40); Theorem S151 map: 22 open
obligation ids (v2.16: 28). tests/test_runner.py: 12 checks in about 25 s (v2.16: did not finish in 900 s).
