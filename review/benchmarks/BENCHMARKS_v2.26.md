# Benchmarks v2.26 (2026-12-07, 2 CPUs)

| step | rows | time |
|---|---|---|
| deps/extract.py (LaTeX -> 595 candidate edges) | - | 2 s |
| deps/closure.py (closure, classes, fail-closed checks) | all 115 | 2 s |
| tests/test_deps.py | 9 damages | 15 s |
| verify_letters.py | L83, L84, L94 | 0.5 s |
| tests/test_letters.py | 7 damages | 10 s |
| verify_s141.py | L163a, L163b, L165, L168_0, L168_a | 8 s |
| tests/test_s141.py | 7 damages | 1 min |
| explore/v226/s141_probe.py (triangle search, numerical) | - | 1 min |
| verify.py --certificates --mode incremental | 39 verifiers (2 run) | about 1 min |
