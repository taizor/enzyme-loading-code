# Benchmarks v2.27 (2026-12-08, 2 CPUs)

| step | rows | time |
|---|---|---|
| deps/closure.py (hardened) | all 115 | 2 s |
| tests/test_deps.py | 18 damages | about 30 s |
| verify_extbound.py | EXT-BOUND, EXT-TIGHT | under 1 s |
| tests/test_extbound.py | 5 damages | about 10 s |
| verify_s145.py | P166, P167, P169a_0/1, P169b_0/1 | 27 s |
| tests/test_s145.py | 8 damages | about 4 min |
| verify_bounce.py | L117, P118, P119 | 1.5 s |
| tests/test_bounce.py | 17 damages | about 40 s |
| verify.py --certificates --mode incremental | 42 verifiers (1 run) | about 1 min |
