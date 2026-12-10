# Benchmarks v2.28 (2026-12-10, 2 CPUs)

| step | rows | time |
|---|---|---|
| explore/v228/vertex_cert.py (search, 2 processes) | 32 parts, 2,976 inequalities | about 27 min |
| explore/v228/first_cert.py (search, 2 processes) | 24 tails | about 12 min |
| verify_vertex.py | VX-* (P103_verify, P103_sym, P103_sym2) | 1-2.5 min |
| verify_firstfam.py | FF-* (T106) | 30-40 s |
| tests/test_vertex.py | 10 damages: 8 rejected, 2 inappropriate (logged, removed) | about 25 min |
| tests/test_firstfam.py | 10 damages, all rejected (after the check_cert fix) | about 8 min |
| verify.py --certificates --mode incremental | 44 verifiers (2 run) | about 2.5 min |
| deps/closure.py | REQUIRED-OPEN 0 | 2 s |
