# Benchmarks v2.22 (2026-12-06, 2 CPUs)

| step | rows | time |
|---|---|---|
| verify_coupled.py | P113_bad, P114_sym, P114_cone (CPL-*, DEAD-BELLMAN) | 189 s (structure and certificates 47 s, enumeration 142 s) |
| verify_uparts.py (reordered: certificates before the enumeration) | P113_cert, P113_open | 360 s |
| tests/test_coupled.py | 17 damages | about 10 min (16 fail before the enumeration) |
| tests/test_uparts.py | 17 damages | about 38 min |
| explore/v222/dead_cert.py (search) | dead certificates | 14 min |
