# Benchmarks v2.25 (2026-12-07, 2 CPUs)

| step | rows | time |
|---|---|---|
| verify_s137.py | P159 | 3 s |
| tests/test_s137.py | 16 damages | about 1 min |
| verify_s139.py | L160, P161, P161_13, P161_2, P161_2x | 71 s |
| tests/test_s139.py | 16 damages | about 6 min |
| verify_s140.py | P162 | 59 s |
| tests/test_s140.py | 6 damages | about 5 min |
| explore/v225/s139_cert.py s1,kp (130 Step 1 keys, 16 KP parts; LP search) | - | about 4 min |
| explore/v225/s139_cert.py sp (56 special pairs, DEAD2 chains; LP search) | - | about 40 min |
| verify.py --certificates --mode incremental | 37 verifiers (3 run) | about 2.5 min |
