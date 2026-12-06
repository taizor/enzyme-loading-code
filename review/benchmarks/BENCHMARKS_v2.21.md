# Benchmarks v2.21.3 (2026-12-06, 2 CPUs)

| step | rows | time |
|---|---|---|
| verify_uparts.py | P113_cert, P113_open (U-DIAG, U-REGION, U-PIECES, U-CERT, U-COVERAGE, U-COUPLED) | 213 s (tail enumeration 99 s, certificate check 113 s) |
| tests/test_uparts.py | 16 damages | about 40 min (each damage runs the verifier until its check fails) |
| explore/v221/u_cert.py (search, not a verifier) | LP search of the certificates, 2 processes | 225 s |

Ledger: 50 of 115 needed obligations independent; S151 open ids 17; 31 of 31 verifiers (incremental).
