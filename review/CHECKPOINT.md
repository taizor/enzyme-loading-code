# CHECKPOINT (v2.10: P144 / Proposition S122, analytic premises, verification modes)

Baseline v2.9 = ce7ddd0, zip 9814ce1c6f138ab10a3c8f3e42193e40135c1b9eb6419dc6121c2d7585f1c480, manifest 3,111 entries:
verified. Ledger baseline 18/10/80/8.

| step | state | where |
|---|---|---|
| U parts of the kind-(d) tails | done: 5,580 (archived count); mirror-closed, no fixed point: 2,790 representatives | lib/c1.py |
| (C1) test | done: sided bounds, hypotheses, strip test with rho >= hd (16x cheaper than hd^2) | lib/c1.py |
| certificate search | done: 22,320 representative cases, 0 failures; Bj 21,700, Bj1x 617, K3 3, Mix 0 (1,554 s) | generators/gen_v210_core_d1.py -> certificates/core_d1.json; partial out/core_d1_partial.json (resumable) |
| verifier | done: PASS 1,829 s; 11 negative tests rejected | verifiers/verify_core_d1.py, tests/test_core_d1.py |
| premises | Lemma S108 every length (proved); regions = beta at actual sizes (regression), proofs in notes | notes/SIMILARITY_LEMMA.md, notes/P144_CORE_D1.md, verifiers/verify_premises.py |
| ledger | done: P144 INDEPENDENT_VERIFIED, 19/10/80/7; PREMISES.tsv lists the analytic premises with status | review/ledger.py |
| verify modes | full, incremental (cache key: verifier, inputs, lib, python, flint), smoke (fast verifiers, isolated) | review/verify.py --certificates --mode |

Restart: rerun the generator (resumes from out/core_d1_partial.json), then
`python3 review/verify.py --certificates --mode incremental --record-hashes`, ledger, tests test_core_d1, test_ledger, test_runner.
Next: P145 (Proposition S123), P146 series; hand-proof premises S64/S68/S92, S78, S99, S112.
