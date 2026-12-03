# CHECKPOINT (v2.11: Proposition S123 = rows P145_par, P145_c2, P145; premises S112, S126)

Baseline v2.10 = 3c598e9, zip 70944421636911c4c9f63f0f78aab4ba40c7bd362d8342b0bf8dc25a0f1e21b1, manifest 3,132 entries:
verified (Gate 0). Ledger baseline 19/10/80/7.

| step | state | where |
|---|---|---|
| P145_par | done: S1 family for >= 3 tiers and the whole word (P, p) proved for every length; symbolic steps + regression at 525 (sizes, j) | notes/TOP_PARAMETRIZATION.md, verify_premises.py TOP |
| top-tier tails | done: 47,040 tails, 12,096 K = mirror of 12,096 P rows, 19,920 U parts (9,960 mirror pairs) | lib/core_t.py |
| P145_c2 | verifier: recomputes 3 x 12,096 x 32 exact cases (no certificate: theta exact, no choice) | verifiers/verify_core_t23.py, lib/c23t.py |
| P145 (C1) | search done: 79,680 representative cases, 0 failures; Bj 77,991, BL1x 1,689, K3 0, Mix 0 (3,843 s) | generators/gen_v211_core_t1.py -> certificates/core_t1.json; lib/c1t.py |
| compression | exact theta (one test per case); prefix relaxation (Zt, D) proved by containment, 288 -> 144 region terms, ~5x | notes/TOP_PARAMETRIZATION.md section 4 |
| premises | S112: delta - beta <= n_L X_{L-1} proved (every length); S126 per-letter steps proved for every n, P | notes/S112_INEQUALITY.md, notes/S126_POLYTOPE.md |
| code layout | v2.10 modules (core_d, c1, c23) unchanged, so the P143/P144 results are reused; new: core_t, c1t, c23t | review/lib |
| P146 readiness | RegionTop(lower=2) for P146a; regression PREM-TOP2 (two-tier S1, e1 = 0); P145_c2 family covers P146a (C2) | lib/c1t.py, verify_premises.py |

Restart: if certificates/core_t1.json is missing, rerun the generator (resumes from out/core_t1_partial.json). Then
`python3 review/verify.py --certificates --mode incremental` (VERIFIERS.json hashes recorded), `python3 review/ledger.py`,
tests test_core_t23, test_core_t1, test_premises, test_ledger, test_runner.
Next: P146a (C1) with RegionTop(lower=2) in the classes (odd, even), (even, odd); P146b (one-tier word: exact similarities);
hand-proof premises S64/S68/S92, S78, S99 (items 1-3), theta_{L-1} exactness, last forms of Lemma S112.
