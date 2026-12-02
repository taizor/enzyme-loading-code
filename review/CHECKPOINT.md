# CHECKPOINT (v2.9, Phase C3: P143 / Proposition S121)

Baseline v2.8 = cfa5aa1, zip f8705bb4..., manifest 3,093 entries: verified (Gate 0). Ledger baseline 17/10/80/9.

| step | state | where |
|---|---|---|
| G0 baseline check | done | sha256sum -c MANIFEST.sha256 OK |
| kind-(d) tails from the DB | done: 12,960 tails, 3,384 K rows, 3,384 P rows (= archived counts) | lib/core_d.py |
| 3A mirror | done: P rows = mirror(K rows) with V1 <-> V2, exact | core_d.mirror_row |
| 3B bilinear lemma | done | lib/bilinear.py |
| pilot | 0.25 / 0.09 / 0.07 s per K row (gen / j1n1 / j1n2), one core | lib/c23.py |
| certificate search | done: 3 x 108,288 cases, 0 failures, lower bound of rho never needed (1,670 s) | generators/gen_v29_core_d23.py -> certificates/core_d23.json |
| verifier | done: PASS, 1,632 s; 14 negative tests rejected | verifiers/verify_core_d23.py, tests/test_core_d23.py |
| ledger | done: P143 INDEPENDENT_VERIFIED; 18/10/80/8 | review/OBLIGATIONS.tsv |
| manuscript | the four letters named in Propositions S121, S122; Methods v2.9 | journal/r8_edits.py |
| next | P144 / Proposition S122 ((C1) for the same tails): reuse lib/core_d.py tails; then P145, P146 with lib/bilinear.py | notes/P143_CORE_D23.md |

Restart: rerun the generator (it resumes from out/core_d23_partial_*.json if the row digest is unchanged).
