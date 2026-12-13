# Release check v2.31 (2026-12-13): differential verification after the external audit

Environment: `env.txt` (as v2.30: Python 3.13.18, sympy 1.14.0, python-flint 0.9.0; 2 CPUs, 8 GB).

- Mathematical verifiers, `lib/`, certificates and `verify.py`: unchanged. `hashes_vs_RUN_completed_v2.29.txt`: 44 of 44
  verifier scripts, 351 of 351 inputs and 52 of 52 outputs (review/out = outputs of the v2.29 no-cache full run) have the
  SHA-256 of `release_check_v2.29/RUN_completed.json`. The result 44 of 44 is inherited from that run, which was not
  repeated; the 73 core negative damages of v2.30 are inherited (`release_check_v2.30/`), not repeated.
- Changed and rerun: `deps/closure.py` (self-cycles and cycles through ROUTE and REPLACED, main-text closure),
  `ledger.py` (history rows), `s151_map.py` (replacement shown as closed), `audit/threshold_forms.py` and
  `audit/table1_thresholds.py` (fail-closed), the paper (Online Resource Sections S3.5, S3.6, S3.8; main text Theorem 13,
  Section 8). Logs: `extract.log` (516 edges, 167 results), `ledger.log`, `closure.log` (INDEPENDENT 88, REPLACED 3,
  UNUSED 14, REQUIRED-OPEN 0, STRUCTURE CLOSED), `s151map.log`.
- Tests (new runs): `tests/test_deps.log` 24 of 24 damages rejected and the undamaged copy closed;
  `tests/test_deps_with_v2.30_closure.log`: the same damages against the v2.30 closure, 17 of 24 (the ROUTE self-cycle, the
  cycle through a replacement, the PARTWISE self-dependency, a duplicated ROUTE and the main-text cycle are not found, and
  two earlier cases were counted only through a crash); `tests/test_ledger.log` 21 of 21; `tests/test_audit.log` both
  audits PASS undamaged and 9 of 9 damages rejected; `tests/test_runner.log` 0 failures.
