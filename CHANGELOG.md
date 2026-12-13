# Changelog

Working versions of the code archive (GitHub taizor/enzyme-loading-code). The paper's numbering is that of the main text
and Online Resource 1 of the same version. Full details: `review/CHECKPOINT.md`.

- **v2.31 (2026-12-13, final publication candidate after the external audit).** (A) `deps/closure.py`: a ROUTE that names
  its own result is refused (it was dropped silently), the owner of a replaced obligation depends on the replacing
  results, cycles are searched in the closures of Theorem S151 and of the main-text results, a crash of the closure is
  never a rejection in `tests/test_deps.py` (24 cases, 7 new). (B) The earlier route of Online Resource Sections S3.5-S3.6
  removed from the paper (`review/history/EARLIER_ROUTE_S3_5_S3_6.md`; its numbers left unused); Lemma S89 and
  Propositions S90-S92 proved as in the verified route; route paragraph for S3.8; ledger rows of the removed results kept
  as history. (C) The 27-motif limit after Theorem 13 is a remark with its evidence stated. (D) `audit/threshold_forms.py`
  and `audit/table1_thresholds.py` fail closed; `tests/test_audit.py` (9 damages). `s151_map.py` shows P170, P170a, P170b
  as closed by audited replacement. Verifiers, library and certificates unchanged since v2.29.
- **v2.30 (2026-12-13, final publication candidate).** DOI status checked (10.5281/zenodo.24453096 not registered at
  DataCite on 2026-12-13): statements, README and CITATION.cff no longer describe the Zenodo record as published.
  Proposition S81 stated for W >= W* and proved through the certificates of Proposition S82 (VX-S81); the earlier proof
  moved to `review/history/`. P13_faces reclassified as a cross-check of T18_unsafe (Proposition 15 rests on Theorems 13
  and 14); closure INDEPENDENT 90, REPLACED 3, UNUSED 21, REQUIRED-OPEN 0. Manuscript audit fixes (cross-references,
  typesetting, Methods). `review/audit/table1_thresholds.py`; `test_deps` damage renewed; the five core negative tests
  rerun (`review/release_check_v2.30/`). Verifiers, library and certificates unchanged since v2.29.
- **v2.29 (2026-12-10, publication candidate).** Manuscript and Online Resource 1 revised to the verified routes: new
  proofs of Proposition S82 and Theorem S88; the results of the earlier route of S88 (S71, S73-S77, S80, S81, S85-S87)
  marked as not used; remarks for S78 (rational box), S99 (completeness of the generator list), S131, S134 (verified
  route), S135 (chain of the proof), S96, S138-S140, S144, S148, S150; Methods and statements updated. Dependency ledger
  rebuilt from the revised LaTeX sources (INDEPENDENT 90, REPLACED 3, UNUSED 21, OUTSIDE-S151 1, REQUIRED-OPEN 0).
  `lib/vertex.py` frozen (the unused flip comparison removed); `review/README.md`, `review/audit/`, no-cache full run of
  the candidate in `review/release_check_v2.29/`.
- **v2.28.** Theorem S88 by an independent route: the 32 vertex-type U parts (exact chain decomposition, 2,976
  certified inequalities) and the 240 first-family tails (216 direct, 24 by K/P compensation); REQUIRED-OPEN 0.
- **v2.27.** Hardened dependency closure; the threshold bound of the extended path; Propositions S144, S145, S147; the
  bounce class (S95-S97).
- **v2.26.** Proof-dependency closure (fail-closed); S61, S62, S72, S141, S143, S146, S148 via S150.
- **v2.17-v2.25.** Independent verifiers for Corollary S135, Propositions S89-S92, S137-S140 and S149.
- **v2.5-v2.16.** Independent verifiers for the main text (modules, composition, MAPK switch), the letter database
  (kernel reduction, exterior transfer), H1 for every length, the transport lemmas and Proposition S134.
- **v1.1-v2.4.** Research scripts, release checks of the archived runs (`reference_logs/`).
