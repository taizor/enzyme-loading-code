# review/: independent verification of the computer-assisted proofs (v2.29)

This folder re-derives every computer-assisted input of the proof of the two-enzyme law (Theorem 25 of the main text,
Theorem S151 of Online Resource 1) without using the research scripts in `code/`, and checks every certificate exactly.
`README_REFEREE.md` gives the short path through the main-text checks.

## What is proved, and what is computer-assisted

- **Proved by hand in the paper** (reviewed, not machine-checked): the reductions and the assembly of the induction
  (Propositions S58-S60, Theorem S151 as an argument), the linear-algebra lemmas of the main text, and the analytic steps
  named in each proof. The notes in `notes/` give the verified form of every analytic step that the verifiers rely on.
- **Computer-assisted** (exact): every finite family of polynomial inequalities, every enumeration of letters, tails and
  generators, and every identity with symbolic sizes. Each is checked by a verifier in `verifiers/` with exact
  arithmetic (sympy, python-flint): coefficient tests after explicit substitutions, exact linear algebra, and nonnegative
  rational multipliers of constraints that hold for W >= W* (the forms Q_i of Theorem 25, including the additional last
  form Q_{L+1} for even T). Linear programming is used only to *search* for multipliers (`explore/`); a multiplier is
  evidence only after the verifier has checked it exactly.
- **Numerical checks** (marked NUMERIC_CHECK or "not a proof" in the ledgers) are sanity checks and are never used as
  proof.

## The ledger

- `OBLIGATIONS.tsv`, `STATEMENTS.tsv`, `EVIDENCE.tsv`: every computational obligation of the paper and its evidence
  (`python3 review/ledger.py`).
- `deps/`: the proof-dependency closure. `deps/extract.py` reads the citations of the LaTeX sources (main text and Online
  Resource 1); `deps/closure.py` follows every result used by Theorem S151 (fail-closed: unregistered identifiers,
  cycles, stale outputs and replacements without an audited record are refused; since v2.31 also a ROUTE that names its
  own result, cycles through routes and replacements and cycles in the closure of the main-text results). Result of
  v2.31: INDEPENDENT 88, REPLACED 3 (audited, `deps/REPLACEMENTS.tsv`), UNUSED 14 (rows no longer used by any proof),
  REQUIRED-OPEN 0. The rows of the results removed from the paper with the earlier route of Sections S3.5-S3.6 (v2.31) are
  listed as history in OBLIGATIONS.tsv and not counted (v2.30: INDEPENDENT 90, UNUSED 21).
  Since v2.30 the leading faces of Theorems 13, 14 and Proposition 15 (P13_faces, archived run) are a cross-check of
  T18_unsafe (`audit/P13_FACES_AUDIT.md`); in v2.29 they were counted as OUTSIDE-S151 1.
- `S151_MAP.tsv`: the components of Theorem S151 and their obligations; `REVISION_MAP.tsv`: every correction of the
  paper found by the independent verification and its state.

## How to verify

```
pip install -r requirements.txt                          # versions of the release check (Python 3.13.18)
python3 review/verify.py --smoke                         # minutes: a few fast checks of the main text
python3 review/verify.py --certificates --mode full      # every verifier from scratch (5.4 h on 2 cores in v2.29, up to about 4 GB)
python3 review/verify.py --certificates --mode incremental   # reuses a verifier's stored result only if the verifier,
                                                         # its inputs, lib/ and the interpreter are unchanged
python3 review/ledger.py && python3 review/deps/closure.py && python3 review/s151_map.py
for t in review/tests/test_*.py; do python3 $t; done     # negative tests: damaged inputs must be rejected (several hours)
```

Each verifier runs in a subprocess that records every file it opens; a verifier that reads `code/`, an undeclared file,
or writes outside `review/out/` fails. `VERIFIERS.json` lists the verifiers with the SHA-256 of their inputs.
Run the full verification alone: two heavy jobs at once can exceed 8 GB (one verifier was killed by the memory limit
when tests ran beside it; see `release_check_v2.29/`).

## Layout

- `verifiers/` (44 verifiers), `lib/` (shared exact routines), `certificates/` (multiplier certificates, gzip JSON),
  `notes/` (the mathematics of each verified route), `tests/` (negative tests), `explore/` (certificate search; not
  evidence), `audit/` (audits of the printed text, e.g. `audit/threshold_forms.py`: the forms of Theorem 25 as printed
  equal `lib/h1` and the rule forms on 3,000 paths), `benchmarks/`, `out/` (outputs of the last run),
  `release_check_v2.29/` (the no-cache full run of the publication candidate: logs, times, environment, hashes),
  `release_check_v2.30/` (the differential check of v2.30 and the five core negative tests), `release_check_v2.31/`
  (the differential check of v2.31), `history/` (text removed from the paper, kept as research history only), `audit/`
  (fail-closed formula audits with their negative tests, tests/test_audit.py).

## Known limitations

- The hand-proved steps are reviewed but not formalized (a Lean formalization is planned after publication).
- The leading faces P13_faces (main text, Theorems 13, 14 and Proposition 15) rest on one run of the archived exact
  scripts, not on an independent verifier; since v2.30 they are a cross-check, because the unsafe sides follow from the
  unsafe side of Theorem 18 (T18_unsafe, independently verified). See `audit/P13_FACES_AUDIT.md`.
- Proposition S81 and the other results of the earlier route of Sections S3.5-S3.6 were removed from the paper in v2.31
  (`history/EARLIER_ROUTE_S3_5_S3_6.md`; the insufficient earlier proof of S81 in `history/EARLIER_ROUTE_S81.md`).
- The limit of the normalized determinant for 27 motifs (main text, after Theorem 13) is a remark, not a theorem: it rests
  on a weight gap computed by the research scripts only (`audit/P13_FACES_AUDIT.md` section 5).
- Theorems S71, S73, S74, S76 and S85-S87 belong to an earlier route of Theorem S88; they are not used by the proof
  and their finite checks were not repeated (`notes/S88_OBLIGATIONS.md`).
