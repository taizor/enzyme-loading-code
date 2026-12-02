# Benchmarks v2.8 (Phase C2)

Wall seconds measured here (one core of a 2-core Linux machine, Python 3, sympy); estimates of checks.tsv are a different
kind of number. Peak memory is the maximal resident set of the process.

## Comparison with v2.7

| metric | v2.7 | v2.8 |
|---|---|---|
| independently verified proof obligations (of 116) | 14 | 17 (L77, L78, L79 added) |
| ledger: independent / rerun verified / rerun output only / original log only | 14 / 10 / 83 / 9 | 17 / 10 / 80 / 9 |
| vertex letters (first / mid / last) | not rebuilt | 79 / 728 / 271, equal to the archived sets after the gauge D |
| generators | not rebuilt | 33 / 282 / 77, the archived rays |
| exact non-negativity certificates | - | 686 cone (46 / 446 / 194) + 727 open-end columns, all complete |
| equivalence classes merged | - | 1,078 letters from 2,470 (monomial, corner) choices; 108 / 97 / 61 local monomials have the zero letter |
| level blocks: effective dimension | - | levels 1 and 2 full (9 each) for reachability and observability at a rational point |
| proof obligations removed by duality | - | 0 (exterior duality fails; research/EXTERIOR_DUALITY.json) |
| negative tests of the new verifiers | - | 18 of 18 damaged inputs rejected (tests/test_letters.py) |

## Lemma S55-S57: old and new

| row | old (original programs; checks.tsv estimate) | new: generation (search allowed) | new: verification (exact, no code/) |
|---|---|---|---|
| B_vletters + B_tgens | build rows, about 5 min; pickles | letters: 3 s (`gen_v28_letters.py`) | `verify_letter_algebra.py`: 40 s, 91 MB (templates, gauge, completeness, 1,078 letters) |
| L77 Lemma S55 | 2 min after the builds | generators by LP at 17 points + 686 exact supports: about 100 s (`gen_v28_cones.py`) | `verify_generator_cones.py`: 0.1 s, 29 MB |
| L78 Lemma S56 | 1 min | - | `verify_levels.py`: 0.1 s, 24 MB |
| L79 Lemma S57 | 1 min | 10 s (`gen_v28_prefix.py`) | `verify_prefix_end.py`: 0.1 s, 26 MB |
| word coverage | stated in the text | - | `verify_word_grammar.py`: 0.1 s (682 automaton states) |

## Sizes

| object | size |
|---|---|
| research/TIER_LETTER_DATABASE.json | 2.4 MB (1,078 letters, 7,531 entries, provenance) |
| certificates/generator_cones.json | 0.38 MB (686 certificates, 1,339 support terms) |
| certificates/prefix_end.json | 0.25 MB (727 certificates, 1,255 support terms) |
| new library and verifier code | lib/letters.py 440 lines, lib/cones.py 65, five verifiers 513 lines |

Coefficient patterns: support sizes 1-4; distinct common denominators 4 / 18 / 10; parameter-free certificates 8 / 11 / 7
(research/CONE_COEFFICIENT_PATTERNS.json). No piecewise certificate was needed.
