# Audited replacements (v2.27)

Each section justifies one REPLACED row of deps/OVERRIDES.tsv; deps/REPLACEMENTS.tsv binds the row to this file by its
SHA-256, and deps/closure.py refuses a replacement without a record, with another note hash, with ids that prove no result,
or (kind SAME) with replacing results that have no independent route. The mathematical implication below is the audited part.

## P170
Obligation P170 (Proposition S148) is replaced by SHORT-O2 and SHORT-O3 (Proposition S150, verify_short.py).
Proposition S148 states: for open-start paths with T = 3 (words that rise at j = 1 = L - 1) and T = 2 (no rise), with a
two-variable first letter, every connected word is nonnegative for W >= W*(n', n_0, ..., n_L) and every n' >= 1.
Proposition S150 states: every connected word of an open-start path with T = 2 or 3, with a two- or three-variable first
letter, is nonnegative for W >= W*(n', n_a, ..., n_b) and every n' >= 1. The class of S148 is a subclass (same path
convention, same threshold, same quantifier over n'), so S150 IMPLIES S148. SHORT-O2 (T = 2) and SHORT-O3 (T = 3) are the
independent verifications of the two open cases of S150 (all start rows: middle generators with two or three variables from
the level-0 state; all middle letters including the bounce letter; all last generators).

## P170a
Obligation P170a (Proposition S148 (a), T = 3, rise at j = 1 = L - 1) is replaced by SHORT-O3: the words of S148 (a) are
connected open-start words with T = 3 and a two-variable first letter, so S150 (case T = 3, SHORT-O3) IMPLIES S148 (a).

## P170b
Obligation P170b (Proposition S148 (b), T = 2) is replaced by SHORT-O2: S150 (case T = 2, SHORT-O2) IMPLIES S148 (b).
