# Levels, the open end and the word grammar (C6, v2.8; Lemmas S56, S57, coverage of Section S3)

## C6-1 Lemma S56 (`verify_levels.py`)

Level of a state = k + p + u. Checked on all 1,078 vertex letters (7,531 entries):

1. every letter has a well-defined column count k (a complex of power 2 counts twice; all provenances agree) and moves
   level s to s + k - 1 (the "k variables" of the lemma are counted with multiplicity);
2. lower block Lo = {level 0, f = (0,0,1; 0,0,1)}: entries into Lo come only from Lo (144 entries), all strictly positive
   on the domain (positive coefficients in (a, s) and a positive constant term; the archived check tested the coefficients
   only);
3. upper block Up = {final, g = (1,1,0; 1,1,0)}: entries out of Up go only to Up (158 entries), all strictly positive;
4. D = 1 on Lo and Up, so the statements hold in both sign conventions.

**Correction.** Lemma S56 stated only "final-to-final entries are positive". A word at level 3 at an internal cut may
continue with the middle letter without variables (final -> g, entry 1), stay at g (single-variable letters) and return to
the final state (two-variable letters); the suffix factor is positive because of 3, not of the final-to-final entries
alone. The manuscript now names g (v2.8). Identically zero: no stored entry is zero; strict positivity is needed for the
level-0 prefix factor and the level-3 suffix factor; nonnegativity would not suffice for the "positive multiple".

## C6-2 Lemma S57 (`verify_prefix_end.py`)

The middle letters with a column into the final state are exactly 727 (the 728th is the letter without variables). Each
column is an exact nonnegative combination of columns of last letters (all supports lie in the 77 last generators; 1,255
terms), with the sign test of C3D. The start of the path is not touched, so the reduction applies to closed and open-start
paths alike; the open start is **not** closed by this lemma (its own classes are Propositions S140, S149, S150).

## C6-3 Word grammar (`verify_word_grammar.py`)

Alphabet from the database: (type, level in, level out). Closed paths: first mid^(T-2) last from level 1; open-start paths:
mid^(T-1) last from level 0. A finite automaton (start type, level, length capped at 4, bounce seen, rise position from the
start and from the end capped at 3, internal cut at level 0 or 3 seen; 682 states, 229 accepting) is searched completely;
every accepting state satisfies a class: R0 (Lemma S56 + Prop. S58), R3 (Lemma S57 + Prop. S58; at the cut after a closed
first tier the first letter's entry f -> final, checked positive), S98, S137, S139, S135, S91/S92, S88, S140, S149, S150. A
second rise needs a bounce (checked). This certifies **word coverage only**: the nonnegativity of the words of each class is
the cited proposition, and Proposition S59 (sub-path monotonicity, needed by Prop. S58 and S60) is a separate obligation.
