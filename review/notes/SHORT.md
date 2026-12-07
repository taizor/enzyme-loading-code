# SHORT: Proposition S150, the short paths (v2.24)

Verifier `verifiers/verify_short.py` (about 35 s), negative tests `tests/test_short.py` (7). Independent of code/.

Words. From the letter database and the generator lists of certificates/generator_cones.json: start rows (closed paths: the
first generators with one or two variables from INIT to the level-1 or level-2 states; open-start paths: the middle generators
with two or three variables from the level-0 state), middle letters on tiers 1..T-2 (one-variable middle generators on L1 -> L1
and L2 -> L2, two-variable ones on L1 -> L2, the zero-variable letter on L2 -> L1), last generators (three variables from L1, two
from L2, into the final state). Words with non-generator letters are nonnegative combinations of generator words because every
letter is a nonnegative combination of the generators for W >= 2n - 1 (Lemma S55, C3D-CONE), and some lower bound below is
>= 2 n_t - 1 on every tier.

Thresholds. Closed T = 2: Theorem S47, W* = max(a, r) with a = n_1 (n_0 + 2) - 1 and r the largest root of q = W^2 - b W -
(2 n_0 (n_1 + 1) - 1), b = n_0 (n_1 + 2) - 2; q(b) < 0 so r > b; q is the form 0 of lib/h1 and a = beta_L - 1 (checked).
Closed T = 3: the forms of lib/h1 (beta >= delta, so W* >= beta - 1). Open paths: the forms of the extended path (n', n_0, ...),
beta nondecreasing in n', at n' = 1. Lower bounds used: beta - 1, means of two, (3 beta_i + beta_k)/4 - 1.

Results. Every nonzero value has nonnegative coefficients after n_t = 1 + a_t, W = B + w for one bound B, or (closed paths)
value - mu Q does with mu in {1, W, W + 1}: closed T = 2: 778 values (6 with Q), closed T = 3: 27,914 (10 with Q), open T = 2:
4,567, open T = 3: 206,266. The one-tier open problems: the 26 last letters with a level-0 -> final entry have all coefficients
> 0 for W >= 2n - 1, and 2n - 1 < W*(n', n) (beta_L - 1 >= 3n - 1 for the two-tier path (n', n)).

Counts. T = 2 equal the paper's (778, 4,567); at T = 3 the paper's alphabet (code/ksp_short.py) gives 28,066 and 206,158 values,
here 27,914 and 206,266 with the database generators. Both alphabets generate all letters; with Lemma S55 the generator words
suffice, so the difference does not affect the conclusion (the counts in the manuscript should name the alphabet).
