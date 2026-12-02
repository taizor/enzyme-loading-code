# Generator cones of the vertex letters (C3D, v2.8; Lemma S55, cone part)

Status: exact certificates for every non-generator, verified by `verify_generator_cones.py` (no floating point).

**Statement.** For each tier type the vertex letters (79 / 728 / 271, `research/TIER_LETTER_DATABASE.json`) lie in the cone of
33 / 282 / 77 generators: for each of the other 46 / 446 / 194 letters V there are generators G_i and integer polynomials
num_i, den in (W, n) with den * V = sum_i num_i * G_i entrywise, and with n = a + 1, W = s + 2a + 1 the polynomials den and
num_i have single-signed coefficients of one sign and den has a nonzero constant term. So c_i = num_i / den >= 0 and
den != 0 on the whole domain n >= 1, W >= 2n - 1 (the boundaries n = 1 and W = 2n - 1 are a = 0 and s = 0).

**How they were found (search only).** `generators/gen_v28_cones.py`: extreme rays by LP at 17 sample points (one
representative per ray, the lowest ID), the support of an LP solution at a sample point, then the exact solution on that
support over Q(n, W) (Cramer on independent rows, every entry checked) and the sign test. One support per letter suffices on
the whole domain; no piecewise certificate was needed.

**Comparison with the archive (data, outside the verifiers).** The generator rays equal those of the archived
`ksp_tgens_*.pkl` for all three types; 33 / 277 / 74 generator IDs coincide, the rest are other representatives of the same
rays (letters that are positive multiples of each other at the sample points; the multiple may depend on (n, W)).

**Patterns (C3D-4, `research/CONE_COEFFICIENT_PATTERNS.json`).** Support sizes 1-4; 4 / 18 / 10 distinct common
denominators; 8 / 11 / 7 certificates are parameter-free; letters certified by a single generator are positive multiples.
Not established: minimality of the generator sets (only floating-point LP evidence), a smaller generating set, symmetry
reductions (the mirror S of Lemma S72 was not used).

**Scope.** With the position hull lemma (`notes/POSITION_HULL_LEMMA.md`) this proves the reduction of Lemma S55: the safe
side holds iff every word of generators is nonnegative for W >= max_i W_i (the domain part max_i W_i >= 2n_t - 1 is the
domain lemma). It does not prove that the words are nonnegative (Theorem S151 rests on Section S3).
