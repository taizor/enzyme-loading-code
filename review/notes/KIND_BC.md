# KIND_BC: kinds (b) and (c) of Proposition S131 for every length (v2.17)

Verifier: `verifiers/verify_kindbc.py` (library `lib/kindbc.py`, reusing `lib/exitd.py` and `lib/d1g.py`). Negative tests:
`tests/test_kindbc.py`. Rows: C157_b4, C157_btop (kind (b)), C157_cb3, C157_cb12, C157_cpre (kind (c)), C157_charts.

## 1. Reduction to the last non-carrier

Kind (b): D_{G,V} c over all suffix words, c a last column without KP part (17 columns, 22 (column, block) parts).
Kind (c): D_{G,V} c_dead + rho_bar_j c_kp (zeta, 1) over all-C_0 words, c a column with KP part (16 columns, 10 parts); the
U and K blocks contain the dead part only. Alternating words are core and pure carrier words are convex combinations of core
generators (Lemma S126). Every other word has a last non-carrier letter, on a tier f with j + 1 <= f <= L - 1, and only
carriers after it. By Lemma S127 (transport), Lemma S128 (defect), Lemma S130 (C_0 defect) and Corollary S129, all proved for
every length in verify_transport.py, r' at L - 1 lies in the interval of Lemma S127 (kappa_{L-1} <= 2 rho (P - 1)) shrunk on
both sides by

    kind (b): (D (X_{f-1} - 1) - 1) Q3,     kind (c): k D (X_{f-1} - 1) Q3 with k = 1 (n_f = 1), k = 2 (n_f >= 2),

Q3 = prod_{f < i <= L - 1}(n_i + 1). This is the model of the non-exit letters of kind (d) with f in place of the exit tier s,
so the exit configurations parametrize every (path, j, f) (COVER: 31 shape classes, no n_f split; J1 = specialization). In
particular j = L - 3 (C157_btop, the archived "top tails") is the configuration PARAM I with one S2 tier: no separate
parametrization is needed.

## 2. Kind (b)

All 22 parts have nonnegative coefficients on a rule-form domain (beta_f, beta_last, beta_main, beta_j, beta_{j+1}, beta_0)
in all 20 configurations: no tight part. The archived proof needed the relaxed shrink m >= ab/(a + b) and the top-tail
parametrization because it did not expose f.

## 3. Kind (c)

Six parts close on a domain. The four tight parts (last-247 U, last-181 K, last-255 U, last-175 K) are those of kind (d):
their value is V_c = W1 - c rho - (c + 1)(D Z_c + 2 (P - 1) rho), Z_c = Z' - (k - 1)(X_{f-1} - 1) Q3, i.e. the V of
notes/D1_G.md with Delta = 0 and R_c = (c + 1) Z_c + Y. The value lemma applies unchanged (V_c W1 = G(W1 - R_c); MONO
2 M - R_c + Y >= 0 gives monotonicity; G2 with M >= Y or H with M > 0). The charts are the homogenized layouts of D1_G with
eps = 1, case H split by n_f = 1 (b = 1, k = 1) and 2 <= n_f <= n_h (group (2 + u m)/(1 + u), k = 2); case S has n_f >= 2.
2,592 layouts (m1 160, m2 1,064, m3 1,368) close. Without the doubling of Lemma S130 for n_f >= 2 the bound fails
(e.g. sizes (1, 1, 2, 1, 1), j = 1, f = 2: G/W1^2 = -0.019 at the largest rule form), so Lemma S130 is essential.

The archived proof (domain B_f at the largest suffix tier, splits by n_h, 266 + 70 + 24 runs) is replaced: the largest
suffix tier plays no role here; the last C_0 non-carrier f and the first largest prefix tier h do.

## 4. Status

Closed: C157_b4, C157_btop, C157_cb3, C157_cb12, C157_cpre, C157_charts (the chart identities are the exact Path and exitd
quantities, checked in EXIT-SETUP, EXIT-CHARTS, BC-CHARTS). With C157_e, C157_d2, C157_d1 every computational obligation of
Corollary S135 is independent. Premises left (hand proofs): S78-S109 (the decoupled criterion and box constants),
S99-GENERATORS (completeness of the generator list (a)-(e)).
