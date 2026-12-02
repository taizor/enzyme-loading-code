# Exterior transfer theorem for Theorem 25 (C2, v2.7)

Status: statement and proof (general T); exact regression for T = 2..6 (`verify_phaseC.py`, section XFER). This is the
foundation for an independent derivation of the tier letters of Lemma S52. v2.8: the vertex letters of Lemma S55 are
rebuilt from it (`lib/letters.py`, `verify_letter_algebra.py`); the generator cones are treated in C3D.

## Setting

The network of Theorem 25 (`lib/transfer.py`, `theorem25`): T tiers, tier t an n_t-site chain; every step of tier t has
the kinase K, for t >= 1 also the kinase top_{t-1} (the top form of tier t-1), and the phosphatase P. By the General
Kernel Reduction Lemma, (-1)^r e_r prod x = prod sigma prod D * F with F = det(L X R~); after the loading substitution
x_E = u_E + W sum (complexes of E) for E = K, P and every top form that acts as a kinase.

## Ring coordinates (C2-1)

Laws: U_0 < ... < U_L < K < P (family laws and enzyme laws; L = T - 1). Rows: P_0 < ... < P_{L-1} < Q < z_K < z_P with
P_t the kernel row of the top form of tier t and Q the free coordinate of the last tier. The change from the free
coordinates of the General Lemma (z_K, z_P, first form of each tier) is triangular with unit diagonal: the row of the top
form of tier t is the first form of tier t plus a combination of earlier coordinates. Hence it is unimodular, and
det(L X R~_free) = eps * det(L_ring X R~_ring) with eps = (sign of the law permutation) * det(change) (computed; eps = 1
for the orderings above in every case checked). Locality: a species of tier t (a form of tier t, or a complex whose
substrate is in tier t) has its law vector in span{U_{t-1}, U_t, K, P} and its row vector in
span{P_{t-1}, P_t (Q if t = L), z_K, z_P}: forms of tier t are P_t minus the step increments above them, the increments
being combinations of z_K - z_P and P_{t-1} - z_P; complexes add the enzyme's coordinate (z_K, z_P or P_{t-1}) and lie
between two forms; laws of complexes are U_t plus the enzyme's law (K, P or U_{t-1}). The carrier of a complex (its
enzyme's column in the substituted determinant) has the enzyme's law and row vectors, also local to the complex's tier.

## The transfer (C2-2)

Cauchy-Binet: F = sum over k-sets of columns of det(laws of the columns) det(rows of the columns) times the product of
the columns' terms; a column is a species, and its term is x_s, or for an enzyme column one of u_E, W x_C (C a complex of
E). Write both determinants as top-degree wedges, in the same column order, with columns sorted by tier (the term of a
column decides its tier: u_E at the tier of E, W x_C at the tier of C; K and P: u_K, u_P at tier 0).

*Claim.* After the columns of tiers 0..t, the law wedge is U_0 ^ ... ^ U_{t-1} ^ eta_t + (terms that vanish in the
final top degree) with eta_t in Lambda(A_t), A_t = span{U_t, K, P}; likewise rows with xi_t in Lambda(B_t),
B_t = span{P_t (Q), z_K, z_P}. *Proof.* Induction on t. The columns of tier t are local, so the wedge after them lies in
U_0 ^ ... ^ U_{t-2} ^ Lambda(span{U_{t-1}, U_t, K, P}). No later column touches U_{t-1}, so a term without U_{t-1} is
zero in the final top-degree wedge; the others are U_{t-1} ^ eta_t, and since U_{t-1} is the smallest element of the
local basis, eta_t is the left interior product of the wedge with U_{t-1}* - no sign arises. The same holds for the rows
with P_{t-1}. QED

*Equal degrees.* Every column adds one law vector and one row vector, and every tier t >= 1 removes one of each, so
deg eta_t = deg xi_t = j. The state space after a tier is the sum over j = 0..3 of Lambda^j(A_t) (x) Lambda^j(B_t), of
dimension 1 + 9 + 9 + 1 = 20: exactly the cut data (k, p, u; z_k, z_p, pi) of Lemma S52 with k + p + u = z_k + z_p + pi.
The other 44 subsets of {K, P, U_t} x {z_K, z_P, P_t} are excluded by the degree count alone.

*Tier operator.* For tier t >= 1, T_t(eta (x) xi) = sum over subsets of the tier's columns, in column order, of
iota_{U_{t-1}*}(eta ^ lambda_1 ^ ... ) (x) iota_{P_{t-1}*}(xi ^ rho_1 ^ ...) times the product of the terms; tier 0 has no
contraction. The initial state is 1 (j = 0); F_ring is the coefficient of (U_L ^ K ^ P) (x) (Q ^ z_K ^ z_P) after tier L.
Lemma S52 starts from (0,0,1; 0,0,1): a virtual U_{-1}, P_{-1} contracted at tier 0; the two conventions differ by this
relabelling of the initial state only.

*Repeated variables and global columns.* A complex C occurs in its own column (term x_C) and in its enzyme's column
(term W x_C); choosing both gives x_C^2 with factor W, once (two distinct columns). The columns of K, P and top_{t-1} are
shared by several tiers; using one twice wedges the same law vector twice and vanishes, so each column is used at most
once without bookkeeping. An empty choice at a tier keeps the state and the contraction then requires U_{t-1}, P_{t-1}
to be present already (otherwise the term is zero).

*Signs.* The global orders put U_0..U_{t-1} and P_0..P_{t-1} first, so the contraction is the removal of the leading
element and the wedge signs are the merge signs in the local bases; the sign of Lemma S52 ((-1) to the number of
inversions between the columns of earlier tiers and those of tier t) is the same quantity written in global positions.
**Relation to Theorem S53 (G0-3, closed in v2.8).** The letters of this transfer equal those of Lemma S52 letter by
letter, and the letters of the tier-independent local sign of Theorem S53 are D T D with the t-free diagonal gauge
D(s) = (-1)^((j-1)(u+pi)) (-1 exactly at the four states 011110, 101110, 110011, 110101; +1 at the initial and final
states). Full words agree; prefixes, suffixes and partial paths differ by D at the open ends. Proof and checks:
`notes/TRANSFER_SIGN_GAUGE.md`, `verify_letter_algebra.py` GAUGE. The t-dependent factor printed in the proof of
Theorem S53 (i) is not the letter-wise relation; it was corrected in the manuscript (v2.8).

## Regression (exact)

`verify_phaseC.py` XFER: ring coordinates unimodular and local for 12 size vectors (T = 2..6); the transfer equals the
direct determinant symbolically in all variables (x, u, v, alpha, W) for 8 cases with T = 2, 3, and at 30 points
(vertex values of v and alpha, integer concentrations and W) for T = 4..6. The transfer takes about 0.1 s per point at
T = 6, the direct determinant longer; symbolic direct determinants at T = 4 exceed the memory of this machine.
