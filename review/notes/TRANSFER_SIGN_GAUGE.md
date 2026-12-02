# Transfer sign gauge (C3B, v2.8)

Status: proof (general T) and exact check of every tier letter (`verify_letter_algebra.py`, section GAUGE). This fixes the
sign convention used from v2.8 on.

## The three conventions

1. **Ours (exterior transfer, `lib/letters.py`).** Local bases in the global orders: laws U_{t-1} < U_t < K < P, rows
   P_{t-1} < P_t (Q on the last tier) < z_K < z_P. A state of degree j is the basis element eta (x) xi with eta, xi the
   wedges of its coordinates in these orders. The tier operator wedges the tier's columns in column order and contracts the
   leading U_{t-1}, P_{t-1} (no sign). The first tier starts from the empty wedge, labelled (0,0,1; 0,0,1).
2. **Lemma S52 (generalized Laplace expansion, global inversion count).** The tier factor is
   (-1)^inv det Lambda[tier t, C_t] det P[tier t, D_t], with C_t, D_t the coordinates the tier uses and inv the number of
   pairs (c earlier, c' in C_t) with c > c' (laws and rows).
3. **Theorem S53 (local order).** Local coordinates K < P < U_{t-1} < U_t and z_K < z_P < P_{t-1} < P_t, with the sign
   (-1)^(eps_L + eps_R + u + pi) of its proof (i). These are the letters of the archived scripts (`ksp_vletters.pkl`).

## Statements

**(a) Ours = Lemma S52, letter by letter.** For an incoming set I and the tier's coordinates C, wedging e_I with the
tier's columns gives det Lambda[tier, C] e_I ^ e_C = (-1)^#{(c in I, c' in C): c > c'} det Lambda[tier, C] e_sorted. The
pairs with c = U_{t-1} do not count (U_{t-1} is the smallest coordinate), so the exponent is the inversion count of
Lemma S52; the sorted wedge starts with U_{t-1}, whose contraction has no sign. The same holds for the rows.
*Checked:* `letter_laplace` (determinants of submatrices, no wedge code) equals `letter` for all 153 + 145 + 100 local
monomials, symbolically in the positions and kappa.

**(b) Theorem S53 = D (ours) D.** Let D be the diagonal operator on the 20 states with D(s) the sign of the permutation
that reorders the state's coordinates from the ascending global order (U_t < K < P; P_t < z_K < z_P) to the local order
of Theorem S53 (K < P < U_t; z_K < z_P < P_t). Moving U_t past the k + p coordinates K, P and P_t past z_K, z_P gives

    D(s) = (-1)^(u (k + p) + pi (z_k + z_p)) = (-1)^((j - 1)(u + pi)),   j = k + p + u = z_k + z_p + pi,

so D = -1 exactly at (0,1,1; 1,1,0), (1,0,1; 1,1,0), (1,1,0; 0,1,1), (1,1,0; 1,0,1) and +1 at the other 16 states. Then
for every tier type and every local monomial

    T_S53,t = D T_ours,t D^{-1}   (D^{-1} = D),

i.e. D_t = D for every t: the gauge is **t-free**. *Proof.* The coefficient of the S53 letter is the same Laplace term
written in the local basis; the incoming state is read in the local order (sign D(s_in) relative to ours) and the
outgoing state is written in it (sign D(s_out)); the contracted U_{t-1}, P_{t-1}, placed after K, P in the local order,
give the remaining signs eps_L, eps_R and u, pi of the S53 rule. *Checked:* `to_s53` of our 79 / 728 / 271 vertex letters
equals the archived sets exactly (outside the verifier); inside the verifier, `gauge` = closed form at all 20 states, and
a reimplementation of the S53 rule from the text of its proof (i) agrees with D (ours) D on every letter.

**(c) Words, prefixes, partial paths.** D is diagonal with D^2 = 1, so for a product of letters of tiers t_0 < ... < t_1,
the (a, b) entry in the S53 convention is D(a) D(b) times the entry in ours. Hence:

* full words (initial (0,0,1; 0,0,1), j = 1, to final (1,1,1; 1,1,1), j = 3): D = 1 at both ends, so the values agree;
* prefixes from the initial state to a cut state s: they differ by D(s);
* suffixes (open start at s, ending at the final state): they differ by D(s);
* partial paths from a to b: D(a) D(b); open-start and open-end segments are the special cases above;
* odd and even tiers, the first tier (virtual U_{-1}, P_{-1}: ours starts from the empty wedge, S53 contracts the virtual
  pair; both give the same first-tier letter up to D(out), and D(initial) = 1) and the last tier (output = final, D = 1)
  need no separate rule.

**(d) The printed relation in Theorem S53, proof (i).** The proof stated that the S53 sign differs from the inversion
count of Lemma S52 by (-1)^((t-1)(a' - a) - a'), a = u + pi. This is not correct letter by letter: by (a) and (b) the
ratio is D(s_in) D(s_out), t-free, and the printed factor disagrees with it on entries with a' - a odd (counted in
`verify_letter_algebra.py`). The conclusion of the proof - word values agree - is unaffected, since D = 1 at the initial
and final states. The manuscript text was corrected in v2.8 (r8 edit "C3B").

## Convention fixed from v2.8

All v2.8 data (TIER_LETTER_DATABASE, GENERATOR_CONE_CERTIFICATES, LEVEL_BLOCK_MATRICES, PREFIX_END_CERTIFICATES) store
letters in **our** convention (= Lemma S52). Conversion to the archived (S53) convention is `to_s53` (multiply the (s, s')
entry by D(s) D(s')). Cone certificates V = sum c_i G_i are invariant under the conversion (the same D(s) D(s') multiplies
both sides entrywise). Level blocks, prefix values and cut-state sign statements must name the convention; in the S53
convention a prefix value at a state with D = -1 has the opposite sign.
