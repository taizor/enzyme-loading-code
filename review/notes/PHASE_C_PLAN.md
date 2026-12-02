# Phase C plan (prepared in v2.6, C0)

Target: Theorem 25 / Theorem S151 and the long rows of Section S3 (P143-P146, C157_d2), which rest on the original
programs (evidence RERUN_OUTPUT_ONLY or ORIGINAL_LOG_ONLY in OBLIGATIONS.tsv; estimates 120-1500 min per row).

## What is known now (research/PHASE_C_SURVEY.json, TRANSFER_KERNEL_CONNECTION.json)

* The 20-state transfer of Lemma S52 is, in the language of the General Kernel Reduction Lemma, a generalized Laplace
  expansion of the kernel determinant along the tiers: the cut data are which of {K, P, U_t} and which of
  {z_K, z_P, P_t} are used, with equal numbers; 20 = sum_j C(3, j)^2.
* Thirteen scripts are shared by three or more of the long rows: the small-core generators (ksp_core_sym, _symd,
  _symd_fl), the decoupled criterion (ksp_core_dec), the dead-word support function (ksp_hdead), the level-1 and
  level-1/2 class thresholds (ksp_l1class, ksp_l12class), the level-2 right cones (ksp_rcone2, ksp_risej_dec2), the
  suffix hull (ksp_shull), the closed forms (ksp_rule) and the tier letters (ksp_tletters).

## Steps

1. Independent implementation of the tier letters from the kernel rows (not from ksp_tletters.py), and an exact check
   that the products of tier matrices reproduce the vertex formula at small T (regression, not proof).
2. Exact classification of the states: reachable/observable for all parameters (symbolic), the three blocks of
   Theorem S53, the parity classes; no conclusion from rank at a fixed size.
3. Short-time certificates: export the cone generators and the level-1/2 thresholds that the long rows compute, as data
   files a verifier can check without code/.
4. Independent verifier for one long row (P144_dom first: 1 min; then P143 with its three parts), then the others.
5. In parallel, mathematical compression: whether the box/vertex structure of the General Lemma gives the vertex
   letters directly, which would replace the enumeration over U parts.

## Status after v2.8 (Phase C2) and the plan for C3/D

Done in v2.8 (independent of code/): step 1 (letters from the kernel rows: `lib/letters.py`, templates checked against
the kernel, all 1,078 vertex letters regenerated, `notes/POSITION_HULL_LEMMA.md`); the sign convention fixed
(`notes/TRANSFER_SIGN_GAUGE.md`); step 3 for Lemmas S55-S57 (exact certificates, `notes/GENERATOR_CONES.md`,
`notes/LEVELS_PREFIX_GRAMMAR.md`); the word grammar of Section S3 (coverage only). Step 2 in part: all 20 states
reachable and observable (exact support graph; spans full at a rational point); no exact quotient; exterior duality and
sign-gauged orthants fail (research/FAILED_REDUCTIONS.json, v2.8).

Next (v2.9, in this order):
1. P144_dom is covered (v2.7). P143 / Proposition S121 first, then S122-S124: reuse lib/cones.py (coefficient tests in a, s)
   and the certificate format of certificates/generator_cones.json; for each case fix ID, expected set, split,
   checkpoint, restart condition and maximal memory before any run (research/P143_COMMON_PRIMITIVES.json).
2. The single-variable classes (Lemmas S61-S64, Propositions S137, S139): the support function h_t of the U ratios as
   exact data; then Theorem S88 (the 4,752 tails) from the generator database.
3. Proposition S59 (sub-path monotonicity) as a separate obligation (its symbolic checks for T = 4..9 are regression; the
   paper's proof is for every T).
4. C8: invariant cones from the support functions of Lemma S64 (the orthant fails).
