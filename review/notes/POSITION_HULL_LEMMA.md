# Position hull lemma and block affinity (C3A, v2.8)

Status: proof (general T, every tier size n); exact checks in `verify_letter_algebra.py`, sections HULL and LETTERS.
This connects the kernel (General Kernel Reduction Lemma, `lib/compose.py`), the ring coordinates of the exterior transfer
(`notes/EXTERIOR_TRANSFER_THEOREM.md`) and the corner substitution of Lemma S55 (the vertex letters).

## Positions

Fix a tier t with n steps (an n-site chain T_0 .. T_n). Its routes are r = K (all tiers) and r = Up, the top form of tier
t - 1 (tiers t >= 1); the phosphatase P is the reference. In the kernel, z_{T_{i+1}} = z_{T_i} + sum_r v_{r,i} (z_r - z_P)
with v_{r,i} the effective flux of route r at step i and z_r = z_K or P_{t-1}. Define the **position** of the form T_i as
y(T_i) = sum_{l < i} v_{., l} (a vector with one entry per route), and kappa = y(T_n), the position of the top form.
A complex of a route at step i (substrate T_i, product T_{i+1}) has z_C = z_E + alpha z_{T_i} + (1 - alpha) z_{T_{i+1}},
i.e. position y(C) = y(T_i) + (1 - alpha) v_{., i}; a complex of P at step i (substrate T_{i+1}) has
y = y(T_i) + alpha v_{., i}. All positions lie on the segments between consecutive form positions.

**Column templates (derived).** In the local bases of the transfer (laws Up < U < K < P, rows Pp < Pt < zK < zP):

* form at position y: law U, row Pt + sum_r (y_r - kappa_r)(z_r - zP) (first and middle tiers: P_t is the row of the top
  form, so a lower form is P_t minus the increments above it);
* on the last tier the row coordinate is Q' = Q + Pp (Q the free first-form coordinate of the ring basis) and the form row
  is Q' - Pp + sum_r y_r (z_r - zP); no kappa (the reference form is the first form, at y = 0);
* complex of route r: own column law U + L_r, row form-row(y) + z_r; carrier column law L_r, row z_r, term W x_C;
* complex of P: own column law U + P, row form-row(y) + zP; carrier law P, row zP;
* free parts: u_K (law K, row zK), u_P (law P, row zP) on tier 0; u_T (law U, row Pt): the free part of the top form,
  whose own column has y = kappa.

The change Q -> Q' = Q + Pp is unimodular and triangular, and the last tier's output is the coefficient of the full wedge
Pp ^ Q ^ zK ^ zP before the contraction of Pp; since Pp ^ Q' = Pp ^ Q, the last-tier letter is unchanged.
*Checked exactly:* for the networks of Theorem 25 with sizes (2,2), (1,3,2), (2,2,2), (3,1,2,2), every species' law and row
vector computed by `ring_rows` (symbolic in v and alpha) equals its template with the positions above.

## The triangle difference and the translation

For a step with the two kinase routes Up, K and the phosphatase P, the root polytope lemma gives the closure of the step
region in (v_Up, v_K) as the hexagon H = {|v_Up|, |v_K|, |v_Up + v_K| <= 1}. **H = Delta_1 - Delta_1**, the Minkowski
difference of the triangle Delta_1 = conv{(0,0), (1,0), (0,1)} with itself. For one kinase route (first tier) the segment
[-1, 1] = [0, 1] - [0, 1]. Write v_i = p_i - q_i with p_i, q_i in Delta_1 (exists for every v_i in H) and translate every
position of the tier by c = sum_{i=1..n} q_i:

    y(T_k) + c = sum_{i <= k} p_i + sum_{i > k} q_i  in  n Delta_1,      kappa + c = sum_i p_i  in  n Delta_1,

and complexes, as convex combinations of consecutive forms, also lie in n Delta_1.

**Translation invariance.** First and middle tiers: every template depends on the positions only through y - kappa, so the
common translation changes nothing. Last tier: every column with Pt-coefficient 1 (forms, own columns of complexes) shifts
by w = sum_r c_r (z_r - zP) and the other columns do not change; this is the linear change of row basis Pt -> Pt + w,
which fixes the top wedge Pp ^ Pt ^ zK ^ zP, so the letter (output = final state only) is unchanged. Different tiers have
independent translations. Hence every tier letter at a realizable state equals the letter at translated positions in
n Delta_1 (with kappa in n Delta_1 as well).

## Three sets of positions

* **A (exactly realizable):** the positions (y of all variables of the tier, kappa) produced by realizable v (the relative
  interior of the step regions) and alpha in (0, 1).
* **B (correlated, after translation):** their images under the translation, a subset of the closure of
  {(sum_{i<=k} p_i + sum_{i>k} q_i)_k, sum p_i : p_i, q_i in Delta_1}. Positions of different variables are correlated.
* **C (independent hull):** every variable of a monomial and kappa independently in n Delta_1, a product of triangles
  (segments on the first tier). A is contained in B up to translation, and B in C.

Only the inclusion is used: a statement that holds at all vertices of C (each position block and kappa at a corner of
n Delta_1: {0, n} on the first tier, {(0,0), (n,0), (0,n)} on the others) holds on B and A by block affinity below. A
negative coefficient at a vertex of C is **not** a wrong-sign state: the vertex need not lie in B (its positions are not
correlated as in a chain), so the vertex letters serve the safe side only. The unsafe side uses realizable corners
(Theorem S53), a separate argument.

## Block affinity

In a local monomial each variable occurs once, or twice for a complex (own column and carrier, the carrier carrying no
position). So the position block y(v) of a variable v enters exactly one column, linearly, and the letter is affine in
each block separately. kappa enters every column with Pt-coefficient 1 through the same vector -sum_r kappa_r (z_r - zP):
this is the change of row basis phi = id + w (x) Pt^*, and Lambda(phi) is affine in w because Pt occurs at most once in a
basis wedge; so the letter is also affine in kappa (a rank-one update per column, one degree in total). Hence each letter
entry is multi-affine in the blocks (y(v_1), ..., y(v_k), kappa), and its minimum over C is attained at a product of
corners. *Checked exactly:* for every local monomial of the three tier types the total degree of every letter entry in
each block (y(v_i)_0, y(v_i)_1) and in (kappa_0, kappa_1) is at most 1.

## Scope

This lemma reduces the tier letters at realizable states to the cone spanned by the vertex letters; it does not certify
the cone generators (C3D) or the word-level statements (Lemmas S56, S57, Theorem S151).
