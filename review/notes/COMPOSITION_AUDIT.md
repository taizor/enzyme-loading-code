# B12: analytic re-audit of the composition argument (Theorem 7, Lemmas 8-10, the forest induction)

Status: a written audit with short proofs in kernel coordinates. The finite checks of `verify_composition.py` (five
networks: exact identities and direct certificates) agree with it. **Neither is an independent machine certification of
the general induction**; the general statement rests on the proofs below and in Section 3 of the paper.

## 1. Kernel form of Lemma 8, with the sign

Take the normalization of the General Kernel Reduction Lemma: F = det(L X R~), laws paired with free coordinates
(external enzymes, then the first form of each family), so that (-1)^r e_r prod x = (positive factor) * F for every
feed-forward network, composed or not. Let a downstream module D be driven by a form y of the upstream part U (family
law l). Order laws and free coordinates as (U's, then D's other than y). Then

* D's law rows depend on U's coordinates only through z_y = r_y^T z_U (the kernel row of y in U), so their U-block is
  v r_y^T (rank one);
* x_y occurs only in row l (y's family law), as x_y r_y; the complexes of y as enzyme in D add c_y r_y to row l
  (c_y = their total concentration) and a D-block w^T;
* the rest of row l and of U's rows is U's own kernel matrix A (with x_y r_y in row l).

So G = [[A + c_y e_l r_y^T, e_l w^T], [v r_y^T, D_0]], det D_0 = D_c (y clamped), and the standalone D with y conserved
has the bordered matrix [[x_y + c_y, w^T], [v, D_0]], so D_s = D_c (x_y + c_y - s) with s = w^T D_0^{-1} v. The Schur
complement of D_0 gives det G = D_c det(A + (c_y - s) e_l r_y^T) = D_c (F_U + (c_y - s) dF_U/dx_y), because
det(A + t e_l r_y^T) is affine in t with slope r_y^T adj(A) e_l = dF_U/dx_y. Substituting (c_y - s) D_c = D_s - x_y D_c:

    F = D_c F_U|_{x_y = 0} + D_s dF_U/dx_y      (sign +; polynomial identity, so D_0 singular is allowed).

## 2. Lemma 9 (k inputs) and Lemma 10 (branching)

*k inputs from disjoint upstream parts.* The upstream matrix is block diagonal and each input couples through its own
rank-one term; the same computation with the matrix determinant lemma gives
F = sum_S D(S) prod_{i in S} dF_{U_i}/dx_{y_i} prod_{i not in S} F_{U_i}|_{x_{y_i}=0}, sign +. Disjointness of the
upstream parts is what makes the upstream matrix block diagonal; without it the Schur complement couples the parts.

*One form driving several modules.* Each branch j adds (c_j - s_j) e_l r_y^T; the slopes add because the determinant is
affine in row l along r_y: F = prod_j D_{c,j} F_U|0 + dF_U/dx_y (x_y prod_j D_{c,j} + sum_j gamma_j prod_{i != j} D_{c,i}),
gamma_j = D_{s,j} - x_y D_{c,j}.

## 3. The invariant (I) and the substitution

* (I) concerns F as a polynomial in the certificate variables with coefficients that are functions of the one-way
  fluxes, evaluated at one steady state: all factors are evaluated at the same state, so products and sums of
  polynomials with nonnegative coefficients have nonnegative coefficients. (I) is sufficient for the sign (x > 0, u >= 0);
  it is not claimed necessary.
* The output form y of U is a substrate form in U's certificate and is **not** substituted there; F_U|0 and dF_U/dx_y
  are sub-sums of its monomials (F_U has degree <= 1 in x_y), so both keep (I).
* y is substituted **once**, after every branch is attached: x_y = u_y + W sum_j C_j. In the formula above, x_y occurs
  only in x_y prod D_{c,j}; it becomes u_y prod D_{c,j} + sum_j (W C_j D_{c,j} + gamma_j) prod_{i != j} D_{c,i}, and
  W C_j D_{c,j} + gamma_j is the standalone certificate of branch j with y substituted at weight W. This is where the
  joint loading condition (free y >= W times all its complexes over all branches) enters.
* Clamped and conserved inputs: D_c and D(S) are the certificates of the clamped modes; by the General Lemma they carry
  the same positive normalization, so no sign bookkeeping remains (the "+-" of Lemma 9 is + in this normalization).
* W: (I) at W0 implies (I) at every W >= W0 (u -> u + (W - W0) sum C), for modules and for the composed F.

## 4. The forest induction

Order the modules so that each is attached as a leaf of the module forest (with edge directions forgotten). Attaching a
module with k inputs uses Lemma 9 (inputs from distinct upstream components, which the forest condition guarantees);
attaching further modules to an already used form uses Lemma 10; a module with no input is a product factor. Each step
preserves (I), so by induction on the number of modules (I) holds for every finite forest of certified modules, of any
depth and branching. A shared external enzyme between two modules breaks the forest structure of Theorem 7 (it adds a
law that couples them); such motifs are certified directly (Proposition 11, Section 4), not by this induction.

## 5. Findings

* No gap found. The kernel form removes the sign bookkeeping of Lemmas 8-10 and shortens their proofs.
* Two points the paper left implicit were added to Section 3 in v2.7 (one sentence each, no change of meaning): the
  substitution of a driving form is made once, after all its branches are attached, and the coefficients of (I) are
  functions of the one-way fluxes at the steady state under consideration, the same state for every factor.
