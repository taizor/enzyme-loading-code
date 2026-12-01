# General Kernel Reduction Lemma (v2.6, Phase B extension)

This note states and proves the reduction used by `verify_modules.py` (v2.5) and `verify_shared.py` (v2.6). It is a
statement about the determinant of the Jacobian at a steady state; it says nothing by itself about safety (the sign of
the coefficients), which is checked separately for each network, nor about local exponential stability.

## Setting

A **network of the class** consists of

* **families** F, each an ordered chain of substrate forms F_0, F_1, ..., F_n; a **step** is a pair (F_{i-1}, F_i);
* **routes** E + S <-> E:S <-> E + Q, both reactions reversible with mass action, where (S, Q) is a step of one family
  (a *kinase route* if Q = F_i, S = F_{i-1}; a *phosphatase route* if the reverse); the enzyme E is either an
  **external enzyme** or a **form of another family**; one complex E:S per route (no two routes share a complex);
* every step has at least one kinase route and at least one phosphatase route;
* the families can be ordered so that a form used as an enzyme belongs to an earlier family (**feed-forward**: the
  graph "family G supplies an enzyme to family F" is acyclic). External enzymes may act in several steps and several
  families (**sharing**), and may be **clamped** (chemostatted: not a species, no law).

Species: the conserved external enzymes, all forms, all complexes. Laws (k of them): one per conserved external enzyme
(the enzyme and its complexes) and one per family (its forms, the complexes whose substrate is one of its forms, and the
complexes whose enzyme is one of its forms). Free coordinates: the conserved external enzymes and the first form of
every family, paired with the laws in that order, so that L[:, free] = I.

At a steady state with one-way fluxes f1, b1 (binding), f2, b2 (catalysis) of each route put
sigma = f1 + b2 = b1 + f2, alpha = f1/sigma, phi = f1 f2/sigma, beta = b1 b2/sigma, J = phi - beta = f1 - b1 = f2 - b2,
and for each step D = sum_K beta_K + sum_P phi_P = sum_K phi_K + sum_P beta_P (the two are equal because
sum_K J_K = sum_P J_P at a steady state), v_R = J_R / D for every route R of the step.

## Statement

For every network of the class and every steady state with positive concentrations and one-way fluxes:

1. **Kernel.** ker S K~ (K~ = F nu+^T - B nu-^T, so that the Jacobian is S K~ X^{-1}) is spanned by the k vectors given
   by the free coordinates and the rows
   z_{E:S} = z_E + alpha z_S + (1 - alpha) z_Q (z_E = 0 for a clamped enzyme), and for each step
   z_{F_i} - z_{F_{i-1}} = sum_K v_K z_K - sum_P v_P z_P (with sum_K v_K = sum_P v_P),
   solved in feed-forward order. In particular rank S K~ = rank S = r = N - k and the listed laws are all the laws.
2. **Factorization and sign.** kappa := det (S K~)[dep, dep] = (-1)^r prod_routes sigma prod_steps D, hence
   (-1)^r e_r(M) prod x = prod sigma prod D * det(L X R~(v, alpha)), a k x k determinant. The factor is positive.
3. **Effective coordinates.** The realizable (v, alpha) are exactly the product over steps of
   P_step = {v : sum_K v_K = sum_P v_P, sum_K max(-v_K, 0) + sum_P max(v_P, 0) < 1} and of (0, 1) for every alpha.
   For one kinase and one phosphatase route P_step = (-1, 1); for two kinases and one phosphatase it is the open hexagon.
4. **Multi-affinity.** For each step, R~ = R~_0 + c w^T with w linear in that step's v's and R~_0, c independent of them;
   each alpha enters one row linearly. Hence, after any loading substitution x_E = u_E + W sum (complexes of E), every
   coefficient of det(L X R~) in the concentration variables is affine in each step's v-block and in each alpha
   (products of different blocks may occur), and it is >= 0 on the realizable set iff it is >= 0 at every vertex of the
   closure (the product of the closed step polytopes and [0, 1]^routes).

## Proof

*Complex rows.* The balance of the complex E:S is f1 (z_E + z_S) - (b1 + f2) z_{E:S} + b2 (z_E + z_Q) = 0 in the
log-perturbation z; with b1 + f2 = sigma this is the complex row. Substituting it, the binding and the catalysis of a
route both carry the same perturbation omega = phi (z_E + z_S) - beta (z_E + z_Q).

*Enzyme balances drop out.* In the balance of an enzyme (external or a form acting as enzyme) a route contributes
-(binding) + (catalysis) = -(the complex balance) = 0. So once the complex rows hold, enzyme roles impose nothing.

*Form balances.* For the forms of a family, the tail sums of the balances give, step by step,
sum_K omega_K = sum_P omega_P. Writing Delta = z_{F_i} - z_{F_{i-1}}: omega_K = J_K (z_K + z_S) - beta_K Delta,
omega_P = J_P (z_P + z_S) + phi_P Delta (S the lower form), and sum_K J_K = sum_P J_P gives
D Delta = sum_K J_K z_K - sum_P J_P z_P. Every z of an enzyme is a free coordinate, zero (clamped), or a form of an
earlier family, already expressed. So every kernel vector is determined by its free coordinates (dim <= k), and the
rows above solve all equations (dim >= k): dim ker S K~ = k. Since L S = 0 with L[:, free] = I (k independent laws),
rank S <= N - k = rank S K~ <= rank S: equality, and the laws span all laws.

*kappa.* Order dep = (complexes, non-first forms); r = #routes + #steps. In A = S K~, the column of complex c has
-sigma_c in row c, sigma_c in the row of its enzyme, b1 in the row of S and f2 in the row of Q. Eliminating the complexes
(pivots -sigma_c) is the substitution of the complex rows: det A[dep, dep] = prod_c (-sigma_c) * det A', where A' is the
form-balance block in the route perturbations; by the step above, enzyme rows of forms acting as enzymes become the
plain form balances. Replacing the rows of F_1..F_n by their tail sums (unimodular) and the columns by
Delta_i = z_{F_i} - z_{F_{i-1}} (unimodular) gives, in feed-forward order, a block lower-triangular matrix whose diagonal
entries are -D_step (the off-diagonal entries come from enzymes that are forms of earlier families). Hence
kappa = (-1)^{#routes} prod sigma (-1)^{#steps} prod D = (-1)^r prod sigma prod D. With L[:, free] = I and
R~[free, :] = I, Theorem 1 and Lemma 2 (the r-th compound of S K~ has rank one) give
e_r(S K~ X^{-1}) prod x = kappa det(L X R~), which is item 2.

*Effective coordinates.* Each route's (phi, beta, alpha) is free in (0, inf)^2 x (0, 1): given them,
sigma = beta/(1 - alpha) + phi/alpha, f1 = alpha sigma, b2 = (1 - alpha) sigma, f2 = phi/alpha, b1 = beta/(1 - alpha) are
positive one-way fluxes with b1 + f2 = f1 + b2; with any positive concentrations, mass-action rate constants follow.
The steady state imposes exactly sum_K J_K = sum_P J_P in each step (complex and enzyme balances hold by construction).
Each route belongs to one step, so the steps are independent. In a step, beta_K > max(-J_K, 0) and
phi_P > max(J_P, 0), so sum_K max(-v_K, 0) + sum_P max(v_P, 0) < D/D = 1; conversely, for v in P_step take
phi = max(v, 0) + eps, beta = max(-v, 0) + eps with the eps > 0 summing over (kinase betas, phosphatase phis) to
1 - (that sum): then D = 1 on both sides and J = v.

*Multi-affinity.* All rows are linear in the Delta's; the Delta of step j is linear in its v's with coefficients that are
rows of earlier forms and enzymes (independent of step j); every other row depends on step j only through Delta_j, with
a coefficient built from other parameters. So R~ = R~_0 + c Delta_j^T, a rank-one update, and
det(G_0 + a b^T) = det G_0 + b^T adj(G_0) a is affine in b. The loading substitution is linear in the concentrations and
free of parameters. A function affine in each block on a product of polytopes attains its minimum at a product of
vertices. QED

## Scope and limits

* The lemma gives the **normalization** and the **reduction**; whether the coefficients are >= 0 is a separate,
  network-by-network check (the vertex test). Composition (Theorem 7) needs, in addition, Lemmas 8-10 and the forest
  structure; a low-dimensional determinant for a network outside Theorem 7 does not by itself give safety.
* **Feed-forward is essential**; sharing of external enzymes is not an obstacle (their z is a free coordinate). A
  network in which a form acts as enzyme on its own family or on an upstream family is outside the lemma.
* The realizable set is for **all reversible rate constants**. With extra thermodynamic constraints (for example a
  common ATP affinity for all cycles) the product structure need not hold and the vertex test may be conservative.
* **Instances checked exactly** (kappa, kernel): every module mode of Theorem 7 (18), the composed networks of
  `verify_composition.py` (5) and the shared-enzyme networks of `verify_shared.py` (5), by `compose.check_factorization_flint`
  or `verify_modules.kernel_and_factor`. The proof above does not depend on these checks.
* The kernel code (`lib/compose.py`) implements one phosphatase route per step; the lemma allows several.

## Relation to the original certificates

The original programs (`code/exact_suite.py`, `gencert3.py`, `cert_clamped.py`) expand the one-way fluxes in conformal
flux rays per flux-direction pattern and require every coefficient in rays and concentrations to be >= 0. That is a
stronger, sufficient form of the property used by the proofs: (I) with coefficients that are functions of the rates,
>= 0 at every steady state. The vertex test proves exactly the latter. For Proposition 16 the per-pattern statement is
kept: patterns are boxes of the effective coordinates.
