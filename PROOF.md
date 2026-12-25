# The proofs of Theorem 5 and Theorem 25 as they are done in Lean

This is a guide for a human reader.  It gives the statement, the steps of the proof in ordinary mathematical language, and the
Lean name of every step.  The Lean kernel checks all of it; nothing below has to be trusted.

## 1. The statement

A cascade has T >= 3 tiers; tier t has n_t >= 1 sites and the forms F(t,0), ..., F(t,n_t).  Every enzymatic step is
E + F(t,i) <-> C <-> E + F(t,i+1) with mass-action kinetics and arbitrary positive rates.  Three enzymes act on tier t: the top form
F(t-1, n_{t-1}) of the tier above (t >= 1), the kinase K and the phosphatase P.  The loading of an enzyme E is the amount of its
complexes (as an enzyme) divided by the free amount of E.  J is the Jacobian at a positive steady state, r the dimension of the
stoichiometric subspace, e_r(J) the sum of the principal r x r minors.  The sign is *stable* when (-1)^r e_r(J) > 0.  This is
necessary, not sufficient, for local exponential stability on the stoichiometric class.

W* is the largest root of the quadratic forms Q(W) = (W+1)^2 - beta (W+2) + delta of Theorem 25.

**Theorem 25** (`EL.Cascade.Theorem25`).
(S151) If every loading is <= 1/W*, the sign is stable.
(S54) For every lambda > 1/W* there are positive rates and a positive steady state with every loading <= lambda and the opposite sign.

The definitions to read are in `Network.lean`, the first half of `CascadeNet.lean`, and `Path.lean`, `Theorem25Forms.lean`,
`EvenForms.lean` (the forms).

## 2. The common idea: relative tangent vectors

Fix the one-way fluxes w of a steady state and let x be the amounts.  Write a tangent vector as x z (z is relative).  J kills x z if
and only if S diag(w) R z = 0 (R: reactant exponents); this does not contain x.  The condition that x z lies in the
range of S is that all conservation laws vanish on it: sum over the species of a law of x_s z_s = 0 (laws: K, P, and one per tier).

On a tier, S diag(w) R z = 0 says (`route_step`, `rung_step`):
- z of a complex = z of its enzyme + a point between the z of the two forms of the rung;
- z(t,i+1) - z(t,i) = v1 (z_U - z_P) + v2 (z_K - z_P), with (v1, v2) in the hexagon |v1|, |v2|, |v1+v2| <= 1
  (U is the top form of the tier above).
So z is determined by one number per tier, z_K, z_P and the *positions* (v1, v2 summed along the tier).

## 3. The safe side

1. **Only the kernel matters** (`EL.Network.stable_of_kernel`).  At fixed x shrink the net fluxes to 0.  At detailed balance
   -J X is positive semidefinite, so the sign is right there.  The sign can only change where e_r(J) = 0, that is, where J
   kills a nonzero vector of the range of S.  The loadings do not change along the way.  It is enough to show that the laws
   have only the solution z = 0.
2. **Elimination tier by tier** (`EL.Mn.transfer_schur`, `chain_inj`).  Three numbers connect a tier with the next one: z_K, z_P and
   the z of the top form.  Eliminating one variable maps the 20 minors (orders 0 to 3) of a 3 x 3 matrix linearly to the
   20 minors after the tier.  The laws have only the zero solution if the pivots and the last minor are not 0.
3. **The tier matrices are nonnegative combinations of local letters** (`EL.Mn.tier_cone`).  A tier is a sum of rank-one terms, one
   per species, so its transfer is a sum over choices of species.  A free enzyme has at least W times the amount of its
   complexes; this is where the loading enters.
4. **Words of letters are >= 0 for W >= W*** (`EL.Safe.safe_transfer`).  This is the long part.  Lemma S55 moves the positions to the
   vertices of a triangle, Proposition S58 reduces to connected words, and these are treated by the tiers on which they
   rise:

   | words | theorem |
   |---|---|
   | paths of one to three tiers | `closed2`, `open2`, `closed3`, `open3` (S150) |
   | no rise | `S137_class` |
   | rise on the first tier | `S139_class` |
   | rise in the middle | `S135_word` |
   | rise on tier L-2 | `S91_class_complete` |
   | rise on tier L-1 | `S88_class` |
   | bounce | `S98_bounce` |
   | paths with an open start | `S149_raw`, `open_all` |

   The inequalities are checked by the kernel (`decide +kernel`) from tables.  How the tables were found does not matter.
5. **Strict sign** (`EL.Mn.vec_pos0`, `vec_pos19`).  One product of letters is > 0, all others are >= 0.
6. `EL.Mn.cascade_kernel` puts 2 to 5 together for the laws of a cascade; `EL.Cascade.S151` applies it to the network.

## 4. The unsafe side

This proof is short and has no tables.

1. **A zero is enough** (`EL.Network.exists_negative`).  At fixed w, e_r(J) is affine in each 1/x_s.  If it is 0 at a state inside an
   open set of states and has the right sign on this set, reflecting one coordinate at a time shows that it is 0 near that
   state, hence identically 0.  But by S151 it is not 0 at a state with small loadings.  So the sign is wrong nearby.
2. **A zero exists if a list of strict inequalities holds** (`EL.Cascade.unsafe_of_data`).  Choose z.  We need x > 0 with loadings
   < 1/W and all laws 0 on x z.  If there is none, a hyperplane separates: there is one number y per law such that
   sum y x z < 0 for all admissible x (`separate`).  Raising the amount of one free species, or of one complex together with
   W times its enzyme, gives one linear inequality for y each time.  Starting from a tier whose forms have both signs of z,
   the inequalities give y = 0 for one law after the other, a contradiction.
3. **Amplification** (`EL.Sharp.chain_unsafe`).  Put z_K = 1, z_P = -p and let z run on a straight line along each tier.  The top form of
   tier t can reach any amplitude below
        m_t = m_{t-1} + n_t (m_{t-1} + (p or 1)),
   with alternating signs, where the first term is missing on the starting tier i.  So each tier multiplies by about n_t + 1.  The
   inequalities of step 2 become  m_L > W + 1  and  m_{L-1} > (W + 1) p.
4. **The forms** (`elim`, `wrong_mid`, `wrong_odd`, `wrong_main`, `wrong_extra`).  m_{L-1} = X + Y p.  Eliminating p gives, with N = n_L,
   N' = n_{L-1},

   | start | beta | delta |
   |---|---|---|
   | tier i <= L-1 | Y + (N+1) X | X + Y |
   | tier L, T odd | Y + N X | Y |
   | tier L, T even (P bound to tier L-2; X, Y taken there) | Y + N(N'+1) X + N | Y + N X + N + N Y |
   | the same, K also drives tier 1 | Y + N X | Y |

   These are exactly the forms Q_i, Q_L and Q_{L+1} of Theorem 25.  So W* is attained: below the largest root the sign can be
   wrong, and the four rows explain where the forms come from.

## 5. Theorem 5: the n-site cycle

The same idea gives a proof of half a page (`NSite.lean`, `NSiteNet.lean`).  One tier, K and P; put D = z_K - z_P.

**Safe side** (`cycle_kernel`).  Let z satisfy the rung equations and the three laws, and let M and m be the largest and the smallest
z of the forms.  Each rung changes z by less than |D| (or D = 0), so M - m < n |D| or M = m.  The z of the substrate part of a
complex lies between m and M.
- Law of K: x_K z_K + sum C (z_K + s_C) = 0 with x_K >= (n-1) sum C.  If z_K > 0, some s_C <= -n z_K, hence m <= -n z_K; if
  z_K < 0, then M >= -n z_K.  The same holds for P.
- With the laws of K and P the law of the forms becomes: sum F z = x_K z_K + x_P z_P.
If z_K and z_P have opposite signs, the first point gives M - m >= n |D|, a contradiction.  If both are >= 0 and not both 0, the second
gives M >= 0 and the first m <= -n max(z_K, z_P) <= -n |D|, a contradiction; the case <= 0 is the mirror image.  So z_K = z_P = 0,
hence M = m, and the second point gives z = 0.  With the kinase clamped put z_K = 0 (`clamped_kernel`).

**Unsafe side** (`unsafe_side`).  z_K = 1, z_P = -1 and forms on a straight line from l to -l with W + 1 < l < n; then steps 1 and 2
of section 4.

**A wrong sign is an instability** (`Eigen.lean`, `unstable_of_neg`).  The characteristic polynomial divided by its trivial power of the
variable has the value (-1)^r e_r(J) < 0 at 0 and tends to infinity, so J has a positive real eigenvalue.  This gives the second
half of Theorem 5 and `EL.Cascade.S54_unstable`.

## 6. Differences from the paper

- Theorem 1, Lemma 2, Lemma 3 (determinants on a kernel basis, the strict sign) are replaced by step 3.1 and 3.5.
- Lemma S52 (a generalized Laplace expansion) is replaced by the elimination of one variable, step 3.2.
- Theorem S53 and the depth weights of Lemma S22 in the proof of Theorem S54 are replaced by section 4.
- The moment determinant and the case list in the proof of Theorem 5 are replaced by section 5.
- Several certificates of the archive v2.31 are replaced by invariants; the statements are the same.

## 7. Not proved here

The other theorems of the main text (Theorems 7, 12 to 14, 18 to 24 and the MAPK example).  The safe sides are statements about the
sign of e_r(J), as in the paper; they do not say that the states are stable.
