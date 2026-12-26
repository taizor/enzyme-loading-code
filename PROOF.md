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

The definitions to read are in `Network.lean`, the first half of `CascadeNet.lean`, and `Path.lean`, `Threshold.lean` (the forms).

## 2. The common idea: relative tangent vectors

Fix the one-way fluxes w of a steady state and let x be the amounts.  Write a tangent vector as x z (z is relative).  J kills x z if
and only if S diag(w) R z = 0 (R: reactant exponents); this does not contain x.  The condition that x z lies in the
range of S is that all conservation laws vanish on it: sum over the species of a law of x_s z_s = 0 (laws: K, P, and one per tier).

On a tier, S diag(w) R z = 0 says (`route_step`, `rung_lt`):
- z of a complex = z of its enzyme + a point between the z of the two forms of the rung;
- if the z of the enzymes of the tier lie in [-alpha, beta], alpha + beta > 0, then |z(t,i+1) - z(t,i)| < alpha + beta.

## 3. The safe side

**Only the kernel matters** (`EL.Network.stable_of_kernel`).  At fixed x shrink the net fluxes to 0.  At detailed balance -J X is
positive semidefinite, so the sign is right there.  The sign can only change where e_r(J) = 0, that is, where J kills a
nonzero vector of the range of S.  The loadings do not change along the way.  So let z satisfy section 2 and all laws; we show
z = 0 (`EL.Propag.kernel`).

Notation: omega = W + 1; lo_t, hi_t are the least and the greatest z of the forms of tier t; a_t is the z of its top form;
L = T - 1 is the last tier.  The enzymes of tier t are the top form of tier t-1, K and P.  Every loading is <= 1/W.

### 3.1 Propagation (`propagate`)

Let C be a set of laws (K, P, tiers) such that

- (M) C contains every *mixed* tier: lo_t <= 0 <= hi_t;
- (E) C contains a tier t of one sign if some enzyme e of t has its law in C, has the other sign, and |z_e| >= the least |z| of tier t;
- (S) C contains the law of an enzyme e if e acts on some tier t of C with lo_t <= -omega z_e (z_e >= 0) or hi_t >= -omega z_e (z_e <= 0).

*Then C contains all laws.*  Proof.  Multiply every law outside C by the sign y of its tier or enzyme, every law in C by y = 0, and
add.  The terms of the forms are y_t x z >= 0.  A free enzyme has x_e >= W sum(its complexes), so the enzyme e can give
W y_e z_e >= 0 to each of its complexes, which then has the coefficient (y_e + y_t)(s + z_e) + W y_e z_e, with s between lo_t and hi_t.  This
is >= 0 in each case (`packet`): if both laws are in C it is 0; if only e is outside, it is y_e (s + omega z_e), and (S) fails; if only t is
outside, it is y_t (s + z_e), and (E) fails; if both are outside, the signs agree, or it equals W |z_e|.  The sum is 0, so every
term is 0; hence no tier is outside C, and then (S) puts K and P into C.

Two choices of C are used.  C = empty: it satisfies (E) and (S), so there must be a **mixed tier**.  C = the laws that satisfy the
conclusion of one of the rules in one step: so **every law is explained by one rule**.

### 3.2 Two numbers alpha, beta

Consider z_K, z_P and those a_t (t < L) that satisfy (S).  Let beta and -alpha be the largest and the smallest of them (and 0).  Then
every tier is mixed, or
- negative with -hi_t <= beta, or -hi_t <= a_{t-1}, or a_t >= -alpha;
- positive with lo_t <= alpha, or lo_t <= -a_{t-1}, or a_t <= beta;

some tier has lo <= -omega beta, and some tier has hi >= omega alpha.  Replacing z by -z and dividing (`Raw.flip`, `Raw.norm`) we may
take beta = 1, alpha = p with 0 <= p <= 1, or alpha = beta = 0.  In the last case all widths are 0 and z = 0 follows from the first tier
upwards.  It remains to exclude beta = 1 (`no_raw`, `core`).

### 3.3 The envelope (`env`, `env_mixed`)

Let Pi_t, d_t, c_t be the sequences of Theorem 25 and D_t = (Pi_t + d_t) + c_t p, so that D_0 = 1 + p and
D_{t+1} = (n_t + 1) D_t + (-1)^t (1 - p).  By section 2 a tier is less than n_t (spread of its enzymes) wide.  By induction

    -lo_t + 1 < D_{t+1},      hi_t + p < D_{t+1}   (and < D_{t+1} - (1 - p) for even t),

and with D_{t+1} - 1 on the right for every t at or above a mixed tier.

### 3.4 The chain (`chain`, `chain'`)

Follow a large value downwards: |a_t| large forces the opposite extreme of tier t+1 below (1 + n_{t+1}) |a_t| + n_{t+1} (p or 1).  The chain
stops at a tier r that starts by itself, with a value < n_r D_r.  Solving the recursion gives: if some tier <= L-1 is mixed and a_{L-1} > 1, then
for some r <= L-1

    a_{L-1} < X_r + Y_r p,      hi_u < X_r + Y_r p for all u <= L-1,

where X_r, Y_r are the coefficients of the form Q_r (table in section 4).  If no tier <= L-1 is mixed, the start may add its own
small value (p or 1), times the product of the n_j + 1 above r.

### 3.5 The forms exclude everything (`core`)

Each form of Theorem 25 is z^2 - (Y + A) z + (Y A - B X) (`FormsXY.lean`).  For omega > Y a nonnegative value contradicts

    omega p <= X + Y p   and   omega < A + B p                                       (`noSol`).

W >= W* gives a nonnegative value at omega for all forms (`forms_of_ge`).
- The tier with lo <= -omega is the last one, because omega >= 2 Pi_L - 1 while the envelope gives -lo_t < 2 Pi_L - 1 for t < L.
- *a_{L-1} > 1 and a mixed tier below L.*  Tier L gives omega < (n_L + 1) a_{L-1} + n_L p, and 3.4 gives the two inequalities for Q_r.
- *Otherwise* omega < n_L D_L.  For even L this is the second inequality for the last form.  For odd L it is the one for the main form,
  and the first one holds if the tier with hi >= omega p is at most L-2.  If it is L: omega (1 + p) < n_L D_L is impossible.
  If it is L-1 and a_{L-1} <= 1: tier L-1 has both signs and its width is < n_{L-1} D_{L-1}, impossible.  If it is L-1 and a_{L-1} > 1: use the second
  chain of 3.4; r = 1 gives exactly the extra form, the other r follow from Q_r or from the main form.

So the forms of the theorem are not only sharp; each of them is what one pattern of signs needs.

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

- The safe side of Theorem 25 (Theorem S151 with Lemmas S52, S55, Proposition S58 and the classes of words, all with certificates) is
  replaced by section 3, which uses no table and no computer search.
- Theorem S53 and the depth weights of Lemma S22 in the proof of Theorem S54 are replaced by section 4.
- The moment determinant and the case list in the proof of Theorem 5 are replaced by section 5.
- The statements are the same.  An earlier Lean proof that follows the certificates of the paper more closely is in the branch
  `lean-theorem25` (241 modules).

## 7. Not proved here

The other theorems of the main text (Theorems 7, 12 to 14, 18 to 24 and the MAPK example).  The safe sides are statements about the
sign of e_r(J), as in the paper; they do not say that the states are stable.
