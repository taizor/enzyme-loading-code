# The proofs as they are done in Lean

A guide for a human reader: the statements, the steps in ordinary mathematical language, and the Lean name of every step.  The Lean kernel
checks all of it; nothing below has to be trusted.

## 1. The networks and the statements

An `Arch` (`Gen.lean`) has finitely many *tiers* t with n_t >= 1 steps, hence forms F(t,0), ..., F(t,n_t), and finitely many *external
enzymes*.  On every step a nonempty set of enzymes acts; each is an external enzyme or a form of some tier.  Every enzymatic step is
E + F(t,i) <-> C <-> E + F(t,i+1) with mass-action kinetics and arbitrary positive rates.  Cascades, forests, shared enzymes and feedback
loops are all of this kind.

The loading of an enzyme E is the amount of the complexes in which it is the enzyme, divided by the free amount of E.  J is the Jacobian at
a positive steady state, r the dimension of the stoichiometric subspace, e_r(J) the sum of the principal r x r minors.  The sign is *stable*
when (-1)^r e_r(J) > 0.  This is necessary, not sufficient, for local exponential stability on the stoichiometric class.

`A.Safe lam`: every positive steady state with all loadings <= lam has the stable sign.
`A.Exact W`: W > 0, A is safe at 1/W, and for every lam > 1/W some positive steady state with all loadings <= lam has a positive real
eigenvalue.

| theorem of the paper | statement in `Statement.lean` | content |
|---|---|---|
| 5 | `T5` | n-site cycle, n >= 2: `Exact (n - 1)` |
| 7 | `T7` | forest, every external enzyme on one tier: `Safe (1/W)` if W > 0 and W >= n_t - 1 for all t |
| 18 | `T18` | two tiers, one phosphatase on both: `Exact (max (a, W_rr))` |
| 19 | `T19` | three tiers, one phosphatase on all: `Exact (max (F1, F2, F3, F4))` |
| 20 | `T20` | T >= 2 tiers, one phosphatase on all |
| 21 | `T21` | two tiers, one kinase on both |
| 22 | `T22` | T tiers, one kinase on the tiers a < b |
| 23 | `T23` | T >= 2 tiers, one kinase on all |
| 24 | `T24` | two tiers, both enzymes on both |
| 25 | `T25` | T >= 3 tiers, both enzymes on all |

Theorem 7 is proved for any number of enzymes per tier and per step.  The hypotheses are satisfiable (`exists_state`).

## 2. The general criterion

### 2.1 Relative tangent vectors

Fix the one-way fluxes w of a steady state and let x be the amounts.  Write a tangent vector as x z.  J kills x z if and only if
S diag(w) R z = 0 (R: reactant exponents); this does not contain x.  For the free species it says (`Kin`, `step_lt`): if the z of the enzymes
of a step lie in [u, v], u < v, then |z(t,i+1) - z(t,i)| < v - u.  The z of a complex is the z of its enzyme plus a point between
the z of its two forms (`route_step`).  Conversely every z with this property comes from positive fluxes (`flux`).

x z lies in the range of S if and only if all conservation laws vanish on it.  There is one law per external enzyme and one per tier.

### 2.2 The rules

Let omega = W + 1 and let lo_t, hi_t be the least and the greatest z of the forms of tier t.

- (M) tier t is explained if lo_t <= 0 <= hi_t;
- (E) a tier t of one sign is explained by an explained enzyme e of the opposite sign with |z_e| >= the least |z| of the tier;
- (S) the law of an enzyme e of tier t is explained by an explained tier t if lo_t <= -omega z_e (z_e >= 0) or hi_t >= -omega z_e (z_e <= 0).

The law of a form that acts as an enzyme is the law of its tier.

### 2.3 Safe side (`safe_of`)

*If z = 0 is the only z with `Kin` for which every law is explained, the network is safe at loading 1/W.*

(a) `stable_of_kernel`: at fixed x shrink the net fluxes to 0.  At detailed balance -J X is positive semidefinite, so the sign is right there.
It can only change where J kills a nonzero vector of the range of S.  The loadings do not change along the way.

(b) `propagate`: if x z satisfies all laws and all loadings are <= 1/W, every law is explained.  Multiply every unexplained law by the sign y
of its tier or enzyme, every explained one by y = 0, and add.  The terms of the free species are y x z >= 0.  A free enzyme has
x_e >= W sum(its complexes), so it can give W y_e z_e >= 0 to each of its complexes, which then has the coefficient
(y_e + y_t)(s + z_e) + W y_e z_e with s between lo_t and hi_t.  This is > 0 unless both laws are explained (`packet_pos`): if only e is
unexplained it is y_e (s + omega z_e), and (S) fails; if only t is, it is y_t (s + z_e), and (E) fails; if both are, the signs agree, or it
equals W |z_e|.  The sum is 0, so there is no unexplained law.

### 2.4 Unsafe side (`unsafe_of`)

*If some z with `Kin` forces every law to 0 by the strict rules, some state with all loadings < 1/W has the wrong sign* (if the network is safe at
some smaller loading).  This is the dual of (b).  We need x > 0 with loadings < 1/W and all laws 0 on x z.  If there is none, a hyperplane
separates (`separate`): there is one number y per law with sum y x z < 0 for all these x.  Raising one free species, or one complex together with W
times its enzyme, gives one linear inequality for y each time, and the rules give y = 0 for one law after the other.  So e_r(J) = 0 at a
state with loadings < 1/W.  At fixed w, e_r(J) is affine in each 1/x_s; if it had the right sign on this open set of states, reflecting one
coordinate at a time would show that it is identically 0 (`exists_negative`), but it is not 0 at small loadings.

A wrong sign gives a positive real eigenvalue (`unstable_of_neg`): the characteristic polynomial divided by its trivial power has the
value (-1)^r e_r(J) < 0 at 0 and tends to infinity.

So the threshold is the supremum of the W for which a nonzero z passes the test (up to strict or weak inequalities).  What remains of each theorem is a question about real numbers.
On a path of tiers (`GenPath.lean`) these are the z of the external enzymes and lo_t, hi_t and a_t (the z of the top form) of each tier.

## 3. Theorems 5 and 7: walks in a forest (`Forest.lean`)

Let every law be explained and z != 0.
- A nonzero tier t with both signs has a driving form y != 0 that t does not explain by (S).  Otherwise all enzymes of t lie in
  [-hi/omega, -lo/omega], so t is less than n (hi - lo)/omega <= hi - lo wide.
- Any other nonzero tier is explained by a neighbour that is explained earlier (an external enzyme is explained by its only tier, so it does not help).

Go from each nonzero tier to that neighbour.  The walk never returns along the link it came from, and it never stops.  This is impossible in a
finite forest.  So z = 0.  The n-site cycle is the case of one tier; z_K = 1, z_P = -1 and forms from c to -c, W + 1 < c < n, give the unsafe side.

## 4. Theorem 24: two tiers (`TwoTiers.lean`, `TwoThresholds.lean`)

Let one shared enzyme have z = 1 and let y be the number of the other one, |y| <= 1 (sign and scale are free; z = 0 gives z = 0 everywhere).  Write a for
the top form of tier 0.  The enzyme with z = 1 must be explained, so some tier has lo <= -omega.

*Tier 0* (`tier0`).  If it has both signs, -lo_0 < n_0 and (omega - n_0) hi_0 < omega n_0.  If it is negative, -lo_0 < 1 + n_0.  So lo_1 <= -omega.

*Tier 1.*  If a < 0, tier 1 is less than n_1 (1 - a) wide, and omega < n_1 (n_0 + 2).  If a > 1, tier 1 starts at most a below 0, so omega < a + n_1 (a + p),
where p = max(0, -y) and omega p <= hi_0.  With the bound of tier 0 this is omega^2 < n_0 (n_1 + 2) omega + n_0 n_1 (`core24`).  In W = omega - 1
the two bounds are the forms of the paper.  If one of them holds, the same numbers give a z that forces all laws (`unsafe_two`).

## 5. Theorem 25

### 5.1 Two numbers alpha, beta (`SafeSide.lean`)

Consider z_K, z_P and those a_t (t < L = T - 1) that are explained by (S).  Let beta and -alpha be the largest and the smallest of them (and 0).
Then every tier has both signs, or is
- negative with -hi_t <= beta, or -hi_t <= a_{t-1}, or a_t >= -alpha;
- positive with lo_t <= alpha, or lo_t <= -a_{t-1}, or a_t <= beta;

some tier has both signs, some tier has lo <= -omega beta, some tier has hi >= omega alpha.  Replacing z by -z and dividing (`Raw.flip`, `Raw.norm`) we may
take beta = 1, alpha = p with 0 <= p <= 1, or alpha = beta = 0.  In the last case all widths are 0 and z = 0 follows from the first tier upwards.  It
remains to exclude beta = 1.

### 5.2 The envelope (`env`, `env_mixed`)

Let Pi_t, d_t, c_t be the sequences of Theorem 25 and D_t = (Pi_t + d_t) + c_t p, so that D_0 = 1 + p and
D_{t+1} = (n_t + 1) D_t + (-1)^t (1 - p).  By section 2 a tier is less than n_t (spread of its enzymes) wide.  By induction

    -lo_t + 1 < D_{t+1},      hi_t + p < D_{t+1}   (and < D_{t+1} - (1 - p) for even t),

and with D_{t+1} - 1 on the right for every t at or above a mixed tier.

### 5.3 The chain (`chain`, `chain'`)

Follow a large value downwards: |a_t| large forces the opposite extreme of tier t+1 below (1 + n_{t+1}) |a_t| + n_{t+1} (p or 1).  The chain
stops at a tier r that starts by itself, with a value < n_r D_r.  Solving the recursion gives: if some tier <= L-1 is mixed and a_{L-1} > 1, then
for some r <= L-1

    a_{L-1} < X_r + Y_r p,      hi_u < X_r + Y_r p for all u <= L-1,

where X_r, Y_r are the coefficients of the form Q_r (table in 5.5).  If no tier <= L-1 is mixed, the start may add its own
small value (p or 1), times the product of the n_j + 1 above r.

### 5.4 The forms exclude everything (`core`)

Each form of Theorem 25 is z^2 - (Y + A) z + (Y A - B X) (`FormsXY.lean`).  For omega > Y a nonnegative value contradicts

    omega p <= X + Y p   and   omega < A + B p                                       (`noSol`).

W >= W* gives a nonnegative value at omega for all forms (`forms_of_ge`).
- The tier with lo <= -omega is the last one, because omega >= 2 Pi_L - 1 while the envelope gives -lo_t < 2 Pi_L - 1 for t < L.
- *a_{L-1} > 1 and a mixed tier below L.*  Tier L gives omega < (n_L + 1) a_{L-1} + n_L p, and 5.3 gives the two inequalities for Q_r.
- *Otherwise* omega < n_L D_L.  For even L this is the second inequality for the last form.  For odd L it is the one for the main form,
  and the first one holds if the tier with hi >= omega p is at most L-2.  If it is L: omega (1 + p) < n_L D_L is impossible.
  If it is L-1 and a_{L-1} <= 1: tier L-1 has both signs and its width is < n_{L-1} D_{L-1}, impossible.  If it is L-1 and a_{L-1} > 1: use the second
  chain of 5.3; r = 1 gives exactly the extra form, the other r follow from Q_r or from the main form.

So the forms of the theorem are not only sharp; each of them is what one pattern of signs needs.

### 5.5 The unsafe side (`SharpChain.lean`, `Sharp.lean`)

**Amplification** (`EL.Sharp.chain_unsafe`).  Put z_K = 1, z_P = -p and let z run on a straight line along each tier.  The top form of
tier t can reach any amplitude below
     m_t = m_{t-1} + n_t (m_{t-1} + (p or 1)),
with alternating signs, where the first term is missing on the starting tier i.  So each tier multiplies by about n_t + 1.  The
laws are forced one after the other if  m_L > W + 1  and  m_{L-1} > (W + 1) p.
**The forms** (`elim`, `wrong_mid`, `wrong_odd`, `wrong_main`, `wrong_extra`).  m_{L-1} = X + Y p.  Eliminating p gives, with N = n_L,
N' = n_{L-1},

| start | beta | delta |
|---|---|---|
| tier i <= L-1 | Y + (N+1) X | X + Y |
| tier L, T odd | Y + N X | Y |
| tier L, T even (P bound to tier L-2; X, Y taken there) | Y + N(N'+1) X + N | Y + N X + N + N Y |
| the same, K also drives tier 1 | Y + N X | Y |

These are exactly the forms Q_i, Q_L and Q_{L+1} of Theorem 25.  So W* is attained: below the largest root the sign can be
wrong, and the four rows explain where the forms come from.


## 6. Theorems 20 and 23: the right sign and the wrong sign

All networks of Theorems 18 to 23 are paths with one shared enzyme (`shared` in `Statement.lean`): it acts on the tiers in a set S; the tiers in a set O have an own
enzyme; tier 0 may have one more.  What these theorems have in common is proved once, in `Shared.lean`.

Theorem 20 (`OnePSafe.lean`, `OneP.lean`): P has z = 1.  Theorem 23 (`AllKSafe.lean`, `AllK.lean`): K has z = 1.  This enzyme acts on all tiers 0, ..., L and must be
explained by a tier with lo <= -omega (`NT.rules`).  We follow the size of the top form from tier to tier.  N is the number of sites of the next tier,
-x a negative and y a positive top form.

| step | P on every tier | K on every tier, own phosphatases |
|---|---|---|
| negative to negative | 1 + N(x + 1) | 1 + N(x + 1) |
| negative to positive | x + N(x + 1) | x + N(x + 1) |
| positive to negative | y + N(y - 1) | y + N y |
| tier with both signs, from negative | N(x + 1) | N(x + 1) |
| tier with both signs, from positive | N(y - 1) | N y to negative, omega N y/(omega - N) to positive |

(`step20`, `AllK.step`.)  A form that is explained by the next tier lies in (-1, 1) (`small_a`, `small_e`), so the rule (S) can be forgotten.  At least one tier has
both signs.

Call a sign at tier t *right* if alternating signs from t on give a negative form on tier L.  Let M_t be the largest size of the right sign from which
alternation ends at omega; it is computed backwards from M_L = omega.  Claim: after the first tier with both signs, the right sign has size at most
M_t, and the wrong sign at most M_t up to a small correction, or it is below the bound that holds without a tier of both signs.  One step preserves this
(`invariant`); only the four cases right/wrong to right/wrong have to be looked at.  For Theorem 23, with Q_t = prod_{j > t} (n_j + 1), the wrong sign
is bounded by M_t (1 + 2/Q_t) if it is positive and by (M_t - 1)(1 + 1/Q_t) if it is negative.  On tier L the claim says -lo_L < omega.  So no z exists if the bounds at the
first tier with both signs hold, and these are the forms of the paper:
- Theorem 20: p_t - 1 <= R_t for every t (R = M - 1), where p_t is the largest value of the words P of the paper (`pv_word`), and for an even number of tiers
  the quadratic form Q_T for the kinase of tier 0;
- Theorem 23: the forms K_i, with the factor omega/(omega - n_i), hence quadratic, exactly for an even number of tiers and even i.

The order between the forms is never needed.  Conversely, if one bound fails, alternation from that tier gives sizes above omega; every step takes place with
strict inequalities (`Reach.step`), and the resulting z forces all laws (`cfg_span`, `unsafe_shared`).

Theorems 18 and 19 are the cases of two and three tiers of Theorem 20 (`Corollaries.lean`, `Theorem19`).

## 7. Theorem 22: K on two tiers a < b (`Shared.lean`, `TwoKSafe.lean`, `TwoK.lean`)

*7.1 Tiers outside a .. b can be removed* (`NT.drop_last`, `NT.drop_first`; n_t <= omega is all that is needed).  Take the last tier t > b.  If it has both signs and
explains its driving form, it explains all its enzymes, so it is 0 by the argument of section 3, and so is that form (`own_zero`).  Hence the last tier explains nothing
that is not explained without it.  The first tier t < a is either 0, or its top form is explained by the next tier; then this form behaves like an own
kinase of the next tier.  For z_K = 0 the same removal shows z = 0 (`NT.zero`).

*7.2 The span*, tiers 0, ..., L with K = 1 on tier 0 and tier L.  Measure a top form a_t by |a_t| Q_t, Q_t = prod_{j > t} (n_j + 1).  A tier of one sign changes the sign and
keeps this number at most.  A tier with both signs multiplies it by n/(n + 1) if the sign changes and by

    theta = omega n / ((omega - n)(n + 1))

if the sign stays (`mid'`; the factor omega/(omega - n) comes from its phosphatase).  Tier 0 starts with P = prod_j (n_j + 1), negative.  K must be explained by tier L, starting
from a tier with both signs (`Fwd`).  With one such tier i this is possible only if n_i P/(n_i + 1) > omega for an odd, or theta_i P > omega for an even number of tiers, that is
omega < n_i (prod_{j != i} (n_j + 1) + epsilon): the form K_i.  With several such tiers nothing is gained, because

    theta_i theta_j R <= omega for i != j,

where R = omega for an even and R = max(P, omega) for an odd number of tiers: two polynomial inequalities (`two`, `two'` in `dat`).  This replaces the ring of transfer matrices.

*7.3 The unsafe side.*  If omega < n_i (...) the same path gives values on the span (`reach_K`).  A tier outside with n_t > omega gives values on that tier alone
(`cfg_out`).  In both cases the values extend to all tiers: a new tier is constant, half the size and of opposite sign to the tier before it, or equal to the kinase of the tier
after it (`Cfg.down'`, `Cfg.up'`).

Theorem 21 is the case T = 2 (`Corollaries.lean`).

## 8. Relation to the paper

- Theorem 1, Lemma 2, Lemma 3 and the certificates of the modules are not used.
- Theorem 7: the Schur complements and the certificates of the single modules are replaced by section 3.
- Theorems 18 to 21, 23: the universal formulas, the hull lemma, the transfer matrices, the word comparisons (Theorems S1, S21, S23, S25, S37, S46 and their lemmas) are
  replaced by section 6.
- Theorem 22: Theorems S32, S33 and their lemmas are replaced by section 7.
- Theorem 24: Theorem S47 is replaced by section 4.
- Theorem 25: Theorem S151 with its lemmas and certificates, and Theorem S54, are replaced by section 5.
- The statements are the same.  In Theorem 5 the paper also has the case of a clamped kinase; its Lean proof is in the branch
  `lean-theorem25-short` (`EL.NSite.Theorem5_clamped`).

## 9. Not proved here

Theorems 1 and 12 to 14, Corollaries 6, 26 (the MAPK example) and 27, Propositions 4, 11 and 15 to 17, and the results of Online Resource 1 on other placements (for example Theorems S2, S3, S26,
S48 and Proposition S9).  The safe sides are statements about the sign of e_r(J), as in the paper; they do not say that the states are stable.
