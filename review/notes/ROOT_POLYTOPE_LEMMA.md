# Root polytope lemma (C1, v2.7)

**Setting.** One step of a network of the General Kernel Reduction Lemma, with m >= 2 routes (kinase routes K and
phosphatase routes P). Put q_R = v_R for a kinase route and q_R = -v_R for a phosphatase route (v_R = J_R / D).

**Lemma.** The realizable set of q is the relative interior of
P_m = {q in R^m : sum_R q_R = 0, sum_R |q_R| <= 2} = conv{e_i - e_j : i != j},
the root polytope of type A_{m-1}. Its vertices are exactly the m(m - 1) roots e_i - e_j. With the alphas, the realizable
set of a network is the product over steps of relint P_m and (0, 1)^routes. For a pattern of flux signs (q_R >= 0 or
<= 0 prescribed for some routes) the closure of the realizable part is conv({0} and the allowed roots e_i - e_j: q_i > 0
and q_j < 0 permitted); 0 is a vertex of it when every route of the step is sign-restricted.

**Proof.** In the General Lemma the realizable set of a step is {sum_K v_K = sum_P v_P,
sum_K max(-v_K, 0) + sum_P max(v_P, 0) < 1}. In q, sum q = 0 and the second sum is sum_R max(-q_R, 0) = (1/2) sum |q_R|,
since the positive and negative parts of q have the same total. Hence the open condition is sum |q| < 2, and the
closure is P_m. *Hull.* Each root lies in P_m. Conversely, for q in P_m let q+ and q- be its positive and negative parts,
s = sum q+ = sum q- <= 1, and pi_ij = q+_i q-_j / s (a transport plan with marginals q+ and q-). Then
q = sum_ij pi_ij (e_i - e_j), with pi >= 0 and sum pi = s; adding (1 - s) times 0 = (1/2)(e_1 - e_2) + (1/2)(e_2 - e_1)
writes q as a convex combination of roots. *Vertices.* The functional q_i - q_j is <= |q_i| + |q_j| <= 2 on P_m, with
equality only at q = e_i - e_j; so every root is an exposed point, and there are no other vertices. *Signs.* With sign
conditions the transport plan uses only pairs (i, j) with q_i > 0 and q_j < 0, so the restricted closure is the hull of
0 and the allowed roots; if every route is restricted, 0 is the minimum of the linear functional sum_R s_R q_R
(s_R the prescribed sign), attained only at 0, so 0 is a vertex. *Necessity and sufficiency of the vertex test.* A
coefficient that is affine in each step's q (multi-affine over steps, General Lemma item 4) and in each alpha is >= 0 on
the realizable set iff it is >= 0 at all products of vertices: the realizable set is dense in the closed product, the
coefficient is continuous, and a function affine in each factor attains its minimum over a product of polytopes at a
product of vertices. QED

**Examples.** One kinase and one phosphatase: q = (v, -v), P_2 = segment, vertices v = +-1. Two kinases and one
phosphatase: q = (v_a, v_b, -(v_a + v_b)), P_3 = the hexagon |v_a|, |v_b|, |v_a + v_b| <= 1. With forward flux only on a
single-kinase step: q = (v, -v), v in [0, 1]: vertices 0 and e_1 - e_2 (the boxes of Proposition 16).

**Scope.** The lemma describes the flux coordinates; it does not prove the safety of any network. It applies to the
setting of the General Lemma (all reversible rate constants; no extra thermodynamic constraint).

**Checked exactly** (verify_phaseC.py, section POLY): the vertex sets of P_m for m = 2..5 by exact enumeration of basic
solutions (2, 6, 12, 20 roots), the sign-restricted polytopes for m = 2..4 and all 114 sign patterns (vertices among the
claimed generators, generators inside), and the transport decomposition on sample points.
