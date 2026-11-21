"""The last open tail with the kinds of the first family:  r = (L-1: C0+C1:01/10/00, L: C0+FC:01/10), and its mirror
(C0+FC:00/10/01 | C0+C1:00/10).  Its U row s_U = (u_1, u_2) has u_1 = -(b-1)(W + bc - b + 1) <= 0 and
u_2 = (c-1) W - (b-1)(b+2) c + (b-1)(b+1), whose sign changes on the domain, so no single pair of hull generators works.
Instead (C1) is proved from a crude but uniform bound for the support function:
   h_{L-2}(u) <= X max(|u_1|, |u_2|) + Z min(|u_1|, |u_2|) <= X (|u_1| + |u_2|)      for every u,
 where beta_{L-2} = X x + Z z:  for u_1 u_2 <= 0 this is the claim of Lemma 82 (extended to x >= z >= 0, Lemma 94(b)),
 with the exchange symmetry of H when |u_2| > |u_1|;  for u_1 u_2 >= 0 it is the bound h(+-(M, m)) <= X M of the proof of
 Proposition 96;  and Z <= X because X + Z = 2 Pi - 1 and X >= Pi + 1.
 Q_{L-1}(W) >= 0 gives X <= X1 = z (z - b)/(b x).  So (C1) follows from  s_f b x >= z (z - b)(-u_1 +- u_2)  (both signs).
 (C2)/(C3): the four inequalities of Proposition 98 for the K and P rows of r itself (ksp_f1_sym.kp_ok).
All by the coefficient test, on the domain of Proposition 97 (W >= 4b(c+2) - 1) and, for (C1), also on W + 1 >= b(5c + 8).
Usage: ksp_lastpair.py"""
import pickle, sympy as sp
import ksp_uhull as H
from ksp_uhull_sym import sgn as sgn4
from ksp_f1_sym import kp_ok
import ksp_iip_E as E5
W, b, c = H.W_, H.b_, H.c_; z = W + 1; x = (c + 1) * (W + 2) - 1; perm = [0, 2, 1, 6, 8, 7, 3, 5, 4]
for rn, ln, k, r in pickle.load(open("ksp_alltails.pkl", "rb")):
    if rn == "C0+C1:01/10/00" and ln == "C0+FC:01/10": R = [sp.expand(e) for e in r]
    if rn == "C0+FC:00/10/01" and ln == "C0+C1:00/10": Rm = [sp.expand(e) for e in r]
assert all(sp.expand(Rm[i] - R[p]) == 0 for i, p in enumerate(perm)), "the second tail is the mirror of the first"
sf, u1, u2 = R[0], R[1], R[2]
assert sp.expand(u1 + (b - 1) * (W + b * c - b + 1)) == 0
print("u_1 <= 0:", sgn4(-u1) in (0, 1), "; sign of u_2 on the domain:", sgn4(u2))
for dom, sg in (("W >= 4b(c+2) - 1", sgn4), ("W + 1 >= b(5c+8)", E5.sgn)):
    ok = all(sg(sf * b * x - z * (z - b) * (-u1 + s * u2)) in (0, 1) for s in (1, -1))
    print(f"(C1) via h <= X |u|_1, X <= z(z-b)/(bx), domain {dom}: {'pass' if ok else 'FAIL'}")
print("(C2) K row (Proposition 98 inequalities):", "pass" if kp_ok(R[3], R[4], R[5]) else "FAIL")
print("(C3) P row (Proposition 98 inequalities):", "pass" if kp_ok(R[6], R[8], R[7]) else "FAIL")
_argv = __import__("sys").argv[:]
if len(_argv) > 1:
    # numerical check: h_t(u) <= X_t max|u| + Z_t min|u| for random directions u, and (C1) for r with the exact h_{L-2}
    import sys, random, numpy as np
    from ksp_iip_E_checks import betacoef, roots
    import ksp_l1class as A
    f = sp.lambdify((b, c, W), R, "math"); random.seed(3); bad = [0, 0]; nb = 0; slack = np.inf
    for _ in range(int(_argv[1])):
        T = random.randint(4, 9); L = T - 1; ns = [random.choice([1, 1, 2, 3, 5, 9]) for _ in range(T)]
        for t in range(L - 1):
            U = np.array([[random.uniform(-1, 1), random.uniform(-1, 1)] for _ in range(50)]); hp, _ = A.h_pair(t, ns, U); X, Z = betacoef(ns, t)
            bd = X * np.abs(U).max(1) + Z * np.abs(U).min(1); bad[0] += int((hp > bd * (1 + 1e-12)).sum()); nb += len(U)
        Wst = max(roots(ns))
        for Wv in (Wst, 1.5 * Wst, 20 * Wst):
            v = f(ns[L - 1], ns[L], Wv); hm, _ = A.h_pair(L - 2, ns, -np.array([[v[1], v[2]]])); s = (v[0] - hm[0]) / v[0]
            slack = min(slack, s); bad[1] += s < -1e-12
    print(f"h bound: {nb} directions, violations {bad[0]};  (C1) for r with exact h at W >= W*: violations {bad[1]}, min relative slack {slack:.4f}")
