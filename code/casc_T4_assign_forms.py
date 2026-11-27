"""Closed forms of the critical thresholds for the three 4-tier assignments with P on the first and last tier
(PQRP, PPQP, PQPP), checked against the candidates of the exact safe test (casc_assign_safe.py)."""
import pickle, sympy as sp
n0, n1, n2, n3 = n = sp.symbols("n0:4"); W = sp.Symbol("W"); loc = {f"n{i}": n[i] for i in range(4)}
def rev(Kp, s, Z): return sp.expand((W - Kp) * (W - n[s] + 1) - Z)
FORMS = {
 "PQRP": dict(K=[n3 * ((n0 + 1) * (n1 + 1) * (n2 + 1) + 1) - 1],
              Q=[rev((n3 + 1) * (n[s] * sp.prod([n[j] + 1 for j in (0, 1, 2) if j != s]) - 1), s,
                     n[s]**2 * (n3 + 1) * sp.prod([n[j] + 1 for j in (0, 1, 2) if j != s])) for s in (0, 1, 2)]),
 "PPQP": dict(K=[(n3 + 1) * (n1 * (n0 + 2) * (n2 + 1) - 1), n3 * ((n0 + 2) * (n1 + 1) * (n2 + 1) - n2) - 1],
              Q=[rev((n3 + 1) * ((n0 - 1) * (n1 + 1) * (n2 + 1) + n2), 0, n0**2 * (n1 + 1) * (n2 + 1) * (n3 + 1)),
                 rev((n3 + 1) * (n2 * ((n0 + 2) * (n1 + 1) - 1) - 1), 2, n2**2 * (n3 + 1) * ((n0 + 2) * (n1 + 1) - 1))]),
 "PQPP": dict(K=[n3 * ((n0 + 1) * (n1 + 1) * (n2 + 1) - n2 + 1) - 1, (n3 + 1) * (n2 * ((n0 + 1) * (n1 + 1) - 1) - 1)],
              Q=[rev((n3 + 1) * (n0 * (n1 + 1) * (n2 + 1) + n2 - 1), 0, n0**2 * (n1 + 1) * (n2 + 1) * (n3 + 1)),
                 rev((n3 + 1) * (n1 * (n0 + 1) * (n2 + 1) + n2 - 1), 1, n1**2 * (n0 + 1) * (n2 + 1) * (n3 + 1))])}
for a, fm in FORMS.items():
    R = pickle.load(open(f"casc_T4_{a}_assignsafe.pkl", "rb"))
    cl = {sp.expand(sp.sympify(s, locals=loc)) for s in R["LIN"]}; cq = {sp.expand(W**2 - sp.sympify(b, locals=loc) * W - sp.sympify(c, locals=loc)) for b, c in R["QUAD"]}
    ml = {sp.expand(K) for K in fm["K"]}; mq = set(fm["Q"])
    print(a, "linear forms match:", ml == cl, " quadratics match:", mq == cq)
