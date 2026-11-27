"""The 6 vertex values left by casc_T5_safe_flint.py: test against the 7 candidates plus K8 = (n4+1)*H6(n0..n3)
(H6 = 4-tier critical form n3[(n0+2)n1(n2+1)+2n2]-1), exactly (flint)."""
import pickle, sympy as sp, flint
import casc_T5_safe_flint as S
C, rest, cnt = pickle.load(open("casc_T5_PPPPP_rest_flint.pkl", "rb"))
n0, n1, n2, n3, n4 = S.N
K8 = sp.expand((n4 + 1) * (n3 * ((n0 + 2) * n1 * (n2 + 1) + 2 * n2) - 1))
KS = S.KS + [S.to_flint(K8, 0)]
for k in rest:
    g = sp.sympify(k, locals=S.loc); ok = []
    for j, K in enumerate(KS):
        p = S.to_flint(g, K + S.t)
        if all(c >= 0 for c in p.coeffs()): ok.append(j)
    root = sp.solve(g, S.Ws)
    print("settled by", ok, " | ", str(sp.factor(g))[:150])
print("K8 =", sp.factor(K8))
