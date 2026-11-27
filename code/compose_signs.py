"""Sign bookkeeping for the 3-tier composition: at states with every enzyme loading <= 1, each module factor and
each of the 4 product terms of det G3 must have one fixed sign (= that of det G3, the stable orientation)."""
import numpy as np
exec(open("compose_check.py").read().split("rng = np.random.default_rng(0)")[0])
ENZ = {"E1": ["E1:KKK"], "E2": ["E2:KKKp"], "KKKp": ["KKKp:KK", "KKKp:KKp"], "P2": ["P2:KKpp", "P2:KKp"],
       "KKpp": ["KKpp:K", "KKpp:Kp"], "P3": ["P3:Kpp", "P3:Kp"]}
rng = np.random.default_rng(5); k = crn.ker.shape[1]
fac_signs = {}; term_signs = set(); stab = set()
for trial in range(3000):
    J = crn.ker @ (rng.normal(0, 1, k) * np.exp(rng.normal(0, 1.5, k)))
    a = np.abs(J) * (1 + np.exp(rng.normal(0, 2, crn.R))) if rng.random() < .5 else np.abs(J) + np.exp(rng.normal(0, 2, crn.R))
    f, b = (a + J) / 2, (a - J) / 2
    x = np.exp(rng.normal(0, 2, n))
    for E, cs in ENZ.items():               # loading <= 1: free >= sum of complexes
        x[ix[E]] = sum(x[ix[c]] for c in cs) * (1 + np.exp(rng.normal(-1, 2)))
    M = jac(f, b, x)
    d3 = np.linalg.det(G_block(M, [1, 2, 3], {})[0])
    lin = lambda F: (F(0.0), F(1.0) - F(0.0))
    D3 = (np.linalg.det(G_block(M, [3], {})[0]), np.linalg.det(G_stand(M, 3, {})))
    D2c = lin(lambda t: np.linalg.det(G_block(M, [2], {"KK": ("KKpp", t)})[0]))
    D2s = lin(lambda t: np.linalg.det(G_stand(M, 2, {"KK": ("KKpp", t)})))
    D1 = lin(lambda t: np.linalg.det(G_block(M, [1], {"KKK": ("KKKp", t)})[0]))
    facs = {"D3c": D3[0], "D3s": D3[1], "D2c,o0": D2c[0], "D2c,o1": D2c[1], "D2s,o0": D2s[0], "D2s,o1": D2s[1],
            "D1,o0": D1[0], "D1,o1": D1[1]}
    for kf, v in facs.items(): fac_signs.setdefault(kf, set()).add(int(np.sign(v)))
    terms = [D3[o] * (D2c[o] * D1[0] + 0) for o in (0, 1)] + [D3[o] * D2s[o] * D1[1] for o in (0, 1)]
    terms = [D3[0] * D2c[0] * D1[0], D3[0] * D2s[0] * D1[1], D3[1] * D2c[1] * D1[0], D3[1] * D2s[1] * D1[1]]
    assert abs(sum(terms) - d3) < 1e-8 * sum(abs(t) for t in terms)
    term_signs.add(tuple(int(np.sign(t)) for t in terms) + (int(np.sign(d3)),))
    stab.add(int(np.sign(d3) * np.sign(er(f, b, x)) * (-1) ** r))
print("module factor signs over 3000 loading<=1 states:", fac_signs)
print("(term1..term4, det G3) sign tuples:", term_signs)
print("det G3 vs stable orientation:", stab)
