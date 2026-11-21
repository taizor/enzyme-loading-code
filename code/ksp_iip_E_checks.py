"""Numerical checks for ksp_iip_E.py (the entering letters of II').
 (a) X + Z = 2 Pi - 1, X >= Pi + 1 (coefficients of beta_{L-2}), and W* + 1 >= b(5c + 8)            [exact integers]
 (b) symmetry of h_t under the exchange of the U coordinates, and h_t(q, -z'') <= X_t z'' + Z_t q  (claim of Lemma 82)
 (c) random carrier words + an entering letter (middle tier FC / C1, or a first letter), against II':
     exact value >= the lower bound used in the proof, s_f - (X A + Z B) + E_row - |s_row| (P row: remedy 2;
     K row: Theorem 100's bound), with the TRUE X, Z, Pi of the size, and exact value >= 0 at W >= W*.
Usage: ksp_iip_E_checks.py nsizes"""
import sys, random, pickle, numpy as np, sympy as sp
_argv = sys.argv[:]; sys.argv = ["x", "4", "1"]
import ksp_l1class as A
from ksp_rule import all_forms
Wb, bb, cb = sp.symbols("W b c")
for rn, ln, k, r in pickle.load(open("ksp_alltails.pkl", "rb")):
    if rn == "C0+C1:10/01/00" and ln == "C0+FC:10/01": IIp = r
RT = sp.lambdify((bb, cb, Wb), IIp, "math"); perm = [0, 2, 1, 6, 8, 7, 3, 5, 4]
def roots(ns):
    out = []
    for B_, d in all_forms([sp.Integer(v) for v in ns]):
        B_, d = float(B_), float(d); p, q = 2 - B_, 1 - 2 * B_ + d; out.append((-p + (p * p - 4 * q) ** 0.5) / 2)
    return out
def betacoef(ns, t):
    X, Z = ns[0] + 1, ns[0]
    for j in range(1, t + 1): X, Z = (ns[j] + 1) * X + ns[j] * (j % 2), (ns[j] + 1) * Z + ns[j] * (1 - j % 2)
    return X, Z
if __name__ == "__main__":
    NS = int(_argv[1])
    random.seed(17); bad = {"a": 0, "b": 0, "c_bound": 0, "c_neg": 0}; cnt = {"b": 0, "c": 0}; worst_gap = np.inf
    for it in range(NS):
        T = random.randint(4, 9); L = T - 1; ns = [random.choice([1, 1, 2, 3, 5, 9]) for _ in range(T)]
        b, c = ns[L - 1], ns[L]; Pi = int(np.prod([v + 1 for v in ns[:L - 1]])); X, Z = betacoef(ns, L - 2)
        Wst = max(roots(ns))
        if X + Z != 2 * Pi - 1 or X < Pi + 1 or Wst + 1 < b * (5 * c + 8) - 1e-9: bad["a"] += 1
        for Wv in (Wst, Wst * 1.3, Wst * 7):
            z = Wv + 1; x = (c + 1) * (Wv + 2) - 1; e = b * (c + 1); zpp = z - e; q = b * c + b + 2 * c + 1
            # (b)
            for t in range(0, L - 1):
                U = np.array([[q, -zpp], [-zpp, q], [3.0, -1.0], [-1.0, 3.0]])
                hp, hm = A.h_pair(t, ns, U); Xt, Zt = betacoef(ns, t); cnt["b"] += 1
                if abs(hp[0] - hp[1]) > 1e-9 * abs(hp[0]) or abs(hm[0] - hm[1]) > 1e-9 * abs(hm[0]) or abs(hp[2] - hp[3]) > 1e-9 * abs(hp[2]): bad["b"] += 1
                if hp[0] > Xt * zpp + Zt * q + 1e-9 * abs(hp[0]): bad["b"] += 1
            # (c)
            Sr = np.array([RT(b, c, Wv)[p] for p in perm]); sf, Aq, Bq = Sr[0], -Sr[1], Sr[2]
            Ubound = sf - (X * Aq + Z * Bq)
            m = 2 * Pi - 2
            EK = Sr[4] * (Wv - m - 1) - abs(Sr[5]) * (m + 1)
            EP = Wv * Sr[8] - (Wv + b + 1) * (X * zpp + Z * q) - (abs(Sr[7]) + abs(Sr[8]))
            lbK = Ubound + EK - abs(Sr[3]); lbP = Ubound + EP - abs(Sr[6])
            for rep in range(30):
                s = random.randint(0, L - 2)                 # tier of the entering letter (0 = first letter)
                R = Sr.copy()
                for t in range(L - 2, s, -1): R = A.mat(random.choice(A.MID["C0"]), ns[t], Wv) @ R
                if s == 0:
                    for kind in ("C0", "FC"):
                        for E in A.FIRST[kind]:
                            v = A.mat(E, ns[0], Wv, 1, 9)[0]; val = float(R @ v); lb = lbK if kind == "C0" else lbP; cnt["c"] += 1
                            worst_gap = min(worst_gap, (val - lb) / max(abs(val), 1))
                            if val < lb - 1e-7 * max(abs(val), abs(lb), 1): bad["c_bound"] += 1
                            if Wv >= Wst and val < -1e-7 * abs(R).sum(): bad["c_neg"] += 1
                else:
                    for kind in ("C1", "FC"):
                        for E in A.MID[kind]:
                            Am = A.mat(E, ns[s], Wv)[:3] @ R; a0, a = Am[0], Am[1:3]
                            hm, _ = A.h_pair(s - 1, ns, -a.reshape(1, 2)); val = a0 - hm[0]; lb = lbK if kind == "C1" else lbP; cnt["c"] += 1
                            worst_gap = min(worst_gap, (val - lb) / max(abs(val), 1))
                            if val < lb - 1e-7 * max(abs(val), abs(lb), 1): bad["c_bound"] += 1
                            if val < -1e-7 * max(abs(a0), 1): bad["c_neg"] += 1
    print(f"{NS} sizes: (a) violations {bad['a']}; (b) {cnt['b']} checks, violations {bad['b']}; (c) {cnt['c']} entering values: "
          f"below the proof's bound {bad['c_bound']}, negative {bad['c_neg']}; min relative slack {worst_gap:.3e}")
