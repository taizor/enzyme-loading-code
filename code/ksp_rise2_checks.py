"""Numerical checks of the ingredients of the proof for the class rising at L-2 (exact integers where possible):
 (a) the symbolic tails (ksp_alltails2.pkl) agree with the tails computed numerically from the letter matrices (ksp_rise2.py)
     at random sizes and W: every numeric nonzero tail is a positive multiple of a symbolic one and conversely;
 (b) region facts at the cut L-3: X' + Z' = 2 Pi' - 1; X' >= Z' + 1, Z' >= 1 (even T); X' >= Z' + 3, Z' >= 2 (odd T);
     Pi' <= z/(kappa(a+1)) and z >= z0 for every form-implied lower bound of ksp_uvert3_sym.domains, at W >= W*;
 (c) the box of Lemma 93 at the cut L-3 (Pi' in place of Pi) contains the K parts of all prefixes on tiers 0..L-3.
Usage: ksp_rise2_checks.py nsizes"""
import sys, random, math, numpy as np
_a = sys.argv[:]; sys.argv = ["x", "4", "1"]
import sympy as sp
import ksp_l1class as A, ksp_l12class as B, ksp_fl as F
from ksp_rule import all_forms
import ksp_uvert3_sym as M
def roots(ns):
    out = []
    for bb, d in all_forms([sp.Integer(v) for v in ns]):
        bb, d = float(bb), float(d); p, q = 2 - bb, 1 - 2 * bb + d; out.append((-p + (p * p - 4 * q) ** 0.5) / 2)
    return out
if __name__ == "__main__":
    NS = int(_a[1]); random.seed(8); tails = F.load(); bad = {"a": 0, "b": 0, "c": 0}; cnt = {"a": 0, "b": 0, "c": 0}
    for it in range(NS):
        T = random.randint(4, 8); L = T - 1; ns = [random.choice([1, 1, 2, 3, 5, 9]) for _ in range(T)]
        aa, bb, cc = ns[L - 2], ns[L - 1], ns[L]; Ws = max(roots(ns)); Wi = int(Ws) + 1
        # (a) at an integer W, compare normalised numeric and symbolic tails (exact integers)
        if it < 8:
            ns_a = [random.choice([1, 2, 3]) for _ in range(4)]; aa, bb, cc = ns_a[1], ns_a[2], ns_a[3]
            Wv = random.choice([7, 19, 60, 150])
            sym = set()
            for nm, kd, r in tails:
                v = [int(p(aa, bb, cc, Wv)) if not p.is_zero() else 0 for p in r]
                g = 0
                for x in v: g = math.gcd(g, abs(x))
                if g: sym.add(tuple(x // g for x in v))
            num = set()
            cols = np.zeros((len(B.GEN2F), 9))
            for k, ents in enumerate(B.GEN2F):
                for j, f in ents: cols[k, j] = f(cc, float(Wv))
            for e12 in B.MID12:
                for e22 in B.MID22:
                    V = cols @ (A.mat(e12, aa, float(Wv)) @ A.mat(e22, bb, float(Wv))).T
                    for row in V:
                        iv = [int(round(x)) for x in row]
                        g = 0
                        for x in iv: g = math.gcd(g, abs(x))
                        if g: num.add(tuple(x // g for x in iv))
            cnt["a"] += 1; bad["a"] += (num != sym)
            aa, bb, cc = ns[L - 2], ns[L - 1], ns[L]
        # (b)
        Xp, Zp = ns[0] + 1, ns[0]
        for t in range(1, L - 2): Xp, Zp = (ns[t] + 1) * Xp + (ns[t] if t % 2 else 0), (ns[t] + 1) * Zp + (0 if t % 2 else ns[t])
        Pi = math.prod(v + 1 for v in ns[:L - 2]); z = Wi + 1; even = T % 2 == 0; g_, zm = M.REG[even]
        ok = Xp + Zp == 2 * Pi - 1 and Xp >= Zp + g_ and Zp >= zm and Pi * bb * (cc + 2) * (aa + 1) <= z
        ok &= all(z >= int(z0(aa, bb, cc, 0)) for z0 in M.domains(even).values())
        cnt["b"] += 1; bad["b"] += not ok
        # (c) K parts of the prefixes on tiers 0..L-3 in the box (Pi' = Pi)
        FIRST = [A.lam(Lt, [A.TL.INIT], A.L1) for Lt, (vb, ch) in A.LET["first"] if len(vb) == 1]
        MID = [A.lam(Lt, A.L1, A.L1) for Lt, (vb, ch) in A.LET["mid"] if len(vb) == 1]
        if T <= 7:
            Wv = float(Wi); V = np.array([A.mat(e, ns[0], Wv, 1, 9)[0] for e in FIRST])
            for t in range(1, L - 2):
                V = np.vstack([V @ A.mat(e, ns[t], Wv) for e in MID]); V = np.unique(V[np.abs(V).max(1) > 0], axis=0)
            K = V[V[:, 3] != 0]; GAM = 1 / (Wv - 2 * Pi + 2); TH = (1 + (2 * Pi - 2) / (Wv - 2 * Pi + 2)) * np.exp(6 * Pi / Wv ** 2) - 1
            okc = len(K) == 0 or bool((K[:, 4] > 0).all() and (np.abs(K[:, 3]) <= GAM * K[:, 4] * (1 + 1e-12)).all() and (np.abs(K[:, 5]) <= TH * K[:, 4] * (1 + 1e-12)).all())
            K0 = V[(V[:, 3] == 0) & (np.abs(V[:, 4:6]).max(1) > 0)]
            okc &= len(K0) == 0 or bool((K0[:, 4] > 0).all() and (K0[:, 5] == 0).all())
            cnt["c"] += 1; bad["c"] += not okc
    print(f"(a) tails symbolic vs numeric: {cnt['a']} sizes, mismatches {bad['a']};  (b) region facts: {cnt['b']} sizes, "
          f"violations {bad['b']};  (c) K box at the cut L-3: {cnt['c']} sizes, violations {bad['c']}")
