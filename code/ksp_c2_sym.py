"""Symbolic check of (C2)/(C3) with the box of Lemma 93, for all tails (ksp_alltails.pkl).
Box: K part = positive multiple of e_K1, or |c| = 1, D_1 >= W - 2 Pi + 2, |D_2| <= theta D_1.  With kappa = b(c+2) and
Pi <= (W+1)/kappa (from Q_{L-1} >= 0), W >= 4 kappa - 1:
   theta <= (2W + 10 - 2 kappa)/Dn,   1/(W - 2 Pi + 2) <= kappa/Dn,   Dn = (kappa - 2) W + 2 kappa - 2 > 0
(using exp(t) <= 1 + 1.107 t for t = 6 Pi/W^2 <= 0.2).  So (C2) follows from s_K1 >= 0 and the four inequalities
   s_K1 Dn -+ (2W + 10 - 2 kappa) s_K2 -+ kappa s_c >= 0,
each certified by the coefficient test (b = 1+B, c = 1+C, W = 4b(c+2) - 1 + w).  (C3) is the mirror: (s_p, s_P2, s_P1).
Usage: ksp_c2_sym.py"""
import pickle, collections, sympy as sp
from ksp_uhull_sym import sgn
import ksp_uhull as H
W, b, c = H.W_, H.b_, H.c_; kap = b * (c + 2); Dn = (kap - 2) * W + 2 * kap - 2; TH = 2 * W + 10 - 2 * kap
if __name__ == "__main__":
    tails = pickle.load(open("ksp_alltails.pkl", "rb")); parts = {}
    for rn, ln, k, r in tails:
        for key in ((r[3], r[4], r[5]), (r[6], r[8], r[7])):
            if any(e != 0 for e in key): parts.setdefault(key, []).append((rn, ln, k in H.F1))
    print(len(parts), "distinct nonzero K/P parts", flush=True); res = collections.Counter(); bad = []
    assert sgn(Dn) == 1 and sgn(TH) == 1
    for n, (key, who) in enumerate(parts.items()):
        sc, k1, k2 = key; ok = sgn(k1) in (0, 1)
        if ok:
            for s2 in (1, -1):
                for s3 in (1, -1):
                    if (k2 == 0 and s2 == -1) or (sc == 0 and s3 == -1): continue
                    if sgn(k1 * Dn - s2 * TH * k2 - s3 * kap * sc) not in (0, 1): ok = False
        res[ok] += 1
        if not ok: bad.append((key, who))
        if (n + 1) % 200 == 0: print(n + 1, dict(res), flush=True)
    print("certified:", res[True], " not certified:", res[False])
    pickle.dump(bad, open("ksp_c2_bad.pkl", "wb"))
    for key, who in bad[:12]: print("  ", [sp.factor(e) for e in key], "| F1" if all(w[2] for w in who) else "| not only F1", who[0][:2], len(who))
