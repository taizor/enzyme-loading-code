"""Exploration of the class that rises at L-2 (needed for the main last form of even T):
  prefix = single-variable letters on tiers 0..L-3 (level 1), tier L-2 = two-variable generator letter (level 1 -> 2),
  tier L-1 = single-variable generator letter at level 2, tier L = level-2 last generator.
Tails at cut L-3 are enumerated by name (rise, mid, last); prefixes (level-1 vectors after tiers 0..L-3) are enumerated.
 tight  n0,..,nL [eps]   tails with a negative value at W*(1-eps) (default 1e-5), and the class threshold / W*
 dec    n0,..,nL [fac]   decoupled criterion (C1)-(C3) at fac*W* with the exact U hull and the box of Lemma 93 (Pi_{L-2})
Usage: ksp_rise2.py tight|dec sizes [x]"""
import sys, collections
_a = sys.argv[:]; MODE = _a[1]; ns = [int(v) for v in _a[2].split(",")]; ARG = float(_a[3]) if len(_a) > 3 else None
sys.argv = ["x", "4", "1"]
import numpy as np, sympy as sp, pickle
import ksp_l1class as A, ksp_l12class as B
from ksp_rule import all_forms
T = len(ns); L = T - 1
LET = A.LET; GM = B.GM
def nm(vb, ch): return "+".join(v[0] for v in vb) + ":" + "/".join("".join(map(str, x)) for x in ch)
N22 = [nm(*LET["mid"][k][1]) for k in range(len(LET["mid"])) if len(LET["mid"][k][1][0]) == 1 and k in GM]
N12 = [nm(*LET["mid"][k][1]) for k in range(len(LET["mid"])) if len(LET["mid"][k][1][0]) == 2 and k in GM]
NL = [nm(*p) for p, _ in pickle.load(open("ksp_lastcone_2.pkl", "rb"))["gen"]]
def roots(ns):
    out = []
    for bb, d in all_forms([sp.Integer(v) for v in ns]):
        bb, d = float(bb), float(d); p, q = 2 - bb, 1 - 2 * bb + d; out.append((-p + (p * p - 4 * q) ** 0.5) / 2)
    return out
def tails(Wv):
    cols = np.zeros((len(B.GEN2F), 9))
    for k, ents in enumerate(B.GEN2F):
        for j, f in ents: cols[k, j] = f(ns[L], Wv)
    R, names = [], []
    for i, e12 in enumerate(B.MID12):
        M12 = A.mat(e12, ns[L - 2], Wv)
        for j, e22 in enumerate(B.MID22):
            M = M12 @ A.mat(e22, ns[L - 1], Wv)
            V = cols @ M.T
            for k in range(len(cols)):
                if np.abs(V[k]).max() > 0: R.append(V[k]); names.append((N12[i], N22[j], NL[k]))
    return np.array(R), names
FIRST = [A.lam(Lt, [A.TL.INIT], A.L1) for Lt, (vb, ch) in LET["first"] if len(vb) == 1]
MID = [A.lam(Lt, A.L1, A.L1) for Lt, (vb, ch) in LET["mid"] if len(vb) == 1]
def prefixes(Wv):
    V = np.array([A.mat(e, ns[0], Wv, 1, 9)[0] for e in FIRST])
    for t in range(1, L - 2):
        V = np.vstack([V @ A.mat(e, ns[t], Wv) for e in MID]); V = np.unique(V[np.abs(V).max(1) > 0], axis=0)
    return V
rts = roots(ns); Ws = max(rts); im = rts.index(Ws)
print(f"T = {T}, n = {ns}: W* = {Ws:.4f} attained by form {im} of {len(rts)}; forms: {[round(r, 3) for r in rts]}")
def minvals(Wv):
    R, names = tails(Wv); V = prefixes(Wv); val = R @ V.T; sc = np.abs(R) @ np.abs(V.T); sc[sc == 0] = 1
    return (val / sc).min(1), R, names, V
if MODE == "tight":
    eps = ARG or 1e-5
    mn, R, names, V = minvals(Ws * (1 - eps)); bad = np.nonzero(mn < -1e-12)[0]
    print(f"  {len(R)} nonzero tails, {len(V)} prefixes; negative at W*(1-{eps}): {len(bad)}")
    for k in bad[:20]: print("    ", names[k], f"{mn[k]:.2e}")
    lo, hi = 0.3 * Ws, 1.5 * Ws
    for _ in range(40):
        m = (lo + hi) / 2
        if minvals(m)[0].min() >= -1e-12: hi = m
        else: lo = m
    print(f"  threshold of the class rising at L-2: {hi:.5f} = {hi / Ws:.6f} W*; closest form: {min(range(len(rts)), key=lambda i: abs(rts[i] - hi))}")
else:
    fac = ARG or 1.0; Wv = fac * Ws; mn, R, names, V = minvals(Wv)
    Pi = int(np.prod([v + 1 for v in ns[:L - 2]]))
    Kv = V[np.abs(V[:, 3:6]).max(1) > 0]; Pv = V[np.abs(V[:, 6:9]).max(1) > 0]
    GAM = 1 / (Wv - 2 * Pi + 2); TH = (1 + (2 * Pi - 2) / (Wv - 2 * Pi + 2)) * np.exp(6 * Pi / Wv ** 2) - 1
    Kn = Kv[Kv[:, 3] != 0]
    inbox = bool(len(Kn) == 0 or ((Kn[:, 4] > 0).all() and (np.abs(Kn[:, 3]) <= GAM * Kn[:, 4] * 1.0000001).all() and (np.abs(Kn[:, 5]) <= TH * Kn[:, 4]).all()))
    Uy = np.unique(V[:, 1:3], axis=0)
    hU = (-(R[:, 1:3]) @ Uy.T).max(1)
    C1 = R[:, 0] - hU
    def kpart(sc, k1, k2): return (k1 >= -1e-12 * np.abs(k1).max()) & (k1 - TH * np.abs(k2) - np.abs(sc) / GAM * 0 >= 0) & (k1 * 1 - TH * np.abs(k2) - GAM * np.abs(sc) * 0 >= 0)
    # exact (C2)/(C3) against the box: min over |c| <= GAM D1, |D2| <= TH D1 of c s_c + s_K.D, per unit D1 (or c = 0, D = e1)
    C2 = R[:, 4] - GAM * np.abs(R[:, 3]) - TH * np.abs(R[:, 5]); C2 = np.minimum(C2, R[:, 4])
    C3 = R[:, 8] - GAM * np.abs(R[:, 6]) - TH * np.abs(R[:, 7]); C3 = np.minimum(C3, R[:, 8])
    sc = np.abs(R).max(1)
    ok1 = C1 >= -1e-12 * sc; ok2 = C2 >= -1e-12 * sc; ok3 = C3 >= -1e-12 * sc
    print(f"  W = {fac} W* = {Wv:.2f}; {len(R)} nonzero tails ({len(np.unique(R / sc[:, None], axis=0))} distinct up to scale), {len(V)} prefixes, Pi_(L-2) = {Pi}; K parts in box: {inbox}")
    print(f"  negative somewhere: {int((mn < -1e-12).sum())};  (C1) fails {int((~ok1).sum())}, (C2) fails {int((~ok2).sum())}, (C3) fails {int((~ok3).sum())}; criterion holds for {int((ok1 & ok2 & ok3).sum())}")
    fails = collections.Counter()
    for k in np.nonzero(~(ok1 & ok2 & ok3))[0]:
        fails[(names[k][0].split(":")[0], names[k][1].split(":")[0], names[k][2].split(":")[0], "C1" if not ok1[k] else "", "C2" if not ok2[k] else "", "C3" if not ok3[k] else "")] += 1
    for k, v in sorted(fails.items(), key=lambda kv: -kv[1]): print("    ", k, v)
