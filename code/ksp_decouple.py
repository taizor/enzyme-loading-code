"""Decoupled criterion for the tails of the tail-rise class (all 4,752 = 144 x 33 tails, ksp_alltails.pkl).
A tail r = (s_f, s_U, s_c, s_K, s_p, s_P) is nonnegative against every single-variable prefix if
 (C1) s_f - h_{L-2}(-s_U) >= 0             (U part alone; exact support function of Lemma 77: here by enumeration)
 (C2) c s_c + s_K . D >= 0 on the K parts   (box: |c| <= GAM D_1, |D_2| <= TH D_1, D_1 > 0;  GAM = 2/W, TH = 2 Pi_{L-1}/W)
 (C3) the mirror condition on the P parts.
With a third argument the box of Lemma 93 is used: GAM = 1/(W - 2 Pi + 2), TH = (1 + (2 Pi - 2)/(W - 2 Pi + 2)) exp(6 Pi / W^2) - 1.
Also reports the U-part test: is (s_f, s_U) in the cone of the U parts of the canonical F3/F2 tails, their mirrors, e_f and
the vectors (h(u), -u) for u = +-e_j, +-u0, +-u0' and their mirrors and u = +-(1,1), +-(c,1), +-(1,c) (18 directions)?  (LP in three dimensions.)
With a fourth argument the exact values of h are replaced by the closed-form upper bounds hb (Lemma 82's claim, Lemma 94).
Reports: whether the box contains all K parts of the prefixes; the number of nonzero tails that satisfy (C1)-(C3);
for the others, whether r - lambda r_can satisfies (C1)-(C3) for a canonical tail of the families or its mirror (LP).
Usage: ksp_decouple.py n0,n1,...,nL [factor of W*]"""
import sys
ns = [int(x) for x in sys.argv[1].split(",")]; fac = float(sys.argv[2]) if len(sys.argv) > 2 else 1.0; T = len(ns); L = T - 1; PROV = len(sys.argv) > 3
_argv = sys.argv[:]; sys.argv = ["x", "4", "1"]
import pickle, numpy as np, sympy as sp, collections
import ksp_l1class as A
from scipy.optimize import linprog
from ksp_rule import all_forms
W_, b_, c_ = sp.symbols("W b c"); b, c = ns[L - 1], ns[L]; rts = []
for bb, d in all_forms([sp.Integer(v) for v in ns]):
    bb, d = float(bb), float(d); p, q = 2 - bb, 1 - 2 * bb + d; rts.append((-p + (p * p - 4 * q) ** 0.5) / 2)
Wv = fac * max(rts); tails = pickle.load(open("ksp_alltails.pkl", "rb"))
R = np.array(sp.lambdify((b_, c_, W_), [t[3] for t in tails], "numpy")(b, c, Wv), dtype=float)
FIRST = [A.lam(Lt, [A.TL.INIT], A.L1) for Lt, (vb, ch) in A.LET["first"] if len(vb) == 1]
MID = [A.lam(Lt, A.L1, A.L1) for Lt, (vb, ch) in A.LET["mid"] if len(vb) == 1]
V = np.array([A.mat(e, ns[0], Wv, 1, 9)[0] for e in FIRST])
for t in range(1, L - 1):
    V = np.vstack([V @ A.mat(e, ns[t], Wv) for e in MID]); V = np.unique(V[np.abs(V).max(1) > 0], axis=0)
Kv = V[np.abs(V[:, 3:6]).max(1) > 0]; Pi = int(np.prod([n + 1 for n in ns[:L - 1]])); GAM, TH = (2 / Wv, 2 * Pi / Wv) if not PROV else (1 / (Wv - 2 * Pi + 2), (1 + (2 * Pi - 2) / (Wv - 2 * Pi + 2)) * np.exp(6 * Pi / Wv ** 2) - 1)
inbox = bool((Kv[:, 4] > 0).all() and (np.abs(Kv[:, 3]) <= GAM * Kv[:, 4]).all() and (np.abs(Kv[:, 5]) <= TH * Kv[:, 4]).all())
S = np.zeros((9, 9))
for i, j in enumerate([0, 2, 1, 6, 8, 7, 3, 5, 4]): S[i, j] = 1
Ua = V[V[:, 0] == 1].copy(); Ua[:, 3:] = 0; Ua = np.unique(Ua, axis=0)
Kp = np.array([[0, 0, 0, s1 * GAM, 1, s2 * TH, 0, 0, 0] for s1 in (1, -1) for s2 in (1, -1)]); Bx = np.vstack([Ua / np.abs(Ua).max(), Kp, Kp @ S])
names = ["II", "Io", "IV"] if T % 2 else ["II", "Ie", "VI"]; can = []; cn = []
for nm in names:
    v = np.array(sp.lambdify((b_, c_, W_), pickle.load(open(f"ksp_tail_{nm}.pkl", "rb")), "numpy")(b, c, Wv), dtype=float); can += [v, S @ v]; cn += [nm, "S " + nm]
can = np.array(can); can = can / np.abs(can).max(1)[:, None]; CB = can @ Bx.T
res = collections.Counter(); need = collections.Counter(); val = R @ V.T; sc = np.abs(R) @ np.abs(V.T); sc[sc == 0] = 1; mn = (val / sc).min(1)
for k, r in enumerate(R):
    if np.abs(r).max() == 0: continue
    rr = r / np.abs(r).max(); rb = rr @ Bx.T; res["nonzero"] += 1
    if rb.min() >= -1e-12: res["criterion"] += 1; continue
    o = linprog(np.ones(6), A_ub=CB.T, b_ub=rb + 1e-11, bounds=[(0, None)] * 6, method="highs")
    kinds = "+".join(tails[k][2][0]) + " x " + "+".join(tails[k][2][1])
    if o.status == 0: res["with a canonical tail"] += 1; need[(kinds, tuple(cn[i] for i in np.nonzero(o.x > 1e-9)[0]))] += 1
    else: res["FAIL"] += 1; need[(kinds, "FAIL", f"min ratio {mn[k]:.1e}")] += 1
print(f"n = {ns}, W = {fac} W* = {Wv:.1f}, Pi = {Pi}, box {GAM * Wv:.3f}/W, {TH * Wv:.2f}/W: K parts inside the box: {inbox}; {dict(res)}; tails negative somewhere: {int((mn < -1e-9).sum())}")
for k, v in need.items(): print("    ", k, v)

# U-part test in three dimensions
Uy = Ua[:, 1:3]; hax = lambda u: float((Uy @ np.array(u)).max()); BND = len(_argv) > 4
def beta(x, z):
    v = (ns[0] + 1) * x + ns[0] * z
    for t in range(1, L - 1): v = (ns[t] + 1) * v + ns[t] * (x if t % 2 else z)
    return v
def hb(u):
    """upper bound for h_{L-2}(u) from closed forms: Lemma 82's claim in the quadrants u_1 u_2 <= 0, Lemma 94 otherwise"""
    p, q = u
    if p * q > 0:
        M, m = max(abs(p), abs(q)), min(abs(p), abs(q)); return (3 * M + ns[0] * (M - m)) * Pi / (ns[0] + 1) - 2 * M
    if (p > 0 or q < 0): x, z, sgn = p, -q, 1
    else: x, z, sgn = -p, q, -1
    if x < z: x, z, sgn = z, x, -sgn          # mirror
    big = sgn == (1 if (L - 2) % 2 == 0 else -1)
    return beta(x, z) - (0 if big else (x - z))
hh = hb if BND else hax; worst = 0.0
for u in ((1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1), (c, 1), (-c, -1), (1, c), (-1, -c)): worst = max(worst, hax(u) / hb(u) - 1)
gen = [[1, 0, 0]] + [[hh((-a, -b2)), a, b2] for a, b2 in ((1, 0), (-1, 0), (0, 1), (0, -1))]
x0 = (c + 1) * (Wv + 2) - 1; xp = c * (Wv + 2); zz = Wv + 1
for (p_, q_) in ((x0, -zz), (xp, -zz)):
    for u in ((p_, q_), (-p_, -q_), (q_, p_), (-q_, -p_)): gen.append([hh(u) / zz, -u[0] / zz, -u[1] / zz]); worst = max(worst, hax(u) / hb(u) - 1)
for u in ((1, 1), (-1, -1), (c, 1), (-c, -1), (1, c), (-1, -c)): gen.append([hh(u), -u[0], -u[1]])
G3 = np.array(gen); G3 = G3 / np.abs(G3).max(1)[:, None]; cnt = collections.Counter()
for k, r in enumerate(R):
    if np.abs(r).max() == 0: continue
    isF1 = tails[k][2] in ((("C0", "C1"), ("C0", "FC")), (("C0", "FC"), ("C0", "C1")))
    u = r[:3]
    if np.abs(u).max() == 0: cnt[("F1" if isF1 else "other", "zero U part")] += 1; continue
    o = linprog(np.zeros(len(G3)), A_eq=G3.T, b_eq=u / np.abs(u).max(), bounds=[(0, None)] * len(G3), method="highs")
    cnt[("F1" if isF1 else "other", "in cone" if o.status == 0 else "NOT in cone")] += 1
print(f"   U-part test ({'closed-form bounds' if BND else 'exact h'}; bounds valid: {worst <= 1e-12}):", dict(cnt))
