"""Tail-rise class: left = single-variable letters on tiers 0..L-2 (brute force, with names), tail = (two-variable letter
on L-1) x (level-2 last generator).  Lists the tails and left words that are negative at W*(1 - 1e-5), and counts the
tails that are negative at 0.9 W* and 0.5 W*.  Usage: ksp_tighttails.py n0,n1,...,nL"""
import sys, pickle, itertools, collections, numpy as np
ns = [int(x) for x in sys.argv[1].split(",")]; T = len(ns); L = T - 1
import ksp_mitm as M
A, B = M.A, M.B; LET = A.LET
def nm(vb, ch): return "+".join(v[0] for v in vb) + ":" + "/".join("".join(map(str, c)) for c in ch)
FIRST = [(nm(vb, ch), A.lam(Lt, [M.TL.INIT], A.L1)) for Lt, (vb, ch) in LET["first"] if len(vb) == 1]
MID = [(nm(vb, ch), A.lam(Lt, A.L1, A.L1)) for Lt, (vb, ch) in LET["mid"] if len(vb) == 1]
RISE = [(nm(vb, ch), A.lam(Lt, A.L1, B.L2)) for k, (Lt, (vb, ch)) in enumerate(LET["mid"]) if len(vb) == 2 and k in B.GM]
G2 = pickle.load(open("ksp_lastcone_2.pkl", "rb"))["gen"]; LASTN = [nm(*p) for p, _ in G2]
def run(Wv):
    V = [(n0, A.mat(e, ns[0], Wv, 1, 9)[0]) for n0, e in FIRST]; V = [(w, v) for w, v in V if np.abs(v).max() > 0]
    for t in range(1, L - 1):
        Ms = [(n1, A.mat(e, ns[t], Wv)) for n1, e in MID]
        V = [(w + " | " + n1, v @ Mx) for w, v in V for n1, Mx in Ms]; V = [(w, v) for w, v in V if np.abs(v).max() > 0]
    Vm = np.array([v for _, v in V]); Va = np.abs(Vm)
    c2 = np.zeros((len(B.GEN2F), 9))
    for k, ents in enumerate(B.GEN2F):
        for j, f in ents: c2[k, j] = f(ns[L], Wv)
    out = []
    for rn, e in RISE:
        Rm = (A.mat(e, ns[L - 1], Wv) @ c2.T).T
        P = Vm @ Rm.T; Q = Va @ np.abs(Rm.T); Q[Q == 0] = 1; X = P / Q
        for k in range(len(Rm)):
            i = int(np.argmin(X[:, k])); out.append((X[i, k], rn, LASTN[k], V[i][0], int((X[:, k] < -1e-9).sum())))
    return out
Ws = A.wstar(ns)
neg = sorted([o for o in run(Ws * (1 - 1e-5)) if o[0] < -1e-9])
print(f"n = {ns}, W* = {Ws:.4f}: tails negative at W*(1-1e-5): {len(neg)}")
for r, rn, ln, w, cnt in neg: print(f"   ratio {r:.2e}  L-1: {rn}   L: {ln}   left: {w}   (#negative left words {cnt})")
for f in (0.9, 0.5):
    o = run(Ws * f); print(f"tails negative at {f} W*: {sum(1 for x in o if x[0] < -1e-9)} of {len(o)}")
