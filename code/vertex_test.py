"""Is the target count vector a vertex of the Hall polytope P = {0 <= c <= caps, sum c = D, interval Hall constraints}?
If yes, a weight making it the unique maximum over P exists, and the competitor test needs no algebra.
Usage: vertex_test.py T  (uses mech_transfer_T{T}.pkl)"""
import sys, numpy as np, pickle
from scipy.optimize import linprog
sys.argv = sys.argv[:2]
import unsafe_superset as U
T = U.T; D = U.D
TY = U.UTYPES + U.STYPES; idx = {ty: i for i, ty in enumerate(TY)}
cap = np.array([1 if (ty[0] in ("u", "X")) else 2 for ty in TY], float)
rows = []; rhs = []
for a in range(T):
    for b in range(a, T):
        r = np.zeros(len(TY))
        for t in range(a, b + 1):
            for k in ("X", "KX", "PX"): r[idx[(k, t)]] = 1
        for s_ in range(max(a, 1), b + 1):
            if ("u", f"K{s_}") in idx: r[idx[("u", f"K{s_}")]] = 1
        if ("u", "P") in idx: r[idx[("u", "P")]] = 1
        if a == 0 and ("u", "E1") in idx: r[idx[("u", "E1")]] = 1
        rows.append(r); rhs.append(b - a + 3)
A = np.array(rows); bvec = np.array(rhs, float)
for word, M in U.MECH.items():
    tgt = U.tgt_of(M); t = np.zeros(len(TY))
    for v in tgt: t[idx[("u", v[1]) if v[0] == "u" else (v[0], v[1])]] += 1
    # active constraints at t
    act = [A[i] for i in range(len(A)) if abs(A[i] @ t - bvec[i]) < 1e-9]
    act += [np.eye(len(TY))[j] for j in range(len(TY)) if t[j] == 0 or t[j] == cap[j]]
    act.append(np.ones(len(TY)))
    rank = np.linalg.matrix_rank(np.array(act))
    # LP: find w with w.t - w.c >= 1 for all vertices c != t  <=>  t unique max: test by maximizing over P with random w in normal cone
    print(f"{word:22s} target sum {int(t.sum())} (D = {D}); active constraints rank {rank} of {len(TY)} -> {'VERTEX' if rank == len(TY) else 'not a vertex'}")
