"""The 48 'bad' tails of the class rising at L-2 (exact (C1) fails): minimum over the single-variable prefixes on tiers
0..L-3 split by the kind of the last non-carrier letter (Proposition 81 at the cut L-3, all carrier words enumerated):
X (middle X or first X: K and P rows not seen), K-entering (C1, first C0), P-entering (FC, first FC).  Relative values.
Usage: ksp_bad_split.py nsizes [fac]"""
import sys, random, pickle, numpy as np
_a = sys.argv[:]; sys.argv = ["x", "4", "1"]
import ksp_l1class as A, ksp_fl as F
from ksp_rise2_num import ev, roots
NS = int(_a[1]); fac = float(_a[2]) if len(_a) > 2 else 1.0
tails = F.load(); bad = sorted(pickle.load(open("ksp_rise2_num.pkl", "rb"))["bad"])
random.seed(21); res = {k: np.inf for k in ("X", "K", "P", "C1 only")}
for it in range(NS):
    T = random.randint(4, 7); L = T - 1; ns = [random.choice([1, 1, 2, 3, 5]) for _ in range(T)]; Wv = fac * max(roots(ns))
    R0 = np.array([[ev(p, (ns[L - 2], ns[L - 1], ns[L], Wv)) for p in tails[t][2]] for t in bad]); R0 = R0 / np.abs(R0).max(1)[:, None]
    hm, _ = A.h_pair(L - 3, ns, -R0[:, 1:3]); res["C1 only"] = min(res["C1 only"], (R0[:, 0] - hm).min())
    R = {L - 3: R0}
    for t in range(L - 3, 0, -1): R[t - 1] = np.vstack([(A.mat(e, ns[t], Wv) @ R[t].T).T for e in A.MID["C0"]])
    for s in range(1, L - 2):
        for kind, key in (("X", "X"), ("C1", "K"), ("FC", "P")):
            for e in A.MID[kind]:
                Am = R[s] @ A.mat(e, ns[s], Wv)[:3].T; hm, _ = A.h_pair(s - 1, ns, -Am[:, 1:3])
                sc = np.abs(R[s]).max(1) * Wv ** (L - 3 - s + 2); res[key] = min(res[key], ((Am[:, 0] - hm) / sc).min())
    for kind, key in (("X", "X"), ("C0", "K"), ("FC", "P")):
        for e in A.FIRST[kind]:
            v = A.mat(e, ns[0], Wv, 1, 9)[0]; P = R[0] @ v; sc = np.abs(R[0]).max(1) * Wv ** (L - 3 + 2); res[key] = min(res[key], (P / sc).min())
print(f"{NS} sizes, T = 4..7, W = {fac} W*: min relative value by the last non-carrier letter:", {k: f"{v:.3e}" for k, v in res.items()})
