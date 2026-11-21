"""Numerical diagnosis of the tails that fail the crude symbolic criterion (ksp_rise2_sym.pkl): exact (C1) margin
s_f - h_{L-3}(-s_U) (Lemma 77) at W = fac * W* over random sizes, and the exact (C2)/(C3) with the box of Lemma 93.
Usage: ksp_rise2_num.py nsizes [fac]"""
import sys, random, pickle, collections, numpy as np
_a = sys.argv[:]; sys.argv = ["x", "4", "1"]
import ksp_l1class as A, ksp_fl as F
import sympy as sp
from ksp_rule import all_forms
if __name__ == "__main__":
    NS = int(_a[1]); fac = float(_a[2]) if len(_a) > 2 else 1.0
    tails = F.load(); fail = pickle.load(open("ksp_rise2_sym.pkl", "rb"))["fail"]; idx = sorted(fail)
_cache = {}
def ev(p, v):
    k = id(p)
    if k not in _cache:
        d = p.to_dict(); _cache[k] = (np.array(list(d.keys()), dtype=float).reshape(-1, 4), np.array([float(x) for x in d.values()]))
    E, C = _cache[k]
    if len(C) == 0: return 0.0
    return float((C * np.prod(np.array(v, dtype=float)[None, :] ** E, axis=1)).sum())
def roots(ns):
    out = []
    for bb, d in all_forms([sp.Integer(v) for v in ns]):
        bb, d = float(bb), float(d); p, q = 2 - bb, 1 - 2 * bb + d; out.append((-p + (p * p - 4 * q) ** 0.5) / 2)
    return out
if __name__ == "__main__":
    random.seed(int(_a[3]) if len(_a) > 3 else 5); worst = collections.defaultdict(lambda: np.inf); neg = collections.Counter()
    for it in range(NS):
        T = random.randint(4, 9); L = T - 1; ns = [random.choice([1, 1, 2, 3, 5, 9]) for _ in range(T)]
        Ws = max(roots(ns)) * fac; v = (ns[L - 2], ns[L - 1], ns[L], Ws)
        R = np.array([[ev(p, v) for p in tails[i][2]] for i in idx])
        hm, _ = A.h_pair(L - 3, ns, -R[:, 1:3]); m = (R[:, 0] - hm) / np.maximum(np.abs(R).max(1), 1e-300)
        for k, i in enumerate(idx):
            worst[i] = min(worst[i], m[k])
            if m[k] < -1e-12: neg[(T % 2, i)] += 1
    bad = [i for i in idx if worst[i] < -1e-12]
    print(f"{NS} sizes at {fac} W*: of {len(idx)} failing tails, exact (C1) negative somewhere for {len(bad)}")
    cnt = collections.Counter(tails[i][1] for i in bad)
    for k, v in cnt.most_common(30): print("   ", k, v)
    par = collections.Counter(p for (p, i) in neg); print("   negatives by parity of T (0 = even):", dict(par))
    pickle.dump({"bad": bad, "worst": dict(worst)}, open("ksp_rise2_num.pkl", "wb"))
