"""Check the conjectured every-tier rule (ks_rule.py) at random sizes: float meet-in-the-middle over ALL vertex letters,
with every pair that floats put within 1e-7 of zero (or below) re-evaluated EXACTLY in rationals.
 below: W = M (1 - 1e-6) must have an exact negative value;  above: W = M (1 + 1e-6) must have no exact negative value.
Usage: ks_rule_scan.py T count seed"""
import sys, random, numpy as np, sympy as sp
from fractions import Fraction as Fr
from ks_allW2 import sides
from ks_allW import num_letters, LET, IDX, W, n
from ks_rule import forms
T, CNT, SEED = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); random.seed(SEED)
typ = lambda t: "first" if t == 0 else ("last" if t == T - 1 else "mid")
def exact_value(ns, Wq, seq):
    vec = {(0, 1, 0, 1): Fr(1)}
    for t, li in enumerate(seq):
        nxt = {}
        for (si, so), e in LET[typ(t)][li].items():
            if si in vec:
                x = e.subs({n: ns[t], W: sp.Rational(Wq.numerator, Wq.denominator)})
                nxt[so] = nxt.get(so, 0) + vec[si] * Fr(int(sp.numer(x)), int(sp.denom(x)))
        vec = nxt
    return vec.get((1, 1, 1, 1), Fr(0))
STATES6 = list(IDX)
def exact_mats(ns, Wq):
    Wr = sp.Rational(Wq.numerator, Wq.denominator); out = {}
    for t in range(T):
        lst = []
        for Ld in LET[typ(t)]:
            M = {}
            for (si, so), e in Ld.items():
                x = sp.nsimplify(e.subs({n: ns[t], W: Wr})); M[(si, so)] = Fr(int(sp.numer(x)), int(sp.denom(x)))
            lst.append(M)
        out[t] = lst
    return out
def scan(ns, Wq, FL, want_negative):
    v, sl, r, sr = sides(ns, float(Wq), FL); EM = exact_mats(ns, Wq); h = len(sl[0])
    lc, rc = {}, {}
    def lvec(a):
        if a not in lc:
            vec = {(0, 1, 0, 1): Fr(1)}
            for t, li in enumerate(sl[a]):
                nxt = {}
                for (si, so), x in EM[t][li].items():
                    if si in vec: nxt[so] = nxt.get(so, 0) + vec[si] * x
                vec = nxt
            lc[a] = vec
        return lc[a]
    def rvec(b):
        if b not in rc:
            vec = {(1, 1, 1, 1): Fr(1)}
            for k in range(len(sr[b]) - 1, -1, -1):
                t = h + k; nxt = {}
                for (si, so), x in EM[t][sr[b][k]].items():
                    if so in vec: nxt[si] = nxt.get(si, 0) + x * vec[so]
                vec = nxt
            rc[b] = vec
        return rc[b]
    def exact_value(ns_, Wq_, seq, a=None, b=None):
        lv, rv = lvec(a), rvec(b)
        return sum((lv[k] * rv[k] for k in lv if k in rv), Fr(0))
    sv = (np.abs(v) > 0); sr_ = (np.abs(r) > 0)
    if want_negative:
        best = []
        for i in range(0, len(v), 2000):
            P = v[i:i + 2000] @ r.T; ov = (sv[i:i + 2000].astype(np.int32) @ sr_.T.astype(np.int32)) > 0
            P = np.where(ov, P, np.inf); k = np.argsort(P, axis=None)[:50]
            for f in k:
                a, b = np.unravel_index(f, P.shape)
                if P[a, b] < 1e-7: best.append((P[a, b], i + a, b))
        best.sort()
        for p, a, b in best[:200]:
            if exact_value(ns, Wq, None, a, b) < 0: return True
        return False
    nchk = 0
    for i in range(0, len(v), 2000):
        P = v[i:i + 2000] @ r.T; ov = (sv[i:i + 2000].astype(np.int32) @ sr_.T.astype(np.int32)) > 0
        idx = np.argwhere((P < 1e-7) & ov)
        for a, b in idx:
            nchk += 1
            if exact_value(ns, Wq, None, i + a, b) < 0: return False, nchk
    return True, nchk
bad = 0
for k in range(CNT):
    ns = [random.choice([1, 1, 2, 3, 4]) for _ in range(T)]
    FL = [num_letters(typ(t), ns[t]) for t in range(T)]
    M = max(forms(ns)); Mq = Fr(M).limit_denominator(10 ** 9)
    below = scan(ns, Mq * (1 - Fr(1, 10 ** 6)), FL, True)
    above = scan(ns, Mq * (1 + Fr(1, 10 ** 6)), FL, False)
    ok = below and above[0]; bad += not ok
    print(ns, "rule W* =", round(M, 4), "| exact negative below:", below, "| none above:", above[0], f"({above[1]} borderline pairs rechecked)", flush=True)
print(f"T = {T}: {CNT} sizes, inconsistent {bad}")
