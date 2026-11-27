"""Brute force over alive words (entry letter at tier i from a y-end of Y_{i-1}, carrier tail, last letter), exact
Fractions at rational W.  Prints the most negative normalized values.  Usage: ks_alive_brute.py n0,... W"""
import sys, itertools, pickle, sympy as sp
from fractions import Fraction as Fr
from ks_tletters import STATES, W, n
nm = {s: 'abcdef'[i] for i, s in enumerate(STATES)}
FIRST, MID, LAST = (pickle.load(open(f"ks_tgens_{x}.pkl", "rb")) for x in ("first", "mid", "last"))
ns = [int(x) for x in sys.argv[1].split(",")]; Wq = Fr(sys.argv[2]); T = len(ns); L = T - 1
def num(e, t):
    x = sp.Rational(e.subs({n: ns[t], W: sp.Rational(Wq.numerator, Wq.denominator)})); return Fr(int(x.p), int(x.q))
def letter(Ld, t): return {nm[a] + nm[b]: num(sp.sympify(e), t) for (a, b), e in Ld.items()}
FL = [letter(L_, 0) for L_ in FIRST]; ML = [[letter(L_, t) for L_ in MID] for t in range(T)]; LL = [letter(L_, L) for L_ in LAST]
Y = [None] * T; ys = [d['fe'] / d['ff'] for d in FL if d.get('ff', 0)]; Y[0] = (min(ys), max(ys))
for t in range(1, L):
    ys = [(d.get('fe', 0) + d.get('ee', 0) * y) / d['ff'] for d in ML[t] if d.get('ff', 0) for y in Y[t - 1]]; Y[t] = (min(ys), max(ys))
res = []
for i in range(L):
    starts = [({k[1]: v for k, v in d.items() if k[0] == 'f' and k[1] in 'fedc'}, f"F{j}") for j, d in enumerate(FL) if 3 <= j <= 7] if i == 0 else \
             [({'f': d.get('ff', 0), 'e': d.get('fe', 0) + d.get('ee', 0) * y, 'd': d.get('fd', 0), 'c': d.get('fc', 0) + d.get('ec', 0) * y}, f"M{17+j}@{'lo' if y == Y[i-1][0] else 'hi'}")
              for j, d in enumerate(ML[i][17:]) for y in Y[i - 1]]
    for v0, lab in starts:
        for tail in itertools.product(range(7, 17), repeat=L - 1 - i):
            v = dict(v0)
            for t, k in zip(range(i + 1, L), tail):
                d = ML[t][k]; nv = {}
                for p in v:
                    for q in "fedc":
                        c = d.get(p + q, 0)
                        if c: nv[q] = nv.get(q, 0) + v[p] * c
                v = nv
            for kl, d in enumerate(LL):
                val = sum(v.get(p, 0) * d.get(p + 'b', 0) for p in "fedc")
                scale = max(abs(x) for x in v.values()) if v else 1
                if scale: res.append((val / scale, i, lab, tail, kl))
res.sort(); print("most negative:", [(float(r[0]), r[1:]) for r in res[:6]])
