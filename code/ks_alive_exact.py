"""EXACT alive-side certificate (box relaxation) for Conjecture 51 at given sizes, arithmetic in Q(sqrt d):
 forward: f/e ratio ends of all words (Lemma 54: h, l); backward over carrier tails: intervals of p = r_f/r_c, q = r_e/r_c
 (box), s = r_d/r_c (all last letters with cb > 0), and the 2-ray cone of pure f/e right vectors (last letters 3, 4).
 Entry at tier i (mid letters 17-26 from y in {lo, hi} of tier i-1; first letters 3-7 at i = 0):
   min_box(ff p + (fe + ee y) q) + min_s(fd s) + fc + ec y >= 0   and   ff r_f + (fe + ee y) r_e >= 0 on both f/e rays.
 Box relaxation is conservative (it can only raise the threshold).  Checked at W = max_i K_i (and optionally at
 multiples of it).  Usage: ks_alive_exact.py T count seed [nmax]"""
import sys, random, pickle, sympy as sp
from fractions import Fraction as Fr
from ks_dead_exact import QS, qmax, forms_exact
from ks_tletters import STATES, W, n
import mpmath as mp
nm = {s: 'abcdef'[i] for i, s in enumerate(STATES)}
def comp(G):
    out = []
    for Ld in G:
        d = {}
        for (a, b), e in Ld.items(): d[nm[a] + nm[b]] = sp.lambdify((n, W), sp.expand(e), modules=[{}])
        out.append(d)
    return out
CF, CM, CL = (comp(pickle.load(open(f"ks_tgens_{x}.pkl", "rb"))) for x in ("first", "mid", "last"))
def qmin(*xs):
    m = xs[0]
    for x in xs[1:]:
        if m > x: m = x
    return m
def maxK(ns):
    mp.mp.dps = 120; c = forms_exact(ns)
    fl = [mp.mpf(a.numerator) / a.denominator + (mp.sqrt(D) / 2 if D else 0) for a, D in c]; i = max(range(len(fl)), key=fl.__getitem__)
    return c[i], i
def alive_ok(ns, a, D, factor=Fr(1)):
    import math
    if D:
        r = math.isqrt(D)
        if r * r == D: QS.d = 0; Wv = QS((a + Fr(r, 2)) * factor)
        else: QS.d = D; Wv = QS(a * factor, Fr(1, 2) * factor)
    else: QS.d = 0; Wv = QS(a * factor)
    T = len(ns); L = T - 1; Z = QS(0)
    g = lambda d, k, t: d[k](ns[t], Wv) if k in d else Z
    # forward ends (Lemma 54)
    n0 = ns[0]; rho = lambda m: (Wv + 1) / (Wv - m + 1); h, l = QS(n0 + 1), n0 * rho(n0); Y = [None] * T; Y[0] = (-l, h)
    for t in range(1, L):
        m = ns[t]; r = rho(m)
        h, l = qmax((m + 1) * l, QS(m + 1) + m * h, r * (1 + m * h)), qmax(m + (m + 1) * h, m * r * l, r * (m + h)); Y[t] = (-l, h)
    # backward start
    st = [(g(d, 'fb', L) / g(d, 'cb', L), g(d, 'eb', L) / g(d, 'cb', L), g(d, 'db', L) / g(d, 'cb', L)) for d in CL if g(d, 'cb', L).sign() > 0]
    P = [qmin(*[x[0] for x in st]), qmax(*[x[0] for x in st])]; Q = [qmin(*[x[1] for x in st]), qmax(*[x[1] for x in st])]
    S = [qmin(*[x[2] for x in st]), qmax(*[x[2] for x in st])]
    FE = [(g(d, 'fb', L), g(d, 'eb', L)) for d in CL if g(d, 'cb', L).sign() == 0 and (g(d, 'fb', L).sign() or g(d, 'eb', L).sign())]
    def ext_rays(R):   # R: list of (f, e) with f > 0; keep min and max slope e/f
        assert all(f.sign() > 0 for f, e in R), "f/e ray with r_f <= 0"
        lo = hi = R[0]
        for x in R[1:]:
            if (x[1] * lo[0] - lo[1] * x[0]).sign() < 0: lo = x
            if (x[1] * hi[0] - hi[1] * x[0]).sign() > 0: hi = x
        return [lo, hi]
    FE = ext_rays(FE)
    for i in range(L - 1, -1, -1):
        if i == 0: lefts = [(g(d, 'ff', 0), g(d, 'fe', 0), g(d, 'fd', 0), g(d, 'fc', 0)) for d in CF[3:8]]
        else:
            lefts = [(g(d, 'ff', i), g(d, 'fe', i) + g(d, 'ee', i) * y, g(d, 'fd', i), g(d, 'fc', i) + g(d, 'ec', i) * y) for d in CM[17:27] for y in Y[i - 1]]
        for A, B, C, E in lefts:
            v = qmin(*[A * p + B * q for p in P for q in Q]) + qmin(*[C * s for s in S]) + E
            if v.sign() < 0: return False, (i, 'box')
            for f, e in FE:
                if (A * f + B * e).sign() < 0: return False, (i, 'fe-ray')
        if i >= 1:
            nP, nQ, nS, nFE = [], [], [], []
            for d in CM[7:17]:
                ff, fe, ee, dd, dc, cc = (g(d, k, i) for k in ("ff", "fe", "ee", "dd", "dc", "cc"))
                nP += [(ff * p + fe * q) / cc for p in P for q in Q]; nQ += [ee * q / cc for q in Q]; nS += [(dd * s + dc) / cc for s in S]
                nFE += [(ff * f + fe * e, ee * e) for f, e in FE]
            P, Q, S = [qmin(*nP), qmax(*nP)], [qmin(*nQ), qmax(*nQ)], [qmin(*nS), qmax(*nS)]; FE = ext_rays(nFE)
    return True, None
if __name__ == "__main__":
    T, CNT, SEED = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); NM = int(sys.argv[4]) if len(sys.argv) > 4 else 6
    random.seed(SEED); bad = 0
    for _ in range(CNT):
        ns = [random.randint(1, NM) if random.random() < .8 else random.randint(1, 40) for _ in range(T)]
        (a, D), i = maxK(ns); res = [alive_ok(ns, a, D, f) for f in (Fr(1), Fr(101, 100), Fr(2), Fr(10), Fr(1000))]
        if not all(r[0] for r in res): bad += 1; print("FAIL", ns, i, [r[1] for r in res], flush=True)
    print(f"T = {T}: {CNT} sizes, alive side (box) exact at W = max K x (1, 1.01, 2, 10, 1000): failures {bad}", flush=True)
