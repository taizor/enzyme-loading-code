"""Unsafe side for cascades: at a box-vertex combination (one (Delta, alpha, beta) per rung, in tier order), evaluate every
monomial of -det (sign-normalised universal formulas instantiated with species indices) at a given W and test whether a
monomial with negative coefficient is a vertex of the Newton polytope of the support (LP margin > 0).
Positions are free (rate constants follow from x and the fluxes), so margin > 0 => wrong-sign states at that W."""
import sys, itertools, numpy as np, sympy as sp
from scipy.optimize import linprog
from casc_hull import load, W

def positions(ns, combo):
    P = {}; k = 0
    for t, n in enumerate(ns):
        x = 0
        for i in range(n):
            D, al, be = combo[k]; k += 1
            P[("X", t, i)] = x; P[("KX", t, i)] = x + al; P[("PX", t, i)] = x + be; x += D
        P[("X", t, n)] = x; P[("kap", t)] = x
    return P

def support(ns, F, combo, Wv, T):
    P = positions(ns, combo); sup = {}
    # index ranges: X^t free 0..n_t, except the top of non-last tiers (enzyme); complexes 0..n_t-1
    R = {}
    for t, n in enumerate(ns):
        R[("X", t)] = range(n + 1) if t == T - 1 else range(n)
        R[("KX", t)] = range(n); R[("PX", t)] = range(n)
    for mono, c in F:
        labs = sorted({v for v in mono if v[0] != "u"}, key=str)
        syms = sorted([x for x in c.free_symbols if x != W], key=str)
        f = sp.lambdify([W] + syms, c, "math")
        for idx in itertools.product(*[R[(v[0], v[1])] for v in labs]):
            asg = dict(zip(labs, idx))
            if len({(v[0], v[1], i) for v, i in asg.items()}) < len(labs): continue
            vals = []
            for s in syms:
                st = str(s)
                if st[0] == "k": vals.append(P[("kap", int(st[1:]))]); continue
                kind = {"x": "X", "p": "KX", "q": "PX"}[st[0]]; t, lab = st[1:].split("_"); t, lab = int(t), int(lab)
                vals.append(P[(kind, t, asg[(kind, t, lab)])])
            v = f(Wv, *vals)
            if abs(v) < 1e-12: continue
            key = tuple(sorted(((x[0], x[1], asg[x]) if x[0] != "u" else x) for x in mono))
            sup[key] = v
    return sup

def newton(sup, target):
    vars_ = sorted({s for mo in sup for s in mo}); vi = {v: i for i, v in enumerate(vars_)}
    def vec(mo):
        x = np.zeros(len(vars_))
        for s in mo: x[vi[s]] += 1
        return x
    tv = vec(target); others = [mo for mo in sup if mo != target]
    A = np.hstack([np.array([-(tv - vec(mo)) for mo in others]), np.ones((len(others), 1))])
    c = np.zeros(len(vars_) + 1); c[-1] = -1
    res = linprog(c, A_ub=A, b_ub=np.zeros(len(others)), bounds=[(-1, 1)] * len(vars_) + [(None, 1)], method="highs")
    return -res.fun, dict(zip(vars_, res.x[:-1]))

def unsafe_at(path, ns, combo, Wv):
    d, T, F, sig = load(path)
    sup = support(ns, F, combo, Wv, T)
    neg = sorted([(v, mo) for mo, v in sup.items() if v < 0])
    best = None
    for v, mo in neg[:40]:
        delta, w = newton(sup, mo)
        if delta > 1e-7: best = (mo, v, delta, w); break
    return len(sup), len(neg), best
