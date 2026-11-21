"""Stage 2 (region-split S-procedure certificates) for the stage-1 failures.

W_c = a if 2n <= 3m - 1 and W_c = W_rr if 2n >= 3m  (c_rr(a) = a(3m + 1 - 2n) - C changes sign there).
 R_a : W = a + t (t >= 0),                         inequality  h = 3m - 1 - 2n >= 0
 R_rr: W = B + 1 + rho + s (s >= 0, rho = W_rr - B - 1 >= 0), eta = 2n - 3m >= 0 a variable, t = eta + rho + s,
       equalities (1 + rho)^2 + B(1 + rho) - C = 0, eta = 2n - 3m,   B = (n-1)(m+2), C = (2n-1)(m+1).
Certificate: mu * g - sum_k sigma_k h_k - tau * e has nonnegative coefficients in the nonnegative variables, with mu,
sigma_k nonnegative-coefficient polynomials (mu != 0) and tau arbitrary.  Exact rational verification."""
import sys, pickle, itertools, time
from fractions import Fraction
import numpy as np, sympy as sp
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, hstack
t, s, rho, eta = sp.symbols("t s rho eta")

def todict(expr, gens):
    P = sp.Poly(sp.expand(expr), *gens)
    return {m: Fraction(int(sp.numer(c)), int(sp.denom(c))) for m, c in P.terms()}

def monos(nv, deg):
    out = []
    for d in range(deg + 1):
        for c in itertools.combinations_with_replacement(range(nv), d):
            e = [0] * nv
            for i in c: e[i] += 1
            out.append(tuple(e))
    return out

def shift(p, e):
    return {tuple(a + b for a, b in zip(m, e)): c for m, c in p.items()}

def certify(g, gens, ineqs, eqs, dmu=1, ds=1, de=2):
    nv = len(gens); G = todict(g, gens)
    H = [todict(h, gens) for h in ineqs]; E = [todict(e, gens) for e in eqs]
    cols = []; kinds = []
    for e in monos(nv, dmu): cols.append(shift(G, e)); kinds.append(("mu", e))
    for k, h in enumerate(H):
        for e in monos(nv, ds): cols.append({kk: -v for kk, v in shift(h, e).items()}); kinds.append(("s", k, e))
    for k, h in enumerate(E):
        for e in monos(nv, de):
            c = {kk: -v for kk, v in shift(h, e).items()}
            cols.append(c); kinds.append(("t+", k, e)); cols.append({kk: -v for kk, v in c.items()}); kinds.append(("t-", k, e))
    rows = sorted({k for c in cols for k in c}); ri = {k: i for i, k in enumerate(rows)}
    I, J, V = [], [], []
    for j, c in enumerate(cols):
        for k, v in c.items(): I.append(ri[k]); J.append(j); V.append(float(v))
    A = coo_matrix((V, (I, J)), shape=(len(rows), len(cols))).tocsr()
    nmu = sum(1 for k in kinds if k[0] == "mu")
    Aeq = np.zeros((1, len(cols))); Aeq[0, :nmu] = 1
    # small objective: prefer sparse/small multipliers
    res = linprog(np.ones(len(cols)) * 1e-6, A_ub=-A, b_ub=np.zeros(len(rows)), A_eq=Aeq, b_eq=[1.0],
                  bounds=[(0, None)] * len(cols), method="highs")
    if res.status != 0: return None
    x = res.x
    for den in (1, 2, 3, 4, 6, 8, 12, 16, 24, 30, 48, 60, 64, 120, 240, 360, 720, 2520, 5040, 10 ** 4, 10 ** 6, 10 ** 8):
        xr = [Fraction(round(v * den), den) for v in x]
        if sum(xr[:nmu]) <= 0: continue
        tot = {}
        for j, c in enumerate(cols):
            if xr[j] == 0: continue
            for k, v in c.items(): tot[k] = tot.get(k, 0) + xr[j] * v
        if all(v >= 0 for v in tot.values()):
            return [(kinds[j], xr[j]) for j in range(len(cols)) if xr[j]]
    return None

def regions(key):
    gens, poly, ns, ms = key
    gv = [sp.Symbol(q) for q in gens]; loc = {q: v for q, v in zip(gens, gv)}
    g = sp.Add(*[c * sp.Mul(*[v ** e for v, e in zip(gv, mon)]) for mon, c in poly])
    n, m = (sp.sympify(x, locals=loc) for x in (ns, ms))
    lv = gv[1:]
    a = m * (n + 2) - 1; B = (n - 1) * (m + 2); C = (2 * n - 1) * (m + 1)
    gW = lambda Wexpr: sp.expand(g.subs(t, Wexpr - a))
    Ra = dict(g=g, gens=[t] + lv, ineqs=[3 * m - 1 - 2 * n], eqs=[])
    # R_rr: W = W_rr + s = B + 1 + rho + s (W_rr - B in [1, 2): C - B = nm + 1 >= 1), eta = 2n - 3m >= 0 kept as a variable,
    # t = W - a = eta + rho + s.  Equalities: (1 + rho)^2 + B(1 + rho) - C = 0 and eta - (2n - 3m) = 0.
    Rrr = dict(g=sp.expand(g.subs(t, eta + rho + s)), gens=[s, rho, eta] + lv, ineqs=[],
               eqs=[sp.expand((1 + rho) ** 2 + B * (1 + rho) - C), eta - (2 * n - 3 * m)])
    return Ra, Rrr

LEVELS = ((0, 0, 1), (1, 0, 1), (1, 1, 2), (2, 1, 2), (2, 2, 3))

def prove(key):
    out = {}
    for name, R in zip(("R_a", "R_rr"), regions(key)):
        cert = None
        for lev in LEVELS:
            cert = certify(R["g"], R["gens"], R["ineqs"], R["eqs"], *lev)
            if cert: out[name] = (lev, cert); break
        if not cert: return None, name
    return out, None

if __name__ == "__main__":
    polys = pickle.load(open("univ_fail_polys.pkl", "rb")); t0 = time.time()
    done = {}; bad = []
    items = list(polys.items())
    lo, hi = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (0, len(items))
    for i, (key, cases) in enumerate(items[lo:hi], lo):
        cert, failed = prove(key)
        if cert: done[key] = cert
        else: bad.append((key, failed, cases[:3]))
        if i % 20 == 0: print(i, len(done), len(bad), f"{time.time()-t0:.0f}s", flush=True)
    print(f"[{lo},{hi}) certified {len(done)}; uncertified {len(bad)} ({time.time()-t0:.0f}s)")
    pickle.dump((done, bad), open(f"univ_lp2_{lo}_{hi}.pkl", "wb"))
