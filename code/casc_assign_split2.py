"""Region-split certificates for leftover factors f (monic in W): an upper point U (U = a_{d-1}(f) or listed alternatives) with
f(U + t) >= 0 coefficientwise, and U <= W* shown by a split n_i >= n_j / n_j > n_i: in each half some core h has -h(U) >= 0
coefficientwise in the variables of that half (n_i = n_j + k or n_j = n_i + 1 + k, all variables >= their minimum).
Usage: casc_assign_split.py T scan.pkl open.pkl"""
import sys, pickle, itertools, sympy as sp
T = int(sys.argv[1]); SP = sys.argv[2]; OP = sys.argv[3]
N = sp.symbols(f"n0:{T}"); m = sp.symbols(f"m0:{T}"); k = sp.Symbol("k"); W, t = sp.symbols("W t"); loc = {f"n{i}": N[i] for i in range(T)}; loc["W"] = W
from casc_assign_unsafe_core import cores
CORES = [sp.expand(h) for h in cores(SP, T)]
def nn_sub(e, subs, vars_):
    e = sp.expand(sp.sympify(e).subs(subs, simultaneous=True)); return e == 0 or all(c >= 0 for c in sp.Poly(e, *vars_).coeffs())
base = {N[i]: 1 + m[i] for i in range(T)}
def nn(e): return nn_sub(e, base, list(m) + [t])
def region_ok(U, subs, vars_, depth):
    """U <= W* on the region given by subs (n -> expressions in vars_ >= 0): some core, else split on n_i vs n_j."""
    for a, h in enumerate(CORES):
        if nn_sub(-h.subs(W, U), subs, vars_): return f"core {a}"
    if depth == 0: return None
    for i, j in itertools.permutations(range(T), 2):
        kk = sp.Symbol(f"k{depth}")
        ni, nj = subs[N[i]], subs[N[j]]
        # half 1: n_i = n_j + kk ; half 2: n_j = n_i + 1 + kk  (expressed through a fresh variable replacing one old variable)
        def restrict(expr_old, expr_new):
            # find a variable of vars_ that appears linearly with coefficient 1 in expr_old alone, replace it
            for v in vars_:
                if sp.Poly(expr_old, *vars_).degree(v) == 1 and sp.expand(expr_old).coeff(v) == 1:
                    sol = sp.solve(sp.Eq(expr_old, expr_new), v)
                    if sol: return v, sol[0]
            return None, None
        v1, e1 = restrict(ni, nj + kk)
        v2, e2 = restrict(nj, ni + 1 + kk)
        if v1 is None or v2 is None: continue
        s1 = {x: sp.expand(y.subs(v1, e1)) for x, y in subs.items()}; vs1 = [v for v in vars_ if v != v1] + [kk]
        s2 = {x: sp.expand(y.subs(v2, e2)) for x, y in subs.items()}; vs2 = [v for v in vars_ if v != v2] + [kk]
        if any(sp.Poly(y, *vs1).coeffs() and min(sp.Poly(sp.expand(y - 1), *vs1).coeffs() + [0]) < 0 for y in s1.values()): continue
        if any(sp.Poly(y, *vs2).coeffs() and min(sp.Poly(sp.expand(y - 1), *vs2).coeffs() + [0]) < 0 for y in s2.values()): continue
        r1 = region_ok(U, s1, vs1, depth - 1)
        if not r1: continue
        r2 = region_ok(U, s2, vs2, depth - 1)
        if r2: return f"[n{i}>=n{j}: {r1} | {r2}]"
    return None
def below_Wstar(U):
    return region_ok(U, dict(base), list(m), int(sys.argv[4]) if len(sys.argv) > 4 else 2)
facs = {}
for kk in pickle.load(open(OP, "rb"))["rest"]:
    _, fl = sp.factor_list(sp.expand(sp.sympify(kk, locals=loc)))
    for f, e in fl:
        if not f.has(W): continue
        cs = sp.Poly(f, W).all_coeffs(); f = sp.expand(-f if cs[0].could_extract_minus_sign() else f)
        if all(nn(c) for c in sp.Poly(f, W).all_coeffs()): continue
        facs.setdefault(f, []).append(kk)
ok = set(); res = {}
for f, ks in facs.items():
    P = sp.Poly(f, W); a = -P.all_coeffs()[1]; how = None
    apos = sum(c * sp.prod([N[i]**e for i, e in enumerate(mo)]) for mo, c in sp.Poly(a, *N).terms() if c > 0)
    acore = [-sp.Poly(h, W).all_coeffs()[1] for h in CORES]
    for U in [a, a + 1, a + 2, apos, apos + 1, apos + 2] + acore:
        if nn(f.subs(W, U + t)):
            how = below_Wstar(sp.expand(U))
            if how: break
    res[f] = how; print(P.degree(), how if how else "OPEN", str(f)[:80], flush=True)
    if how: ok.add(f)
vals_ok = [kk for kk in pickle.load(open(OP, "rb"))["rest"] if all(f in ok for f, ks in facs.items() if kk in ks)]
print(f"factors settled {len(ok)}/{len(facs)}; values whose every nontrivial factor is settled: {len(vals_ok)}/{len(pickle.load(open(OP, 'rb'))['rest'])}")
