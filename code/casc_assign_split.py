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
def halves(i, j):
    s1 = dict(base); s1[N[i]] = 1 + m[j] + k            # n_i = n_j + k
    s2 = dict(base); s2[N[j]] = 1 + m[i] + 1 + k        # n_j = n_i + 1 + k
    v1 = [m[x] for x in range(T) if x != i] + [k]; v2 = [m[x] for x in range(T) if x != j] + [k]
    return (s1, v1), (s2, v2)
def below_Wstar(U):
    if any(nn(-h.subs(W, U)) for h in CORES): return "single core"
    for i, j in itertools.permutations(range(T), 2):
        (s1, v1), (s2, v2) = halves(i, j)
        h1 = [a for a, h in enumerate(CORES) if nn_sub(-h.subs(W, U), s1, v1)]
        if not h1: continue
        h2 = [a for a, h in enumerate(CORES) if nn_sub(-h.subs(W, U), s2, v2)]
        if h2: return f"split n{i} >= n{j}: cores {h1[0]} / {h2[0]}"
    return None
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
    for U in [a, a + 1, a + 2]:
        if nn(f.subs(W, U + t)):
            how = below_Wstar(sp.expand(U))
            if how: break
    res[f] = how; print(P.degree(), how if how else "OPEN", flush=True)
    if how: ok.add(f)
vals_ok = [kk for kk in pickle.load(open(OP, "rb"))["rest"] if all(f in ok for f, ks in facs.items() if kk in ks)]
print(f"factors settled {len(ok)}/{len(facs)}; values whose every nontrivial factor is settled: {len(vals_ok)}/{len(pickle.load(open(OP, 'rb'))['rest'])}")
