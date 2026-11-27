"""For leftover factors f (monic, degree d): look for two valid lower bounds L_i, L_j (each <= W*) with
2^d f((L_i + L_j)/2 + s/2) having nonnegative coefficients in (m, s): then f >= 0 above (L_i + L_j)/2 <= max(L_i, L_j) <= W*.
Usage: casc_pair_avg.py T scan.pkl open.pkl extra_lbs.txt"""
import sys, pickle, itertools, sympy as sp, flint
T = int(sys.argv[1]); SP, OP, EX = sys.argv[2], sys.argv[3], sys.argv[4]
N = sp.symbols(f"n0:{T}"); m = sp.symbols(f"m0:{T}"); W, t = sp.symbols("W t"); loc = {f"n{i}": N[i] for i in range(T)}; loc["W"] = W
base = {N[i]: 1 + m[i] for i in range(T)}
def nn(e): e = sp.expand(sp.sympify(e).subs(base)); return e == 0 or all(c >= 0 for c in sp.Poly(e, *m, t).coeffs())
from casc_assign_unsafe_core import cores
CORES = [sp.expand(h) for h in cores(SP, T)]
pool = list(dict.fromkeys([sp.expand(-sp.Poly(h, W).all_coeffs()[1]) for h in CORES] + [sp.expand(sp.sympify(l, locals=loc)) for l in open(EX).read().splitlines() if l.strip()]))
LBS = [L for L in pool if any(nn(-h.subs(W, L)) for h in CORES)]
ctx = flint.fmpz_mpoly_ctx.get(tuple(f"m{i}" for i in range(T)) + ("s",), "lex"); G = ctx.gens(); s_ = G[T]
NS = {f"n{i}": 1 + G[i] for i in range(T)}
def fl(e): r = eval(str(e).replace("^", "**"), {}, dict(NS)); return r if isinstance(r, flint.fmpz_mpoly) else r + 0 * s_
LF = [fl(L) for L in LBS]
facs = {}
for kk in pickle.load(open(OP, "rb"))["rest"]:
    _, fls = sp.factor_list(sp.expand(sp.sympify(kk, locals=loc)))
    for f, e in fls:
        if not f.has(W): continue
        cs = sp.Poly(f, W).all_coeffs(); f = sp.expand(-f if cs[0].could_extract_minus_sign() else f)
        if all(nn(c) for c in sp.Poly(f, W).all_coeffs()): continue
        facs.setdefault(f, []).append(kk)
for f in facs:
    P = sp.Poly(f, W); d = P.degree(); cs = [fl(c) for c in P.all_coeffs()]   # highest first
    hit = None
    for i, j in itertools.combinations_with_replacement(range(len(LF)), 2):
        X = LF[i] + LF[j] + s_; acc = 0 * s_; pw = 1 + 0 * s_
        for k_, c in enumerate(reversed(cs)):          # c_k * 2^(d-k) * X^k
            acc += c * (2 ** (d - k_)) * pw; pw = pw * X
        if all(x >= 0 for x in acc.coeffs()): hit = (str(LBS[i]), str(LBS[j])); break
    print(d, "SETTLED by average of" if hit else "OPEN", hit if hit else "", flush=True)
