"""Exact safe test with critical cores of any degree and an extended pool of lower bounds.
Cores: factors with a positive root of the scan's critical values (monic in W).  Pool: a_{d-1} of each core, linear cores,
and extra expressions (argv).  L is a valid lower bound of W* if -h(L) >= 0 coefficientwise for some core h (then h has a
root >= L).  Stage 1 (flint, fast): g(L + t) >= 0 coefficientwise for a valid L.
Stage 2 (sympy, leftovers): (a) g = A h + r with A, r >= 0 at W = L_h + t (L_h valid for h);
 (b) root domination: rho_g <= rho_h if h(rho_g) <= 0, shown as: h = q g + r with deg r < deg g = 1 or 2 ... for monic linear g
     (W - K): -h(K) >= 0; for monic quadratic g: r = alpha W + beta, -alpha >= 0, and alpha L + beta <= 0 for some L with
     g(L) <= 0 (L in pool or B_g); (c) factor by factor with signs.
Usage: casc_assign_safe3.py T formulas.pkl hullV.pkl scan.pkl NP [extra L ...]"""
import sys, pickle, time, flint, sympy as sp
from multiprocessing import Pool
T = int(sys.argv[1]); VP = sys.argv[3]; SP = sys.argv[4]; NP = int(sys.argv[5]); EXTRA = sys.argv[6:]
N = sp.symbols(f"n0:{T}"); m = sp.symbols(f"m0:{T}"); Ws, t = sp.symbols("W t"); loc = {f"n{i}": N[i] for i in range(T)}; loc["W"] = Ws
sub = {N[i]: 1 + m[i] for i in range(T)}
def nn(e): e = sp.expand(sp.sympify(e).subs(sub)); return e == 0 or all(c >= 0 for c in sp.Poly(e, *m, t).coeffs())
CORES = []
for k in pickle.load(open(SP, "rb"))["crit"]:
    _, fl_ = sp.factor_list(sp.expand(sp.sympify(k, locals=loc)))
    for f_, e_ in fl_:
        if not f_.has(Ws): continue
        P = sp.Poly(f_, Ws); c = P.all_coeffs()
        if c[0].could_extract_minus_sign(): P = -P; c = P.all_coeffs()
        if all(all(y > 0 for y in sp.Poly(sp.expand(x), *N).coeffs()) for x in c if x != 0): continue
        if c[0] == 1: CORES.append(sp.expand(P.as_expr()))
        else: print("non-monic core skipped:", P.as_expr())
CORES = list(dict.fromkeys(CORES))
POOL = list(dict.fromkeys([sp.expand(-sp.Poly(h, Ws).all_coeffs()[1]) for h in CORES] + [sp.expand(sp.sympify(e, locals=loc)) for e in EXTRA]))
VALID = {i: [L for L in POOL if nn(-h.subs(Ws, L))] for i, h in enumerate(CORES)}
LBS = list(dict.fromkeys([L for v in VALID.values() for L in v]))
print(f"{len(CORES)} cores (degrees {[sp.Poly(h, Ws).degree() for h in CORES]}), valid lower bounds per core {[len(v) for v in VALID.values()]}, {len(LBS)} in all", flush=True)
ctx = flint.fmpz_mpoly_ctx.get(tuple(f"m{i}" for i in range(T)) + ("t",), "lex"); G = ctx.gens(); tt = G[T]
ctxw = flint.fmpz_mpoly_ctx.get(tuple(f"m{i}" for i in range(T)) + ("w",), "lex"); GW = ctxw.gens()
NSF = {f"n{i}": 1 + G[i] for i in range(T)}; NSW = {f"n{i}": 1 + GW[i] for i in range(T)}; NSW["W"] = GW[T]
def fl(e, env):
    r = eval(str(e).replace("^", "**"), {}, dict(env)); return r if isinstance(r, flint.fmpz_mpoly) else r + 0 * list(env.values())[0]
LBF = [fl(L, NSF) + 0 * tt for L in LBS]; POW = [[1 + 0 * tt] for _ in LBF]
def pw(j, d):
    while len(POW[j]) <= d: POW[j].append(POW[j][-1] * (LBF[j] + tt))
    return POW[j][d]
def fast(k):
    P = fl(k, NSW); byd = {}
    for e, c in P.to_dict().items(): byd.setdefault(e[T], {})[tuple(e[:T]) + (0,)] = c
    C = {d: ctx.from_dict(v) for d, v in byd.items()}
    for j in range(len(LBF)):
        q = 0 * tt
        for d, cd in C.items(): q += cd * pw(j, d)
        if all(c >= 0 for c in q.coeffs()): return k, True
    return k, False
def dominated(g):
    """g monic of degree 1 or 2 in W: rho_g <= rho_h for some core h."""
    P = sp.Poly(g, Ws)
    if P.LC() != 1: return False
    if P.degree() == 1:
        K = -P.all_coeffs()[1]; return any(nn(-h.subs(Ws, K)) for h in CORES)
    if P.degree() == 2:
        Bg, Cg = -P.all_coeffs()[1], -P.all_coeffs()[2]
        Ls = [L for L in POOL + [Bg] if nn(-g.subs(Ws, L))]
        for h in CORES:
            if sp.Poly(h, Ws).degree() < 2: continue
            q, r = sp.div(sp.Poly(h, Ws), P); al = r.coeff_monomial(Ws); be = r.coeff_monomial(1)
            if not nn(-al): continue
            if any(nn(-(al * L + be)) for L in Ls): return True
    return False
def slow_one(g):
    if any(nn(g.subs(Ws, L + t)) for L in LBS): return True
    if dominated(g): return True
    for i, h in enumerate(CORES):
        if sp.Poly(g, Ws).degree() < sp.Poly(h, Ws).degree(): continue
        A, r = sp.div(sp.Poly(g, Ws), sp.Poly(h, Ws))
        for L in VALID[i]:
            if nn(A.as_expr().subs(Ws, L + t)) and nn(r.as_expr().subs(Ws, L + t)): return True
    return False
def slow(k):
    g = sp.expand(sp.sympify(k, locals=loc))
    if not g.has(Ws): return k, ("single" if nn(g) else None)
    if slow_one(g): return k, "single"
    c, fl_ = sp.factor_list(g); sign = 1 if c > 0 else -1
    for f_, e_ in fl_:
        if not f_.has(Ws):
            if nn(f_): continue
            if nn(-f_): sign *= (-1) ** e_; continue
            return k, None
        for s in (1, -1):
            ff = sp.expand(s * f_)
            if all(nn(x) for x in sp.Poly(ff, Ws).all_coeffs()) or slow_one(ff): sign *= s ** e_; break
        else: return k, None
    return k, ("factorwise" if sign > 0 else None)
if __name__ == "__main__":
    V = sorted(pickle.load(open(VP, "rb"))); t0 = time.time()
    with Pool(NP) as pool: left = [k for k, ok in pool.imap_unordered(fast, V, chunksize=200) if not ok]
    print(f"{len(V)} values: {len(V) - len(left)} by stage 1 ({time.time()-t0:.0f}s); {len(left)} to stage 2", flush=True)
    cnt = {}; rest = []
    with Pool(NP) as pool:
        for i, (k, r) in enumerate(pool.imap_unordered(slow, left, chunksize=5)):
            cnt[r] = cnt.get(r, 0) + 1
            if r is None: rest.append(k)
            if i % 500 == 0: print(i, cnt, f"{time.time()-t0:.0f}s", flush=True)
    print("stage 2:", cnt, f"({time.time()-t0:.0f}s)")
    for k in rest[:8]: print("  OPEN:", str(sp.factor(sp.sympify(k, locals=loc)))[:240])
    pickle.dump(dict(cores=[str(h) for h in CORES], lbs=[str(L) for L in LBS], rest=rest), open(VP.replace("_hullV.pkl", "_assignsafe3.pkl"), "wb"))
