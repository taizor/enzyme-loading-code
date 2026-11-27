"""Exact safe-side test with critical cores of any degree (monic in W after sign normalisation).
Lower bounds: L is a valid lower bound for a core h (monic) if -h(L) has nonnegative coefficients in m = n - 1 (then h has a
root >= L, so L <= W*).  Candidate L: every linear core K, and for every core h = W^d - a_{d-1} W^{d-1} - ... the value a_{d-1},
plus the extra expressions given on the command line.
Stage 1: g(L + t) >= 0 coefficientwise for some valid L.  Stage 2: g = A h + r with A, r >= 0 coefficientwise at W = L_h + t
for a valid lower bound L_h of the core h (then g >= 0 for W >= largest root of h).  Stage 3: factor by factor.
Usage: casc_assign_safe2.py T formulas.pkl hullV.pkl scan.pkl [nproc] [extra L expressions ...]"""
import sys, pickle, time, flint, sympy as sp
from multiprocessing import Pool
T = int(sys.argv[1]); VP = sys.argv[3]; SP = sys.argv[4]; NP = int(sys.argv[5]) if len(sys.argv) > 5 else 2; EXTRA = sys.argv[6:]
N = sp.symbols(f"n0:{T}"); m = sp.symbols(f"m0:{T}"); Ws, t = sp.symbols("W t"); loc = {f"n{i}": N[i] for i in range(T)}; loc["W"] = Ws
sub = {N[i]: 1 + m[i] for i in range(T)}
def nn(e): e = sp.expand(e.subs(sub)); return e == 0 or all(c >= 0 for c in sp.Poly(e, *m, t).coeffs())
CORES = []
for k in pickle.load(open(SP, "rb"))["crit"]:
    _, fl_ = sp.factor_list(sp.expand(sp.sympify(k, locals=loc)))
    for f_, e_ in fl_:
        if not f_.has(Ws): continue
        P = sp.Poly(f_, Ws); c = P.all_coeffs()
        if c[0].could_extract_minus_sign(): P = -P; c = P.all_coeffs()
        if all(all(y > 0 for y in sp.Poly(sp.expand(x), *N).coeffs()) for x in c if x != 0): continue
        if c[0] != 1: print("non-monic core skipped:", sp.factor(P.as_expr())); continue
        CORES.append(sp.expand(P.as_expr()))
CORES = list(dict.fromkeys(CORES))
POOL = []
for h in CORES:
    c = sp.Poly(h, Ws).all_coeffs(); POOL.append(sp.expand(-c[1]))
POOL += [sp.sympify(e, locals=loc) for e in EXTRA]; POOL = list(dict.fromkeys(POOL))
VALID = {}   # core index -> list of valid lower bounds
for i, h in enumerate(CORES):
    VALID[i] = [L for L in POOL if nn(-h.subs(Ws, L))]
LBS = list(dict.fromkeys([L for v in VALID.values() for L in v]))
for i, h in enumerate(CORES): print(f"core {i} (deg {sp.Poly(h, Ws).degree()}): {len(VALID[i])} valid lower bounds", flush=True)
print(f"{len(CORES)} cores, {len(LBS)} usable lower bounds", flush=True)
def stage12(g):
    if any(nn(g.subs(Ws, L + t)) for L in LBS): return True
    for i, h in enumerate(CORES):
        if sp.Poly(g, Ws).degree() < sp.Poly(h, Ws).degree(): continue
        A, r = sp.div(sp.Poly(g, Ws), sp.Poly(h, Ws))
        for L in VALID[i]:
            if nn(A.as_expr().subs(Ws, L + t)) and nn(r.as_expr().subs(Ws, L + t)): return True
    return False
def work(k):
    g = sp.expand(sp.sympify(k, locals=loc))
    if stage12(g): return k, "single"
    c, fl_ = sp.factor_list(g); sign = 1 if c > 0 else -1
    for f_, e_ in fl_:
        if not f_.has(Ws):
            if nn(f_): continue
            if nn(-f_): sign *= (-1) ** e_; continue
            return k, None
        for s in (1, -1):
            if stage12(sp.expand(s * f_)): sign *= s ** e_; break
        else: return k, None
    return k, ("factorwise" if sign > 0 else None)
if __name__ == "__main__":
    V = pickle.load(open(VP, "rb")); keys = sorted(V); t0 = time.time()
    # quick pass with the old fast flint test results if available
    try:
        old = pickle.load(open(VP.replace("_hullV.pkl", "_assignsafe.pkl"), "rb")); todo = old["rest"]
    except Exception: todo = keys
    print(f"{len(todo)} values to test", flush=True)
    cnt = {}; rest = []
    with Pool(NP) as pool:
        for i, (k, r) in enumerate(pool.imap_unordered(work, todo, chunksize=50)):
            cnt[r] = cnt.get(r, 0) + 1
            if r is None: rest.append(k)
            if i % 5000 == 0: print(i, f"{time.time()-t0:.0f}s", flush=True)
    print(cnt, f"({time.time()-t0:.0f}s)")
    for k in rest[:8]: print("  OPEN:", str(sp.factor(sp.sympify(k, locals=loc)))[:240])
    pickle.dump(dict(cores=[str(h) for h in CORES], valid={i: [str(L) for L in v] for i, v in VALID.items()}, rest=rest), open(VP.replace("_hullV.pkl", "_assignsafe2.pkl"), "wb"))
