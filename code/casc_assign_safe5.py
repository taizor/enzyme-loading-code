"""Leftover values: per-factor candidate points U built from the factor itself (U = a_{d-1}(f) + c, c in a small list),
accepted if f(U + t) >= 0 coefficientwise (so the largest root of f is <= U) and -h(U) >= 0 coefficientwise for some core h
(so U <= W*).  Usage: casc_assign_safe5.py T formulas.pkl hullV.pkl scan.pkl NP open.pkl"""
import sys, pickle, time
OPEN = sys.argv[6]; sys.argv = sys.argv[:6]
exec(open("casc_assign_safe3.py").read().split("if __name__")[0])
OFFS = [0, 1, 2, -1, -2] + [x for x in N] + [-x for x in N] + [x + 1 for x in N] + [-(x + 1) for x in N]
def upper_ok(f):
    P = sp.Poly(f, Ws)
    if P.LC() != 1: return False
    if P.degree() == 0: return nn(f)
    a = -P.all_coeffs()[1]
    for c in OFFS:
        U = sp.expand(a + c)
        if nn(f.subs(Ws, U + t)) and any(nn(-h.subs(Ws, U)) for h in CORES): return True
    return False
def work(k):
    g = sp.expand(sp.sympify(k, locals=loc)); c, fl_ = sp.factor_list(g); sign = 1 if c > 0 else -1
    for f_, e_ in fl_:
        if not f_.has(Ws):
            if nn(f_): continue
            if nn(-f_): sign *= (-1) ** e_; continue
            return k, None
        cs = sp.Poly(f_, Ws).all_coeffs()
        s = -1 if cs[0].could_extract_minus_sign() else 1; ff = sp.expand(s * f_)
        if all(nn(x) for x in sp.Poly(ff, Ws).all_coeffs()) or upper_ok(ff): sign *= s ** e_; continue
        return k, None
    return k, ("factorwise" if sign > 0 else None)
if __name__ == "__main__":
    left = pickle.load(open(OPEN, "rb"))["rest"]; t0 = time.time(); cnt = {}; rest = []
    with Pool(NP) as pool:
        for k, r in pool.imap_unordered(work, left, chunksize=1):
            cnt[r] = cnt.get(r, 0) + 1
            if r is None: rest.append(k)
    print("result:", cnt, f"{time.time()-t0:.0f}s")
    for k in rest[:10]: print("  OPEN:", str(sp.factor(sp.sympify(k, locals=loc)))[:200])
    pickle.dump(dict(rest=rest), open(OPEN.replace(".pkl", "_d.pkl"), "wb"))
