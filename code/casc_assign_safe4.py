"""Recursive certificate for leftover values: cert(g) means g >= 0 for all W >= W* = max root of the cores.
cert(g): (i) g(L + t) >= 0 coefficientwise for a valid lower bound L; (ii) g monic of degree 1 or 2 dominated by a core
(casc_assign_safe3.dominated); (iii) all W-coefficients of g nonnegative coefficientwise (g >= 0 for W >= 0);
(iv) g = A h + r for a core h with deg h <= deg g, and cert(A), cert(r) (r = 0 allowed), depth <= 3;
(v) factor by factor with signs.  Usage: casc_assign_safe4.py T formulas.pkl hullV.pkl scan.pkl NP open.pkl [extra L ...]"""
import sys, pickle, time
OPEN = sys.argv[6]; sys.argv = sys.argv[:6] + sys.argv[7:]
exec(open("casc_assign_safe3.py").read().split("if __name__")[0])
def poscoef(g):
    return all(nn(c) for c in sp.Poly(g, Ws).all_coeffs())
def cert(g, depth=0):
    g = sp.expand(g)
    if g == 0: return True
    if not g.has(Ws): return nn(g)
    if poscoef(g): return True
    if sp.Poly(g, Ws).LC().could_extract_minus_sign(): return False
    if any(nn(g.subs(Ws, L + t)) for L in LBS): return True
    P = sp.Poly(g, Ws)
    if P.degree() <= 2 and P.LC() == 1 and dominated(g): return True
    if depth >= 3: return False
    for h in CORES:
        dh = sp.Poly(h, Ws).degree()
        if dh > P.degree(): continue
        A, r = sp.div(P, sp.Poly(h, Ws))
        if cert(A.as_expr(), depth + 1) and cert(r.as_expr(), depth + 1): return True
    return False
def work(k):
    g = sp.expand(sp.sympify(k, locals=loc))
    if cert(g): return k, "single"
    c, fl_ = sp.factor_list(g); sign = 1 if c > 0 else -1
    for f_, e_ in fl_:
        if not f_.has(Ws):
            if nn(f_): continue
            if nn(-f_): sign *= (-1) ** e_; continue
            return k, None
        for s in (1, -1):
            if cert(s * f_): sign *= s ** e_; break
        else: return k, None
    return k, ("factorwise" if sign > 0 else None)
if __name__ == "__main__":
    left = pickle.load(open(OPEN, "rb"))["rest"]; t0 = time.time(); cnt = {}; rest = []
    print(f"{len(left)} open values", flush=True)
    with Pool(NP) as pool:
        for k, r in pool.imap_unordered(work, left, chunksize=1):
            cnt[r] = cnt.get(r, 0) + 1
            if r is None: rest.append(k)
    print("result:", cnt, f"{time.time()-t0:.0f}s")
    for k in rest[:10]: print("  OPEN:", str(sp.factor(sp.sympify(k, locals=loc)))[:240])
    pickle.dump(dict(rest=rest), open(OPEN.replace(".pkl", "_c.pkl"), "wb"))
