"""Safe side for the 4-tier single-phosphatase cascade with candidate set H1, H2, H4, H5, H6 (linear) and Q3 (quadratic, formula
4141): each vertex value g must be >= 0 at W_c = max(H's, R3).  Tests (exact, all sizes n_i >= 1):
 single linear bound W = H + t (and W = R3-type via Q3 division with nonneg quotient/remainder), then factorwise signs.
Usage: casc_T4_safe.py  (prints remaining vertex values)"""
import sys, pickle, sympy as sp
from multiprocessing import Pool
W, t = sp.symbols("W t"); n = sp.symbols("n0:4", positive=True); n0, n1, n2, n3 = n; m = sp.symbols("m0:4")
H = {"H1": (n3 + 1) * ((n2 + 1) * ((n0 + 2) * n1 + 1) - 2), "H2": n3 * ((n0 + 2) * (n1 + 1) * (n2 + 1) - 2 * n2) - 1,
     "H4": (n3 + 1) * (n2 * ((n0 + 2) * (n1 + 1) - 2) - 1), "H5": (n3 + 1) * (n2 * ((n0 + 2) * n1 + 2) - 1),
     "H6": n3 * ((n0 + 2) * n1 * (n2 + 1) + 2 * n2) - 1}
loc = {str(x): x for x in n}; loc["W"] = W
V = pickle.load(open("casc_T4_PPPP_hullV.pkl", "rb"))
Q3 = [sp.sympify(g, locals=loc) for g, ids in V.items() if 4141 in ids and sp.Poly(sp.sympify(g, locals=loc), W).degree() == 2][0]
shift = {n[i]: 1 + m[i] for i in range(4)}
def nonneg(e, vs): return all(c >= 0 for c in sp.Poly(sp.expand(e), *vs).coeffs())
def sign_of(f):
    for sg in (1, -1):
        for F in H.values():
            if nonneg((sg * f).subs(W, F + t).subs(shift), [t, *m]): return sg
    for sg in (1, -1):
        A, r = sp.div(sp.Poly(sg * f, W), sp.Poly(Q3, W))
        if nonneg(A.as_expr().subs(shift), [W, *m]) and nonneg(r.as_expr().subs(shift), [W, *m]): return sg
    return None
def work(gs):
    g = sp.sympify(gs, locals=loc)
    for nm, F in H.items():
        if nonneg(g.subs(W, F + t).subs(shift), [t, *m]): return gs, nm
    s = sign_of(g)
    if s == 1: return gs, "Q3/single"
    c0, fl = sp.factor_list(g); sg = 1 if c0 > 0 else -1
    for f, e in fl:
        s = sign_of(f)
        if s is None: return gs, None
        sg *= s ** e
    return gs, ("factorwise" if sg > 0 else None)
if __name__ == "__main__":
    keys = list(V); cnt = {}; rest = []
    with Pool(2) as pool:
        for i, (gs, how) in enumerate(pool.imap_unordered(work, keys, chunksize=20)):
            cnt[how] = cnt.get(how, 0) + 1
            if how is None: rest.append(gs)
            if i % 2000 == 0: print(i, cnt, flush=True)
    print(f"{len(keys)} vertex values: {cnt}")
    for gs in rest[:30]: print("   ", sp.factor(sp.sympify(gs, locals=loc)), V[gs][:3])
    pickle.dump(rest, open("casc_T4_PPPP_rest.pkl", "wb"))
