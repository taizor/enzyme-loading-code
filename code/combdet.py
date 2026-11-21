"""Exact core determinant of a mass-action network, combinatorially:
   e_r(M) = sum_{|T|=r} det M[T,T],  M = S K,  K = (F nu+^T - B nu-^T) X^{-1}
          = sum_{T, R'} det S[T,R'] * det G[R',T] / prod_{s in T} x_s,      G = F nu+^T - B nu-^T
   det G[R',T] = sum over per-row choices c_r in {f, b} of (prod_r w_r) det(choice matrix)   (row multilinearity).
Returns a dict: (frozenset of (r,'f'|'b') choices, tuple of species NOT in T) -> integer coefficient,
i.e. e_r * prod_s x_s = sum coeff * prod_{(r,c)} c_r * prod_{s not in T} x_s."""
import itertools
import numpy as np
from collections import defaultdict


def core_det_terms(nu_p, nu_m, rank=None, verbose=False, irreversible=False):
    S = (nu_m - nu_p).astype(int); n, R = S.shape
    if rank is None: rank = np.linalg.matrix_rank(S)
    Pp = nu_p.T.astype(float); Pm = nu_m.T.astype(float)     # R x n
    out = defaultdict(int)
    cnt = 0
    for T in itertools.combinations(range(n), rank):
        ST = S[list(T), :].astype(float)
        if np.linalg.matrix_rank(ST) < rank: continue
        comp = tuple(s for s in range(n) if s not in T)
        for Rp in itertools.combinations(range(R), rank):
            dS = np.linalg.det(ST[:, list(Rp)])
            if abs(dS) < 0.5: continue
            dS = int(round(dS))
            # rows of G restricted to columns T
            Fp = Pp[np.ix_(Rp, T)]; Fm = Pm[np.ix_(Rp, T)]
            # enumerate choices only over rows where both options are nonzero; zero rows kill the det
            opts = []
            ok = True
            for i in range(rank):
                o = []
                if Fp[i].any(): o.append(("f", Fp[i]))
                if Fm[i].any() and not irreversible: o.append(("b", -Fm[i]))
                if not o: ok = False; break
                opts.append(o)
            if not ok: continue
            for choice in itertools.product(*opts):
                Mc = np.array([c[1] for c in choice])
                d = np.linalg.det(Mc)
                if abs(d) < 0.5: continue
                key = (frozenset((Rp[i], choice[i][0]) for i in range(rank)), comp)
                out[key] += dS * int(round(d))
                cnt += 1
    return {k: v for k, v in out.items() if v != 0}, rank


def to_sympy(terms, species, R):
    import sympy as sp
    X = [sp.Symbol(s.replace(":", "_"), positive=True) for s in species]
    f = sp.symbols(f"f0:{R}", positive=True); b = sp.symbols(f"b0:{R}", positive=True)
    expr = 0
    for (ch, comp), c in terms.items():
        m = sp.Integer(c)
        for r, kind in ch: m *= f[r] if kind == "f" else b[r]
        for s in comp: m *= X[s]
        expr += m
    return expr, X, f, b


if __name__ == "__main__":
    import sys, time, pickle
    from enzymatic import build
    from lyap_check import nets
    t0 = time.time()
    crn, sp_ = build(nets["dual futile cycle"])
    terms, rank = core_det_terms(crn.nu_p, crn.nu_m)
    print("dual futile: rank", rank, "terms", len(terms), f"({time.time()-t0:.1f}s)")
    import sympy as sp
    expr, X, f, b = to_sympy(terms, sp_, crn.R)
    _, total, _ = pickle.load(open("rev_dual_det.pkl", "rb"))
    # compare with the previous computation (same variable names: S0 S1 E ES0 S2 ES1 F FS2 FS1 vs E_S0 ...)
    ren = {sp.Symbol(s.replace(":", "_"), positive=True): sp.Symbol(nm, positive=True)
           for s, nm in zip(sp_, ["S0", "S1", "E", "ES0", "S2", "ES1", "F", "FS2", "FS1"])}
    print("matches previous Cauchy-Binet/sympy result:", sp.expand(expr.subs(ren) - total) == 0)
