"""Doubly reversed states for all (n_up, n_down): Newton-vertex test of the target monomial at the vertex combo V*.

V*: upstream rungs all (Delta, alpha, beta) = (-1,-1,-2)  -> a_i = -i, p_i = -i-1, q_i = -i-2, kappa = -n;
    downstream rung 0 (-1,0,-2), rungs k >= 1 (-1,-1,-2) -> b_k = -k, pb_0 = 0, pb_k = -k-1 (k>=1), qb_k = -k-2.
Target T = x_A0 * x_E1:A_{n-1} * x_K:B0 * x_P:B_m with coefficient c_rr(W) (rr_symbolic.py).
Support = all concentration monomials whose universal coefficient (univ_formulas.pkl) is a nonzero polynomial in W at V*.
LP: maximise delta s.t. <w, T - M> >= delta for every other support monomial M, |w_i| <= 1.
Since x is free (rate constants follow from fluxes and x), delta > 0 => states with -det < 0 at every W < W_rr."""
import sys, pickle, itertools, numpy as np, sympy as sp
from scipy.optimize import linprog
from univ_coef import W, kap, pos

def positions(n, m):
    P = {"kappa": -n}
    for i in range(n): P[("A", i)] = -i; P[("EA", i)] = -i - 1; P[("PA", i)] = -i - 2
    for k in range(m + 1): P[("B", k)] = -k
    for k in range(m): P[("KB", k)] = 0 if k == 0 else -k - 1; P[("PB", k)] = -k - 2
    return P

RANGE = lambda n, m: {"A": range(n), "EA": range(n), "PA": range(n), "B": range(m + 1), "KB": range(m), "PB": range(m)}

def support(n, m, F):
    P = positions(n, m); R = RANGE(n, m); sup = {}
    for pat, cstr in F:
        labs = sorted({v for v in pat if isinstance(v, tuple)}, key=str)
        loc = {"W": W, "kappa": kap}; loc.update({str(pos(v)): pos(v) for v in labs})
        c = sp.sympify(cstr, locals=loc)
        f = sp.lambdify([kap] + [pos(v) for v in labs], sp.Poly(c, W).all_coeffs(), "math") if labs else None
        for idx in itertools.product(*[R[v[0]] for v in labs]):
            asg = dict(zip(labs, idx))
            if len(set(asg.items())) and len({(v[0], i) for v, i in asg.items()}) < len(labs): continue   # distinct species
            vals = f(P["kappa"], *[P[(v[0], asg[v])] for v in labs]) if labs else sp.Poly(c, W).all_coeffs()
            if all(abs(float(x)) < 1e-12 for x in vals): continue
            mono = tuple(sorted(((v[0], asg[v]) if isinstance(v, tuple) else (v, 0)) for v in pat))
            sup[mono] = tuple(float(x) for x in vals)
    return sup

def vertex_lp(n, m, F, verbose=False):
    sup = support(n, m, F)
    T = tuple(sorted([("A", 0), ("EA", n - 1), ("KB", 0), ("PB", m - 1)]))
    assert T in sup, "target not in support"
    vars_ = sorted({s for mono in sup for s in mono}); vi = {v: i for i, v in enumerate(vars_)}
    def vec(mono):
        x = np.zeros(len(vars_))
        for s in mono: x[vi[s]] += 1
        return x
    tv = vec(T); others = [mo for mo in sup if mo != T]
    A = np.array([-(tv - vec(mo)) for mo in others]); A = np.hstack([A, np.ones((len(others), 1))])
    c = np.zeros(len(vars_) + 1); c[-1] = -1
    res = linprog(c, A_ub=A, b_ub=np.zeros(len(others)), bounds=[(-1, 1)] * len(vars_) + [(None, 1)], method="highs")
    delta = -res.fun
    if verbose:
        print(f"({n},{m}): support {len(sup)} monomials, coefficient of T = {sup[T]}; LP margin delta = {delta:.4f}")
    return delta, dict(zip(vars_, res.x[:-1])), sup

if __name__ == "__main__":
    F = pickle.load(open("univ_formulas.pkl", "rb"))
    for spec in sys.argv[1:]:
        n, m = map(int, spec.split(","))
        d, w, sup = vertex_lp(n, m, F, verbose=True)
