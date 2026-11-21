"""Builder for closed enzymatic mass-action networks (all steps reversible) and adversarial tools (CMA-ES).
A conversion (E, S, P) adds  S + E <-> E:S  and  E:S <-> P + E."""
import itertools
import numpy as np
import cma
from scipy.optimize import linprog
from crn import CRN
from stability import admissible_param, stabilise, max_re
from crn_partial import hidden_thomson


def build(conversions):
    species = []
    def add(s):
        if s not in species: species.append(s)
    for E, S, P in conversions:
        add(S); add(P); add(E); add(f"{E}:{S}")
    ix = {s: i for i, s in enumerate(species)}
    rx = []
    for E, S, P in conversions:
        C = f"{E}:{S}"
        rx.append(({S: 1, E: 1}, {C: 1}))
        rx.append(({C: 1}, {P: 1, E: 1}))
    nu_p = np.zeros((len(species), len(rx))); nu_m = np.zeros((len(species), len(rx)))
    for r, (lhs, rhs) in enumerate(rx):
        for s, c in lhs.items(): nu_p[ix[s], r] += c
        for s, c in rhs.items(): nu_m[ix[s], r] += c
    return CRN(nu_p, nu_m), species


def autocat_cores_upto(nu_p, nu_m, kmax=6):
    """BLN autocatalytic cores with |M| <= kmax (prefilter: every species of M must be net-produced by some
    autonomous oriented reaction)."""
    Sp, R = nu_p.shape; S = nu_m - nu_p; cores = []
    for k in range(1, kmax + 1):
        for M in itertools.combinations(range(Sp), k):
            Mi = list(M); cols = []
            for r in range(R):
                for sgn, reac, prod in ((+1, nu_p[:, r], nu_m[:, r]), (-1, nu_m[:, r], nu_p[:, r])):
                    if reac[Mi].sum() > 0 and prod[Mi].sum() > 0:
                        cols.append(sgn * S[Mi, r])
            if not cols: continue
            A = np.array(cols).T
            if np.any(A.max(1) <= 0): continue
            res = linprog(np.zeros(A.shape[1]), A_ub=-A, b_ub=-np.ones(len(Mi)), bounds=[(0, None)] * A.shape[1], method="highs")
            if res.status == 0: cores.append(M)
    return cores


def cma_max(f, dim, sigma0=1.5, restarts=4, budget=20000, seed=0):
    best = -np.inf; bx = None
    for r in range(restarts):
        es = cma.CMAEvolutionStrategy(np.random.default_rng(seed + r).normal(0, 1, dim), sigma0,
                                      {"maxfevals": budget, "verbose": -9, "seed": seed + r + 1, "tolfun": 1e-13})
        while not es.stop():
            X = es.ask()
            es.tell(X, [-f(x) for x in X])
        if -es.result.fbest > best:
            best, bx = -es.result.fbest, es.result.xbest
    return best, bx


def generic_obj(crn):
    k = crn.ker.shape[1]
    def f(p):
        J = crn.ker @ p[:k]; a = np.abs(J) + np.exp(np.clip(p[k:k + crn.R], -8, 8))
        x = np.exp(np.clip(p[k + crn.R:], -10, 10))
        v = max_re(crn, J, a, x)
        return v if np.isfinite(v) else -1.0
    return f, k + crn.R + crn.Sp


def saturating_point(crn, p, X=None):
    k = crn.ker.shape[1]
    J = crn.ker @ p[:k]; a = np.abs(J) + np.exp(np.clip(p[k:k + crn.R], -8, 8))
    if X is None or X.all():
        d = 0.5 * ((crn.nu_p + crn.nu_m) * (J ** 2 / a)[None, :]).sum(1)
    else:
        if np.all(np.abs(J[X]) < 1e-9): return None
        try:
            v, RY, Pi, d = hidden_thomson(crn, J, a, X)
        except AssertionError:
            return None
    param, nz = admissible_param(crn, d)
    if param is None: return None
    B, nu0 = param; l = B @ nu0
    x = np.ones(crn.Sp); x[nz] = d[nz] / l[nz]
    return J, a, d, param, nz, x


def saturating_obj(crn, X=None):
    k = crn.ker.shape[1]
    def f(p):
        o = saturating_point(crn, p, X)
        if o is None: return -1.0
        v = max_re(crn, o[0], o[1], o[5])
        return v if np.isfinite(v) else -1.0
    return f, k + crn.R
