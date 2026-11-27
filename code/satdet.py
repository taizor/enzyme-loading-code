"""Scale-free determinant test of privileged stability:
minimise the normalised core determinant  D = sum c_t m_t / sum |c_t| m_t  (sign-adjusted: D > 0 is the stable sign)
over precision-saturating states x = d / ell (full observation, adversary picks ell = sum_F c_F ell^F) and,
for comparison, over generic steady states.  D < 0  <=>  odd number of real positive eigenvalues (unstable)."""
import sys, pickle, os, time
import numpy as np, cma
from combdet import core_det_terms
from famlaws import build_ext, family_laws, demand
from poscheck import futile


def det_evaluator(crn, cache=None):
    if cache and os.path.exists(cache):
        terms, rank = pickle.load(open(cache, "rb"))
    else:
        terms, rank = core_det_terms(crn.nu_p, crn.nu_m)
        if cache: pickle.dump((terms, rank), open(cache, "wb"))
    R, n = crn.R, crn.Sp
    T = len(terms)
    A = np.zeros((T, 2 * R + n)); c = np.zeros(T)
    for t, ((ch, comp), v) in enumerate(terms.items()):
        for r, kind in ch: A[t, r if kind == "f" else R + r] += 1
        for s in comp: A[t, 2 * R + s] += 1
        c[t] = (-1) ** rank * v
    def D(f, b, x):
        lv = np.r_[np.log(f), np.log(np.maximum(b, 1e-300)), np.log(x)]
        e = A @ lv; e -= e.max(); m = np.exp(e)
        return (c @ m) / (np.abs(c) @ m)
    return D, T


if __name__ == "__main__":
    nsite = int(sys.argv[1]); mode = sys.argv[2]; seed = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    conv, rung = futile(nsite)
    crn, species = build_ext(conv)
    t0 = time.time()
    D, T = det_evaluator(crn, cache=f"coredet_{nsite}site.pkl")
    print(f"{nsite}-site: core determinant with {T} terms ({time.time()-t0:.0f}s)", flush=True)
    k = crn.ker.shape[1]; L, r, kL = family_laws(crn)
    def fl(p):
        J = crn.ker @ p[:k]; a = np.abs(J) + np.exp(np.clip(p[k:k + crn.R], -8, 8)); return J, a, (a + J) / 2, (a - J) / 2
    if mode == "sat":
        def obj(p):
            J, a, f, b = fl(p); x = demand(crn, J, a) / (L.T @ np.exp(np.clip(p[k + crn.R:], -8, 8)))
            return D(f, b, x)
        dim = k + crn.R + L.shape[0]
    else:
        def obj(p):
            J, a, f, b = fl(p); return D(f, b, np.exp(np.clip(p[k + crn.R:], -10, 10)))
        dim = k + crn.R + crn.Sp
    best = np.inf
    for rs in range(5):
        es = cma.CMAEvolutionStrategy(np.random.default_rng(seed + rs).normal(0, 1, dim), 1.5,
                                      {"maxfevals": 20000, "verbose": -9, "seed": seed + rs + 1})
        while not es.stop():
            Z = es.ask(); es.tell(Z, [obj(z) for z in Z])
        if es.result.fbest < best: best, bz = es.result.fbest, es.result.xbest
    np.save(f"satdet_{nsite}site_{mode}.npy", bz)
    print(f"{nsite}-site, {mode}: min normalised core determinant {best:+.5f}  "
          f"({'WRONG SIGN -> real unstable eigenvalue' if best < -1e-9 else 'stable sign everywhere found'})", flush=True)
