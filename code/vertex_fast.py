"""Fast vertex test by cutting planes: m is a vertex of conv(support) iff some w strictly separates m from every
other support point.  Solve a small LP on an active set, verify over all points (integer dot products with w rounded
to a 1e-6 grid), add violators, repeat.  Returns True (vertex, exact witness), False (not a vertex), None (undecided)."""
import sys, random, numpy as np
from scipy.optimize import linprog
from coeffpoly import coeff_polys
from gencert2 import terms_cached, patterns
from gencert import MODULES


def is_vertex(E, a, rng, maxit=60):
    N, d = E.shape; m = E[a]
    act = set(rng.sample(range(N), min(3000, N - 1))); act.discard(a)
    for _ in range(maxit):
        idx = np.fromiter(act, int)
        D = E[idx] - m
        A = np.hstack([D, np.ones((len(idx), 1))])
        res = linprog(np.r_[np.zeros(d), -1], A_ub=A, b_ub=np.zeros(len(idx)), bounds=[(-1, 1)] * d + [(None, 1)], method="highs")
        if res.status != 0 or res.x[-1] <= 1e-9: return False
        wi = np.round(res.x[:d] * 10 ** 6).astype(np.int64)
        score = E @ wi; sm = score[a]
        viol = np.where(score >= sm)[0]; viol = viol[viol != a]
        if len(viol) == 0: return True
        act.update(int(v) for v in viol[np.argsort(-score[viol])][:800])
    return None


if __name__ == "__main__":
    name = sys.argv[1]; nsample = int(sys.argv[2])
    conv = MODULES[name]; terms, rank, species = terms_cached(conv, ()); rng = random.Random(1)
    tot_t = tot_nv = tot_unk = 0
    for sigma, rays in patterns(conv):
        poly = coeff_polys(conv, sigma, rays, terms, rank, species)
        supp = [m for m, d in poly.items() if any(v for v in d.values())]
        vars_ = sorted({v for m in supp for v, _ in m}); ix = {v: i for i, v in enumerate(vars_)}
        E = np.zeros((len(supp), len(vars_)), dtype=np.int64)
        for a, m in enumerate(supp):
            for v, e in m: E[a, ix[v]] = e
        neg = [a for a, m in enumerate(supp) if any(v < 0 for v in poly[m].values())]
        test = neg if len(neg) <= nsample else rng.sample(neg, nsample)
        res = [is_vertex(E, a, rng) for a in test]
        nv = sum(1 for r in res if r is False); unk = sum(1 for r in res if r is None)
        tot_t += len(test); tot_nv += nv; tot_unk += unk
        print(f"{name} sigma {sigma}: support {len(supp)}, negative-capable {len(neg)}, tested {len(test)}, NOT vertices {nv}, undecided {unk}", flush=True)
    print(f"== {name}: tested {tot_t}, not vertices {tot_nv}, undecided {tot_unk}", flush=True)
