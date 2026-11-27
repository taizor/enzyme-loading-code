"""Adversarial check of the tightest coefficients of the MAPK half-saturation polynomial."""
import sys, os, itertools, pickle, numpy as np, cma
from collections import defaultdict
NET = sys.argv[1]
sys.argv = ["hunt2.py", NET, "none", "0"]
exec(open("hunt2.py").read().split('if stage == "core":')[0])
n = crn.Sp; r = np.linalg.matrix_rank(crn.S); kk = L.shape[0]
Us = []; dl = []
for U in itertools.combinations(range(n), kk):
    v = np.linalg.det(L[:, list(U)])
    if abs(v) > 1e-9: Us.append(U); dl.append(round(v))
Us = np.array(Us); dl = np.array(dl, float)
ix = {s: i for i, s in enumerate(sp)}; groups = {}
for s in sp:
    if ":" in s: groups.setdefault(s.split(":")[0], []).append(ix[s])
enz = {ix[E]: g for E, g in groups.items()}
contrib = defaultdict(lambda: defaultdict(int))     # monomial -> {U index: multiplicity}
for t, U in enumerate(Us):
    terms = [()]
    for s in U:
        opts = [(("u_" + sp[s]),)] + [(sp[c],) for c in enz[s]] if s in enz else [(sp[s],)]
        terms = [tm + o for tm in terms for o in opts]
    for tm in terms: contrib[tuple(sorted(tm))][t] += 1
tight = pickle.load(open(f"tight_{NET}.pkl", "rb"))[:int(os.environ.get("NT", "8"))]
def coef_of(p, key):
    J = crn.ker @ (np.clip(p[:k], -30, 30)); a = np.abs(J) + np.exp(np.clip(p[k:k + crn.R], -12, 12)); f, b = (a + J) / 2, (a - J) / 2
    Kt = f[:, None] * crn.nu_p.T - b[:, None] * crn.nu_m.T; Nn = crn.S @ Kt
    Rt = np.linalg.svd(Nn)[2][-kk:, :].T
    idx = np.array(list(contrib[key].keys())); mult = np.array(list(contrib[key].values()), float)
    w = dl[idx] * np.linalg.det(Rt[Us[idx], :]) * mult
    wall = dl * np.linalg.det(Rt[Us, :])
    s1, _ = np.linalg.slogdet(crn.Q.T @ Nn @ crn.Q)
    sk = np.sign(s1) * np.sign(wall.sum()) * (-1) ** r
    return sk * w.sum() / np.abs(w).sum()
for key in tight:
    best = np.inf
    for rs in range(3):
        es = cma.CMAEvolutionStrategy(np.random.default_rng(rs).normal(0, 1, k + crn.R), 2.0, {"maxfevals": 4000, "verbose": -9, "seed": rs + 1})
        while not es.stop():
            Z = es.ask(); es.tell(Z, [coef_of(z, key) for z in Z])
        best = min(best, es.result.fbest)
    print(f"  min relative coefficient {best:+.3e}  for {key}  ({len(contrib[key])} U-terms)", flush=True)
