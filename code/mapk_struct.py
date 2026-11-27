import sys, itertools, numpy as np
from collections import defaultdict, Counter
sys.argv = ["hunt2.py", "MAPK", "none", "0"]
exec(open("hunt2.py").read().split('if stage == "core":')[0])
n = crn.Sp; kk = L.shape[0]
Us = [U for U in itertools.combinations(range(n), kk) if abs(np.linalg.det(L[:, list(U)])) > 1e-9]
ix = {s: i for i, s in enumerate(sp)}; groups = {}
for s in sp:
    if ":" in s: groups.setdefault(s.split(":")[0], []).append(ix[s])
enz = {ix[E]: g for E, g in groups.items()}
contrib = defaultdict(set)
for t, U in enumerate(Us):
    terms = [()]
    for s in U:
        opts = [(("u_" + sp[s]),)] + [(sp[c],) for c in enz[s]] if s in enz else [(sp[s],)]
        terms = [tm + o for tm in terms for o in opts]
    for tm in terms: contrib[tuple(sorted(tm))].add(t)
print("distribution of #U-terms per monomial:", sorted(Counter(len(v) for v in contrib.values()).items()))
# tier assignment of species
tier = {}
for s in sp:
    base = s.split(":")[-1] if ":" in s else s
    tier[s] = 1 if base in ("KKK", "KKKp", "E1", "E2") or s in ("E1:KKK", "E2:KKKp") else (2 if base in ("KK", "KKp", "KKpp", "P2") else 3)
print({s: tier[s] for s in sp})
from scipy.linalg import null_space
rng = np.random.default_rng(3)
for t in range(3):
    J = crn.ker @ rng.normal(0, 1, k); a = np.abs(J) + np.exp(rng.normal(0, 2, crn.R)); f, b = (a + J) / 2, (a - J) / 2
    Nn = crn.S @ (f[:, None] * crn.nu_p.T - b[:, None] * crn.nu_m.T)
    Z = null_space(Nn)
    t1 = [ix[s] for s in sp if tier[s] == 1]; t12 = [ix[s] for s in sp if tier[s] <= 2]
    print("null dim", Z.shape[1], "| vanishing on tier 1:", null_space(Z[t1]).shape[1], "| vanishing on tiers 1-2:", null_space(Z[t12]).shape[1])
