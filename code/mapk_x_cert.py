"""Exact-in-x certificate structure for the 3-tier MAPK cascade via Theorem 14:
   (-1)^r e_r(M) prod x = kappa * sum_U detL[:,U] detRt[U,:] x^U   (|U| = 7, 6284 sets)
Substitute x_E = u_E + sum_{C in E} x_C for every enzyme (half-saturation) and collect monomials in (x, u).
For many random reversible rate sets (all flux-sign patterns), record the sign of every resulting coefficient
relative to the stable sign.  If every coefficient has the stable sign for all rates, loading <= 1 => det-stable."""
import sys, itertools, numpy as np
from collections import defaultdict
NET = sys.argv[1] if len(sys.argv) > 1 else "MAPK"
sys.argv = ["hunt2.py", NET, "none", "0"]
exec(open("hunt2.py").read().split('if stage == "core":')[0])
rng = np.random.default_rng(int(__import__("os").environ.get("SEED", "1")))
NS = int(__import__("os").environ.get("NS", "300"))
n = crn.Sp; r = np.linalg.matrix_rank(crn.S); kk = L.shape[0]
Us = []; dl = []
for U in itertools.combinations(range(n), kk):
    v = np.linalg.det(L[:, list(U)])
    if abs(v) > 1e-9: Us.append(U); dl.append(round(v))
Us = np.array(Us); dl = np.array(dl, float)
ix = {s: i for i, s in enumerate(sp)}
groups = {}
for s in sp:
    if ":" in s: groups.setdefault(s.split(":")[0], []).append(ix[s])
enz = {ix[E]: g for E, g in groups.items()}
# coefficient samples: C[U, s] = sign(kappa_s) * (-1)^r ... computed as w_U normalised
coef = np.zeros((len(Us), NS)); refs = []
for s_ in range(NS):
    SP = float(__import__('os').environ.get('SPREAD', '2'))
    J = crn.ker @ (rng.normal(0, 1, k) * np.exp(rng.normal(0, SP, k))); a = np.abs(J) * (1 + np.exp(rng.normal(0, SP, crn.R))) if rng.random() < 0.5 else np.abs(J) + np.exp(rng.normal(0, SP, crn.R)); f, b = (a + J) / 2, (a - J) / 2
    Kt = f[:, None] * crn.nu_p.T - b[:, None] * crn.nu_m.T; N = crn.S @ Kt
    Rt = np.linalg.svd(N)[2][-kk:, :].T
    w = dl * np.linalg.det(Rt[Us, :])
    # kappa sign via exact core det at x = 1 (well conditioned): sign(det class Jacobian) vs sum w
    s1, _ = np.linalg.slogdet(crn.Q.T @ N @ crn.Q)
    sk = np.sign(s1) * np.sign(w.sum()) * (-1) ** r
    coef[:, s_] = sk * w / np.abs(w).max()
# expand the substitution symbolically in x/u (monomial = sorted tuple of (var, power))
poly = defaultdict(lambda: np.zeros(NS)); mag = defaultdict(lambda: np.zeros(NS))
for t, U in enumerate(Us):
    alts = [((),)]
    terms = [()]
    for s in U:
        if s in enz: opts = [(("u_" + sp[s]),)] + [(sp[c],) for c in enz[s]]
        else: opts = [(sp[s],)]
        terms = [tm + o for tm in terms for o in opts]
    for tm in terms:
        key = tuple(sorted(tm))
        poly[key] += coef[t]; mag[key] += np.abs(coef[t])
bad = 0; zero = 0; worst = 0.0
for key in poly:
    c, m = poly[key], mag[key]
    rel = c / np.maximum(m, 1e-300)
    if np.all(m < 1e-12): zero += 1; continue
    neg = rel < -1e-9
    if neg.any():
        bad += 1; worst = min(worst, rel.min())
print(f"{NET}: U-sets {len(Us)}, monomials after half-saturation substitution {len(poly)} "
      f"(identically ~0: {zero}); monomials with a wrong-signed coefficient for some sampled rate set: {bad} "
      f"(worst relative {worst:+.3e}) over {NS} rate samples")

mins = {key: (poly[key] / np.maximum(mag[key], 1e-300)).min() for key in poly}
tight = sorted(mins.items(), key=lambda kv: kv[1])[:15]
import pickle; pickle.dump([k_ for k_, _ in tight], open(f"tight_{NET}.pkl", "wb"))
print("closest-to-zero coefficients (min over samples of coef / sum|contributions|):")
for key, v in tight[:8]: print(f"   {v:+.3e}  {key}")
