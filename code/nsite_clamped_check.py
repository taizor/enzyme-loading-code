"""Clamped n-site module (kinase concentration held fixed): stable sign <=> -det [[m_F - x_F, X_F],[m_S+m_E+m_F, X_S+X_E+X_F]] > 0;
safe whenever the phosphatase loading <= 1/(n-1).  True Jacobian of the clamped network at 60 digits."""
import sys, numpy as np, mpmath as mp
from famlaws import build_ext
from effpos import positions
from nsite_general_check import random_rates, rng
mp.mp.dps = 60
for n in range(2, int(sys.argv[1]) + 1):
    conv = [("E", f"S{i}", f"S{i+1}") for i in range(n)] + [("F", f"S{i+1}", f"S{i}") for i in range(n)]
    crn, sp = build_ext(conv); N, R = crn.nu_p.shape; ix = {s: i for i, s in enumerate(sp)}
    keep = [i for i, s in enumerate(sp) if s != "E"]; r = len(keep) - 2
    agree = tot = safe = 0; unsafe_seen = 0
    for t in range(50):
        f, b = random_rates(n, R)
        PS, PC, PCp, _ = positions(n, f, b)
        for mode in ("free", "loaded"):
            x = np.exp(rng.normal(0, 2, N))
            XF = sum(x[ix[f"F:S{i+1}"]] for i in range(n))
            if mode == "loaded": x[ix["F"]] = (n - 1) * XF * (1 + 10 ** rng.uniform(-8, 0) * rng.integers(0, 2))
            J = mp.zeros(N, N)
            for q in range(R):
                for j in range(N):
                    g = mp.mpf(f[q]) * crn.nu_p[j, q] / mp.mpf(x[j]) - mp.mpf(b[q]) * crn.nu_m[j, q] / mp.mpf(x[j])
                    if g == 0: continue
                    for i in range(N):
                        s = crn.nu_m[i, q] - crn.nu_p[i, q]
                        if s: J[i, j] += s * g
            Jc = mp.matrix([[J[i, j] for j in keep] for i in keep])
            ev = sorted(mp.eig(Jc, left=False, right=False), key=lambda z: -abs(z))[:r]
            pr = mp.mpf(1)
            for z in ev: pr *= z
            sg = int(mp.sign(mp.re(pr) * (-1) ** r))
            C = np.array([x[ix[f"E:S{i}"]] for i in range(n)]); D = np.array([x[ix[f"F:S{i+1}"]] for i in range(n)])
            S = np.array([x[ix[f"S{k}"]] for k in range(n + 1)]); xF = x[ix["F"]]
            md = -((D @ PCp - xF) * (S.sum() + C.sum() + D.sum()) - D.sum() * (S @ PS + C @ PC + D @ PCp))
            tot += 1; agree += (sg == (1 if md > 0 else -1)); unsafe_seen += (sg < 0)
            if mode == "loaded": safe += (sg == 1)
    print(f"n={n} clamped: sign formula agrees {agree}/{tot} (wrong-sign states among them: {unsafe_seen}); F-loading <= 1/(n-1): stable {safe}/50", flush=True)
