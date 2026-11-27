"""Necessity check: for random rates with spread W*(rates) = max(q_j-p_i, s_k-p_i-1, q_j-s_k), steady states with
loading 1/W for W slightly below W* (the critical monomial made dominant) have the WRONG sign; at W slightly above, every
random state is fine.  Uses the true Jacobian (60 digits)."""
import sys, numpy as np
from nsite_general_check import setup, random_rates, er_sign, theta, rng
for n in range(2, int(sys.argv[1]) + 1):
    conv, crn, sp = setup(n); N, R = crn.nu_p.shape; r = N - 3; ix = {s: i for i, s in enumerate(sp)}
    below_bad = above_ok = cnt = 0; kinds = {}
    for t in range(40):
        f, b = random_rates(n, R, spread=4.0)
        Th, PS, PC, PCp = theta(n, sp, f, b)
        cands = [(PCp[j] - PC[i], 1, i, j) for i in range(n) for j in range(n)] + \
                [(PS[k] - PC[i] - 1, 2, i, k) for i in range(n) for k in range(n + 1)] + \
                [(PCp[j] - PS[k], 3, j, k) for j in range(n) for k in range(n + 1)]
        Wst, kind, a, c = max(cands)
        if Wst < 0.3: continue
        cnt += 1; kinds[kind] = kinds.get(kind, 0) + 1
        for Wv, want in ((Wst * 0.97, -1), (Wst * 1.03, 1)):
            x = np.full(N, 1e-7)
            if kind == 1: x[ix[f"E:S{a}"]] = 1; x[ix[f"F:S{c+1}"]] = 1; uE, uF = 1.0, 1e-9
            if kind == 2: x[ix[f"E:S{a}"]] = 1e-3; x[ix[f"S{c}"]] = 1; uE, uF = 1e-12, 1.0
            if kind == 3: x[ix[f"F:S{a+1}"]] = 1e-3; x[ix[f"S{c}"]] = 1; uE, uF = 1.0, 1e-12
            x[ix["E"]] = uE + Wv * sum(x[ix[s]] for s in sp if s.startswith("E:"))
            x[ix["F"]] = uF + Wv * sum(x[ix[s]] for s in sp if s.startswith("F:"))
            sg, _ = er_sign(crn, sp, f, b, x, r)
            if want < 0: below_bad += (sg == -1)
            else: above_ok += (sg == 1)
    print(f"n={n}: {cnt} rate sets (critical types {kinds}); loading 1/(0.97 W*): wrong sign {below_bad}/{cnt}; "
          f"loading 1/(1.03 W*) on the same states: stable {above_ok}/{cnt}", flush=True)
