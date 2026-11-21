"""Lemma 130 check: axis supports h_t(+-e_i) and dead supports h^D_t(+-e_i) against the full recursions (ksp_l1class.h_pair, ksp_hdead.hD).
 big axis = +e at even t, -e at odd t:  h = X_t,  h^D = X_t - gamma_t;  small axis: h = X_t - delta_t,  h^D = X_t - eps_t;
 gamma_t = min(X_{t-1}, (n+1) gamma_{t-1}),  eps_t = min(X_{t-1}, (n+1) eps_{t-1} + (-1)^{t+1} n),
 delta_t = min(X_{t-1} - [t odd], (n+1) delta_{t-1} + (-1)^{t+1} n),  gamma_0 = eps_0 = delta_0 = 1,  n = n_t.
 Also the unrolled forms gamma_t = min_tau X_{tau-1} Pi_{tau+1..t}, eps_t = min_tau (same + sum_{tau<s<=t} (-1)^{s+1} n_s Pi_{s+1..t}), X_{-1} = 1.
Usage: ksp_axis_dead.py N"""
import sys; _a = sys.argv[:]; sys.argv = ["x", "4", "1"]
import numpy as np, random, math, ksp_hdead as HD, ksp_l1class as A1
random.seed(11); bad = 0; cnt = 0
for _ in range(int(_a[1]) if len(_a) > 1 else 500):
    T = random.randint(1, 10); ns = [random.choice([1, 1, 2, 3, 5, 9, 30]) for _ in range(T)]
    X = []; g = []; e = []; dl = []
    for t in range(T):
        n = ns[t]
        if t == 0: X.append(n + 1); g.append(1); e.append(1); dl.append(1)
        else:
            X.append((n + 1) * X[-1] + (n if t % 2 else 0)); sg = n if t % 2 else -n
            g.append(min(X[-2], (n + 1) * g[-1])); e.append(min(X[-2], (n + 1) * e[-1] + sg)); dl.append(min(X[-2] - (t % 2), (n + 1) * dl[-1] + sg))
        U = np.array([[1.0, 0.0], [-1.0, 0.0], [0.0, 1.0], [0.0, -1.0]])
        hp = A1.h_pair(t, ns, U)[0]; dp = HD.hD(t, ns, U)[0]
        big = [0, 2] if t % 2 == 0 else [1, 3]; small = [1, 3] if t % 2 == 0 else [0, 2]
        pr = lambda a, b: math.prod(ns[u] + 1 for u in range(a, b + 1))
        Xm = lambda k: 1 if k < 0 else X[k]
        gu = min(Xm(tau - 1) * pr(tau + 1, t) for tau in range(t + 1))
        eu = min(Xm(tau - 1) * pr(tau + 1, t) + sum((ns[s] if s % 2 else -ns[s]) * pr(s + 1, t) for s in range(tau + 1, t + 1)) for tau in range(t + 1))
        for k in big: cnt += 2; bad += abs(hp[k] - X[t]) > 1e-9 * X[t]; bad += abs(dp[k] - (X[t] - g[t])) > 1e-9 * X[t]
        for k in small: cnt += 2; bad += abs(hp[k] - (X[t] - dl[t])) > 1e-9 * X[t]; bad += abs(dp[k] - (X[t] - e[t])) > 1e-9 * X[t]
        cnt += 2; bad += (gu != g[t]) + (eu != e[t])
print(f"axis supports: {cnt} comparisons, mismatches {bad}")
