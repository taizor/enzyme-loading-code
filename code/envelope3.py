"""Lemma J for the R-type (-form) start x0 = -v0, v0 = N_eff - 1 >= 0 real: envelopes of composite prefixes
V+_1 = m(v0) (d m; d f0 is below), V-_1 = -inf, then V+' = max(n(V+ + 2), (n+1)V-), V-' = (n+1)V+ + 2n.
Find constants (cN, cp) with N_t <= max(V-_t, V+_t + cN) and P_t - 2 <= max(V+_t, V-_t + cp) for all t >= 1, and test the
consequence M_t <= max(V+_t + 2, V-_t)."""
import random
random.seed(5)
res = {}
cand = [(cN, cp) for cN in (-4, -3, -2, -1, 0, 1, 2) for cp in (-4, -3, -2, -1, 0)]
for c in cand: res[c] = 0
conseq = 0
for tr in range(40000):
    T = random.randint(2, 9); ns = [random.randint(1, 9) for _ in range(T)]
    v0 = random.choice([random.uniform(0, 3), random.uniform(0, 30)])
    P, N = -v0, v0; Vp, Vm = float("-inf"), v0       # tier 0: -form of value v0 (V-_0 = v0)
    for t in range(1, T):
        n = ns[t]; M = max(P, N)
        P, N = (max(2 + (n + 1) * N, 2 + (n - 1) * P, 2 + n * M, 1 + n * M),
                max((n + 1) * P - 2, (n - 1) * N - 2, n * M - 2, n * M - 1))
        Vp, Vm = max(n * (Vp + 2), (n + 1) * Vm), (n + 1) * Vp + 2 * n
        for (cN, cp) in cand:
            if not (N <= max(Vm, Vp + cN) * (1 + 1e-12) + 1e-9 and P - 2 <= max(Vp, Vm + cp) * (1 + 1e-12) + 1e-9): res[(cN, cp)] += 1
        if max(P, N) > max(Vp + 2, Vm) * (1 + 1e-12) + 1e-9: conseq += 1
print("consequence failures:", conseq)
print({k: v for k, v in res.items() if v == 0})
random.seed(5); shown = 0
for tr in range(40000):
    T = random.randint(2, 9); ns = [random.randint(1, 9) for _ in range(T)]
    v0 = random.choice([random.uniform(0, 3), random.uniform(0, 30)])
    P, N = -v0, v0; Vp, Vm = float("-inf"), v0
    for t in range(1, T):
        n = ns[t]; M = max(P, N)
        P, N = (max(2 + (n + 1) * N, 2 + (n - 1) * P, 2 + n * M, 1 + n * M),
                max((n + 1) * P - 2, (n - 1) * N - 2, n * M - 2, n * M - 1))
        Vp, Vm = max(n * (Vp + 2), (n + 1) * Vm), (n + 1) * Vp + 2 * n
        if max(P, N) > max(Vp + 2, Vm) + 1e-9 and shown < 8:
            shown += 1; print("t", t, "ns", ns[:t + 1], "v0 %.3f" % v0, "P %.3f N %.3f Vp %.3f Vm %.3f" % (P, N, Vp, Vm))
