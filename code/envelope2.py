import random
random.seed(5)
cands = {}
for cN in (-100, -12, -8, -6, -5, -4):
    for cp in (-100, -12, -8, -6, -5, -4):
        cands[(cN, cp)] = 0
for tr in range(30000):
    T = random.randint(2, 9); ns = [random.randint(1, 9) for _ in range(T)]
    n0 = ns[0]; xs = [1 - n0, 1, 1 + n0, 2 + n0, 2 - n0, 1 + n0 / 2, 1 - n0 / 2]
    P = max(xs); N = max(-x for x in xs); Vp = n0; Vm = -1e18
    hist = []
    for t in range(1, T):
        n = ns[t]
        P, N = (max(2 + (n + 1) * N, 2 + (n - 1) * P, 2 + n * max(P, N), 1 + n * max(P, N)),
                max((n + 1) * P - 2, (n - 1) * N - 2, n * max(P, N) - 2, n * max(P, N) - 1))
        Vp, Vm = max(n * (Vp + 2), (n + 1) * Vm), (n + 1) * Vp + 2 * n
        for (cN, cp) in cands:
            ok = (N <= max(Vm, Vp + 2 + cN) + 1e-9) and (P - 2 <= max(Vp, Vm + cp) + 1e-9)
            if not ok: cands[(cN, cp)] += 1
print({k: v for k, v in cands.items()})
