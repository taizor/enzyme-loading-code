"""Exact reachable interval [-N_t, P_t] of x = u/a over all letter sequences (X, KX, PX at both signs), from the W-free starts
x0 in {1 - n0, 1, 1 + n0, 2 + n0, 2 - n0, 1 +- n0/2} (W-dependent starts lie between these for W >= n0 - 1, except the
x0 = 1 - (W+1)(n0-1)/(W-n0+1) of the R_T vector), versus the grammar envelopes Vp_t (prefix words in (f|gm)*) and
Vm_t ((f|gm)* g)."""
import random
random.seed(3)
worst = {"P/(Vp+2)": 0, "N/Vm": 0, "N/(Vp+2)": 0, "max(P,N)/max(Vp+2,Vm)": 0}
for tr in range(20000):
    T = random.randint(1, 9); ns = [random.randint(1, 9) for _ in range(T)]
    n0 = ns[0]; xs = [1 - n0, 1, 1 + n0, 2 + n0, 2 - n0, 1 + n0 / 2, 1 - n0 / 2]
    P = max(xs); N = max(-x for x in xs); Vp = n0; Vm = float("-inf")
    for t in range(1, T):
        n = ns[t]
        P, N = (max(2 + (n + 1) * N, 2 + (n - 1) * P, 2 + n * max(P, N), 1 + n * max(P, N)),
                max((n + 1) * P - 2, (n - 1) * N - 2, n * max(P, N) - 2, n * max(P, N) - 1))
        Vp, Vm = max(n * (Vp + 2), (n + 1) * Vm), (n + 1) * Vp + 2 * n
        for k, v in (("P/(Vp+2)", P / (Vp + 2)), ("N/Vm", N / Vm), ("N/(Vp+2)", N / (Vp + 2)), ("max(P,N)/max(Vp+2,Vm)", max(P, N) / max(Vp + 2, Vm))):
            worst[k] = max(worst[k], v)
print(worst)
