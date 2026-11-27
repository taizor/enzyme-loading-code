"""One-step exchange inequalities for the canonical Y requirements X_t (on h), Y_t (on l):
 I1: (X_t - n - 1)/n >= min(kh_t, (Y_t - n)/(n+1))     [26 dominated]
 I2: Y_t/(n rho) >= min(kl_t, X_t/(n+1))               [P1 in Y dominated]
Which branch carries each, and ratio statistics, at W = max K (and 1.5x)."""
import random, sys, collections
from ks_rule import forms
random.seed(int(sys.argv[1])); C = collections.Counter(); rat = []
for _ in range(int(sys.argv[2])):
    T = random.randint(4, 9); ns = [random.randint(1, 6) if random.random() < .75 else random.randint(1, 40) for _ in range(T)]
    for f in (1.0, 1.5):
        Wv = max(forms(ns)) * f; L = T - 1; rho = lambda t: (Wv + 1) / (Wv - ns[t] + 1); inf = float("inf")
        al, be = {L - 1: (Wv - ns[L] + 1) / ns[L]}, {L - 1: (Wv + 1) / (ns[L] + 1)}
        for t in range(L - 1, 0, -1):
            n = ns[t]; r = rho(t); be[t - 1] = al[t] / (n + 1); al[t - 1] = min((be[t] - n) / (n + 1), be[t] / r - n)
        X, Y = {L - 1: inf}, {L - 1: inf}
        for t in range(L - 1, 0, -1):
            n = ns[t]; r = rho(t); a, b = al[t], be[t]
            kh = min(a / (n * r), a / n - 1, b / n - 1); kl = min(a / n, b / (n * r))
            # inequalities at tier t (exchange of a step at tier t, source at t-1)
            i1h = (X[t] - n - 1) / n >= (Y[t] - n) / (n + 1) - 1e-9 if Y[t] < inf else True
            i1k = (X[t] - n - 1) / n >= kh - 1e-9
            i2g = Y[t] / (n * r) >= X[t] / (n + 1) - 1e-9 if X[t] < inf else True
            i2k = Y[t] / (n * r) >= kl - 1e-9
            C[("I1", i1h, i1k)] += 1; C[("I2", i2g, i2k)] += 1
            if X[t] < inf: rat.append(Y[t] / X[t])
            X[t - 1] = min(kh, (Y[t] - n) / (n + 1)); Y[t - 1] = min(kl, X[t] / (n + 1))
for k, v in sorted(C.items()): print(k, v)
print("Y/X ratio range:", min(rat), max(rat))
