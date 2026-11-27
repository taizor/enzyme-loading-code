"""Targeted search for C1 failures near the dominance threshold: one tier t large, the others small."""
import random, sys, itertools
from fractions import Fraction as F
from ks_rule import forms
random.seed(1); found = {}; tested = 0
for T in (4, 5, 6, 7, 9):
    for _ in range(4000):
        ns = [random.randint(1, 4) for _ in range(T)]
        t = random.randint(1, T - 2); P = 1
        for u in range(T):
            if u != t: P *= ns[u] + 1
        ns[t] = max(1, P - 1 + random.randint(-3, 40))
        Wv = max(forms(ns)); W = F(round(Wv))
        if any(W < n * (n + 1) - 1 for n in ns): continue
        tested += 1; X = W + 1; n = ns[t]; c = 1 - F(ns[0]) / X; rho = X / (X - n)
        if (n + 1) * c < n * rho: found.setdefault(T, []).append((ns, t))
print("tested", tested, {T: (len(v), v[:2]) for T, v in found.items()})
