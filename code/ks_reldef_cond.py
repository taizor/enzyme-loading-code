"""Conditions used by the scaled phase invariant (c = 1 - n0/(W+1)), exact rationals, non-dominant sizes, odd T:
 C1(t): (n_t+1) c >= n_t rho_t (t = 1..L-1);  C2(t): (n_t+1) c >= n_t (t = 1..L)."""
import random, sys
from fractions import Fraction as F
from ks_rule import forms
random.seed(int(sys.argv[1])); bad1 = bad2 = used = 0; worst = None; fails = {}
for T in (3, 5, 7, 9, 11):
    for _ in range(int(sys.argv[2])):
        ns = [random.randint(1, 6) if random.random() < .6 else random.randint(1, 60) for _ in range(T)]
        Wv = max(forms(ns)); W = F(round(Wv)) if abs(Wv - round(Wv)) < 1e-9 else F(Wv)
        if any(W < n * (n + 1) - 1 for n in ns): continue
        used += 1; c = 1 - F(ns[0]) / (W + 1)
        for t in range(1, T):
            n = ns[t]
            if (n + 1) * c < n: bad2 += 1
            if t < T - 1:
                rho = (W + 1) / (W + 1 - n)
                if (n + 1) * c < n * rho:
                    bad1 += 1; worst = (ns, t); fails.setdefault(T, 0); fails[T] += 1
print(f"sizes {used}: C1 failures {bad1}, C2 failures {bad2}; example {worst}; by T {fails}")
