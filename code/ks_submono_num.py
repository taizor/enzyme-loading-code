"""Numeric check of max K(sub-path) <= max K(path) for every contiguous sub-path (length >= 2), T up to 24."""
import random, sys
from ks_rule import forms
random.seed(int(sys.argv[1])); bad = 0; pairs = 0; worst = 0
for _ in range(int(sys.argv[2])):
    T = random.randint(3, 24)
    ns = [random.randint(1, 5) if random.random() < .7 else random.randint(1, 200) for _ in range(T)]
    M = max(forms(ns))
    for u in range(T):
        for v in range(u + 1, T):
            if v - u + 1 == T: continue
            m = max(forms(ns[u:v + 1])); pairs += 1; worst = max(worst, m / M)
            if m > M * (1 + 1e-12): bad += 1
print(f"pairs {pairs}, violations {bad}, max ratio {worst:.4g}")
