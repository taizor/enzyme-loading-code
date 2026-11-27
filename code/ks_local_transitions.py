"""Adversarial LOCAL test of the case list of Lemmas 58/59: worst-case b (= the invariant's minimum) in each state,
one tier with n sites (non-dominant: X >= n(n+1)), B flips, O flips or keeps (26 on +, P1 on -).
Global facts used: c = 1 - N/X with X >= N (n+1) Q' (Q' >= 2), b <= X/((n+1)Q'), a >= 2 on the + side of Y,
a >= 1 on the - side.  Exact rationals."""
import random, sys
from fractions import Fraction as Fr
random.seed(int(sys.argv[1])); viol = 0; tests = 0
def need(sb, sa, a, c): return a if sa == sb else c * a + (1 if sb == '-' else 0)
for _ in range(int(sys.argv[2])):
    n = random.choice([1, 2, 3, 5, 10, 40, 200]); N = random.choice([0, 1, 2, 3, 7, 30, 150]); Qp = random.choice([2, 3, 4, 8])
    lo = max(n * (n + 1), N * (n + 1) * Qp, 2 * n)
    X = Fr(lo) * Fr(random.choice([1, 1, 1, 101, 11, 2, 7]), random.choice([1, 100, 10, 1]))
    if X < lo: X = Fr(lo)
    c = 1 - Fr(N) / X; rho = X / (X - n); bmax = X / ((n + 1) * Qp)
    for sb in '+-':
        for sa in '+-':
            for _k in range(6):
                a = Fr(random.randint(1, 10**6), random.randint(1, 10**4))
                if sa == '+' and a < 2: a = Fr(2)
                if a < 1: a = Fr(1)
                b = need(sb, sa, a, c)
                if b > bmax: continue
                for om in ("flip", "keep"):
                    a2, sa2 = (((n + 1) * a, '+') if sa == '-' else (n + (n + 1) * a, '-')) if om == "flip" else \
                              ((n + 1 + n * a, '+') if sa == '+' else (n * rho * a, '-'))
                    b2, sb2 = ((n + 1) * b, '+') if sb == '-' else (n + (n + 1) * b, '-')
                    tests += 1
                    if b2 < need(sb2, sa2, a2, c):
                        viol += 1
                        if viol <= 5: print("VIOL", dict(n=n, N=N, Qp=Qp, X=float(X), sb=sb, sa=sa, a=float(a), om=om))
print(f"local transitions: {tests} tests, {viol} violations")
