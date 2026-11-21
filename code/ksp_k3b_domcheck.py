"""Exact checks (random integer sizes) of the W-domain lower bounds used by ksp_core_c1b.py (k3b, >= 3 suffix tiers):
 X_{L-1} = X'(a+1)P + [j odd](aP + q) + [j even] p      (identity; p, q = odd/even-offset suffix sums, p + q = P - 1)
 odd T:  beta_L = c X_{L-1} + Z'(a+1)P + [j even](aP + q) + [j odd] p      (identity)
 even T: beta - 1 >= c X_{L-1} + 2(a+1)(n1+1) Z' + [j even] 2a(n1+1) + [j odd] 2 n1 + c - 2   (main last form)"""
import random, sympy as sp, sys
sys.argv = ["x", "4", "1"]
from ksp_rule import last_odd, last_even
def pr(ns, a, b):
    r = 1
    for u in range(a, b + 1): r *= ns[u] + 1
    return r
bad = 0; cnt = 0; tight_even = []
for trial in range(3000):
    T = random.randint(6, 11); L = T - 1
    j = random.randint(1, L - 4)          # suffix tiers j+1..L-1: at least 3
    ns = [random.choice([1, 1, 2, 3, 5, 9, 30]) for _ in range(T)]
    a, c = ns[j], ns[L]; P = pr(ns, j + 1, L - 1); n1 = ns[j + 1]
    Xp = pr(ns, 0, j - 1) + sum(ns[s] * pr(ns, s + 1, j - 1) for s in range(j) if s % 2 == 1)
    Zp = sum(ns[s] * pr(ns, s + 1, j - 1) for s in range(j) if s % 2 == 0)
    p = sum(ns[j + k] * pr(ns, j + k + 1, L - 1) for k in range(1, L - j) if k % 2 == 1)
    q = sum(ns[j + k] * pr(ns, j + k + 1, L - 1) for k in range(1, L - j) if k % 2 == 0)
    assert p + q == P - 1
    XL = pr(ns, 0, L - 1) + sum(ns[s] * pr(ns, s + 1, L - 1) for s in range(L) if s % 2 == 1)
    jo = j % 2; je = 1 - jo
    cnt += 1
    if XL != Xp * (a + 1) * P + jo * (a * P + q) + je * p: bad += 1; print("XL", T, j, ns)
    if T % 2 == 1:
        bL, _ = last_odd([sp.Integer(x) for x in ns])
        if bL != c * XL + Zp * (a + 1) * P + je * (a * P + q) + jo * p: bad += 1; print("odd", T, j, ns, bL, c * XL + Zp * (a + 1) * P + je * (a * P + q) + jo * p)
    else:
        (b, _), _ = last_even([sp.Integer(x) for x in ns])
        lb = c * XL + 2 * (a + 1) * (n1 + 1) * Zp + je * 2 * a * (n1 + 1) + jo * 2 * n1 + c - 2
        if b - 1 < lb: bad += 1; print("even", T, j, ns, b - 1, lb)
        tight_even.append((b - 1 - lb) / max(1, b))
print(f"{cnt} random cases, failures {bad}; even-T relative slack min {min(tight_even):.4f}")
# Bj: W_j + 1 >= a P (X'(c+1) + Z' + c + 1 - c [j even]) + suffix, suffix = (c+1)p + q if (j odd) != (T odd) else p + (c+1) q
from ksp_rule import rule_forms
WW = sp.Symbol("W"); badj = 0; sl = []
for trial in range(400):
    T = random.randint(6, 9); L = T - 1; j = random.randint(1, L - 4)
    ns = [random.choice([1, 1, 2, 3, 5, 9, 30]) for _ in range(T)]
    a, c = ns[j], ns[L]; P = pr(ns, j + 1, L - 1)
    Xp = pr(ns, 0, j - 1) + sum(ns[s] * pr(ns, s + 1, j - 1) for s in range(j) if s % 2 == 1)
    Zp = sum(ns[s] * pr(ns, s + 1, j - 1) for s in range(j) if s % 2 == 0)
    p = sum(ns[j + k] * pr(ns, j + k + 1, L - 1) for k in range(1, L - j) if k % 2 == 1)
    q = sum(ns[j + k] * pr(ns, j + k + 1, L - 1) for k in range(1, L - j) if k % 2 == 0)
    suf = (c + 1) * p + q if (j % 2 == 1) != (T % 2 == 1) else p + (c + 1) * q
    Bj = a * P * (Xp * (c + 1) + Zp + c + 1 - (c if j % 2 == 0 else 0)) + suf
    be, de = rule_forms([sp.Integer(x) for x in ns])[j]
    r = ((be - 2) + ((be - 2) ** 2 - 4 * (1 - 2 * be + de)) ** 0.5) / 2   # largest root of (W+1)^2 - be(W+2) + de (closed form; sympy nroots can fail to converge)
    sl.append((r + 1 - Bj) / Bj)
    if r + 1 < Bj - 1e-6: badj += 1; print("Bj", ns, j, r + 1, Bj)
print(f"Bj check: {len(sl)} cases, failures {badj}, min relative slack {min(sl):.5f}")
