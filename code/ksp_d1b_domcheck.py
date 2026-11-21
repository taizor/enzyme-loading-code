"""Exact check of the domain Bj1x used by ksp_core_d1b.py / ksp_core_t1b.py: the rule form of tier j+1 gives
 W_{j+1} + 1 >= n1 P'' (X_j (c+1) + Z_j + c + 1 - c [j odd]) + suf',   X_j = (a+1) X' + [j odd] a,  Z_j = (a+1) Z' + [j even] a,
 suf' = (c+1) p' + q' if (j even) != (T odd) else p' + (c+1) q',  p' = q_ (odd offsets above tier j+1), q' = e1 = p - n1 P''.
(The Bj check of ksp_k3b_domcheck.py applied at the cut j+1.)"""
import random, sympy as sp, sys
sys.argv = ["x", "4", "1"]
from ksp_rule import rule_forms
def pr(ns, a, b):
    r = 1
    for u in range(a, b + 1): r *= ns[u] + 1
    return r
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 and sys.argv[1].isdigit() else 2)
WW = sp.Symbol("W"); bad = 0; sl = []
for trial in range(600):
    T = random.randint(6, 10); L = T - 1; j = random.randint(1, L - 3)   # includes j = L-3 (one tier above j+1: e1 = 0)
    ns = [random.choice([1, 1, 2, 3, 5, 9, 30, 100]) for _ in range(T)]
    a, c, n1 = ns[j], ns[L], ns[j + 1]; PPP = pr(ns, j + 2, L - 1)
    Xp = pr(ns, 0, j - 1) + sum(ns[s] * pr(ns, s + 1, j - 1) for s in range(j) if s % 2 == 1)
    Zp = sum(ns[s] * pr(ns, s + 1, j - 1) for s in range(j) if s % 2 == 0)
    p = sum(ns[j + k] * pr(ns, j + k + 1, L - 1) for k in range(1, L - j) if k % 2 == 1)
    e1 = p - n1 * PPP; q_ = PPP - 1 - e1
    jo = j % 2; je = 1 - jo
    Xj = (a + 1) * Xp + jo * a; Zj = (a + 1) * Zp + je * a
    suf = (c + 1) * q_ + e1 if (j % 2 == 0) != (T % 2 == 1) else q_ + (c + 1) * e1
    B = n1 * PPP * (Xj * (c + 1) + Zj + c + 1 - (c if jo else 0)) + suf
    be, de = rule_forms([sp.Integer(x) for x in ns])[j + 1]
    be, de = int(be), int(de); x1 = (be + sp.sqrt(sp.Integer(be * be - 4 * (de - be)))) / 2   # x = W + 1 solves x^2 - be (x + 1) + de = 0
    sl.append(float((x1 - B) / B))
    if x1 < B: bad += 1; print("Bj1x fails", ns, j, float(x1), B)
print(f"Bj1x check: {len(sl)} cases, failures {bad}, min relative slack {min(sl):.6f}")
# B0x: rule form of tier 0 with its exact suffix:  W_0 + 1 >= n0 Pi_{1..L-1} (c+2) + suf0,
#  p0 = S0 (a+1) P + [j odd] a P + (p if j even else q),  q0 = S1 (a+1) P + [j even] a P + (q if j even else p),
#  suf0 = (c+1) p0 + q0 if T odd else p0 + (c+1) q0;  S0 = sum_{odd s < j} n_s pr(s+1, j-1), S1 = sum_{even 2 <= s < j} n_s pr(s+1, j-1)
bad0 = 0; sl0 = []
for trial in range(600):
    T = random.randint(6, 10); L = T - 1; j = random.randint(1, L - 3)
    ns = [random.choice([1, 1, 2, 3, 5, 9, 30, 100]) for _ in range(T)]
    a, c = ns[j], ns[L]; P = pr(ns, j + 1, L - 1)
    p = sum(ns[j + k] * pr(ns, j + k + 1, L - 1) for k in range(1, L - j) if k % 2 == 1); q = P - 1 - p
    S0 = sum(ns[s] * pr(ns, s + 1, j - 1) for s in range(1, j) if s % 2 == 1); S1 = sum(ns[s] * pr(ns, s + 1, j - 1) for s in range(2, j) if s % 2 == 0)
    jo = j % 2; je = 1 - jo
    p0 = S0 * (a + 1) * P + jo * a * P + (p if je else q); q0 = S1 * (a + 1) * P + je * a * P + (q if je else p)
    suf0 = (c + 1) * p0 + q0 if T % 2 == 1 else p0 + (c + 1) * q0
    B = ns[0] * pr(ns, 1, L - 1) * (c + 2) + suf0
    be, de = rule_forms([sp.Integer(x) for x in ns])[0]; be, de = int(be), int(de)
    x1 = (be + sp.sqrt(sp.Integer(be * be - 4 * (de - be)))) / 2
    sl0.append(float((x1 - B) / B))
    if x1 < B: bad0 += 1; print("B0x fails", ns, j, float(x1), B)
print(f"B0x check: {len(sl0)} cases, failures {bad0}, min relative slack {min(sl0):.6f}")
# BL1x: rule form of tier L-1 (no suffix):  W_{L-1} + 1 >= m (X_{L-2}(c+1) + Z_{L-2} + c + 1 - c [T even]),  m = n_{L-1},
#  X_{L-2} = X'(a+1)P1 + [j odd](a P1 + q1) + [j even] p1  (word S1 on tiers j+1..L-2, p1 = odd-offset sum), Z_{L-2} = 2 Pi_{0..L-2} - 1 - X_{L-2}
badL = 0; slL = []
for trial in range(600):
    T = random.randint(6, 10); L = T - 1; j = random.randint(1, L - 3)
    ns = [random.choice([1, 1, 2, 3, 5, 9, 30, 100]) for _ in range(T)]
    a, c, m = ns[j], ns[L], ns[L - 1]; P1 = pr(ns, j + 1, L - 2)
    p1 = sum(ns[j + k] * pr(ns, j + k + 1, L - 2) for k in range(1, L - 1 - j) if k % 2 == 1); q1 = P1 - 1 - p1
    Xp = pr(ns, 0, j - 1) + sum(ns[s] * pr(ns, s + 1, j - 1) for s in range(j) if s % 2 == 1)
    jo = j % 2; je = 1 - jo
    XL2 = Xp * (a + 1) * P1 + jo * (a * P1 + q1) + je * p1; ZL2 = 2 * pr(ns, 0, L - 2) - 1 - XL2
    XL2t = pr(ns, 0, L - 2) + sum(ns[s] * pr(ns, s + 1, L - 2) for s in range(L - 1) if s % 2 == 1)
    assert XL2 == XL2t, (ns, j)
    B = m * (XL2 * (c + 1) + ZL2 + c + 1 - (c if T % 2 == 0 else 0))
    be, de = rule_forms([sp.Integer(x) for x in ns])[L - 1]; be, de = int(be), int(de)
    x1 = (be + sp.sqrt(sp.Integer(be * be - 4 * (de - be)))) / 2
    slL.append(float((x1 - B) / B))
    if x1 < B: badL += 1; print("BL1x fails", ns, j, float(x1), B)
print(f"BL1x check: {len(slL)} cases, failures {badL}, min relative slack {min(slL):.6f}")
