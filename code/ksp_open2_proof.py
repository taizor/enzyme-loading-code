"""Checks for Proposition 157 (the open start with a three-variable first letter, every T).  Symbolic.
 Setting: open-start path n_0..n_L; first letter = a three-variable middle letter from level 0 to level 2 (112 rows);
 single-variable level-2 letters on tiers 1..L-1; a last generator into level 2.  W >= n0*M*(3 nL + 4) - 2 with
 M = prod_{1<=i<=L-1}(n_i + 1)  (this is beta'_1 - 2 of the path with one more tier in front, Proposition 151).
 1. Start rows (KU and PU): lead k1 > 0 (kt for KU, pt for PU), |k2| <= k1; KP rows: kp >= max(|lead|) > 0.
 2. All 24 level-2 maps: |g| + |a| + |b| <= 2n + 1 and |g| <= n + 1  (so m = max(|z|,1), z = kp/k1, has m' + 1 <= (n+1)(m+1)).
 3. Final: for each start row (k1, k2, kp0) and each last-generator row (kt, pt, kp) of the same kind,
      k1*kt - |k2||pt| - |kp| * ((m0 + 1) M - 1) * k1 >= 0  with m0 = max(|kp0|/k1, 1)   (two cases for the max),
    as polynomials with nonnegative coefficients after n0 = 1+a, nL = 1+b, M = 1+c, W = n0 M (3 nL + 4) - 2 + w.
 4. KP part: generator KP rows have kp - |kt| - |pt| >= 0 (done in ksp_FR_proof.py, part 2/4) and q >= 1 is kept:
    W - ((m0+1)M - 1) >= 1 and W >= 3 n_i are implied by the bound on W (checked here)."""
import sys, itertools, sympy as sp
_A = sys.argv[:]; sys.argv = ["x", "4", "1"]
import ksp_mitm as M_
A, B = M_.A, M_.B
sys.argv = _A
n, W = sp.symbols("n W", positive=True)
n0, nL, Mm, a_, b_, c_, w_ = sp.symbols("n0 nL M a b c w", nonnegative=True)
Wb = n0 * Mm * (3 * nL + 4) - 2 + w_
SUB = {n0: 1 + a_, nL: 1 + b_, Mm: 1 + c_}
ok = True

def nn(expr):
    e = sp.expand(sp.expand(expr).subs(W, Wb).subs(SUB))
    if not e.free_symbols: return e >= 0
    return all(cf >= 0 for cf in sp.Poly(e, *sorted(e.free_symbols, key=str)).coeffs())

starts = set(); kp_rows = set(); bad1 = []
for e in M_.START["open"][1]:
    r = [0] * 9
    for i, j, g in e: r[j] = sp.expand(g(n, W))
    r = [sp.expand(x.subs(n, n0)) if x != 0 else 0 for x in r]
    for (k1, k2, kp0) in ((r[0], r[1], r[2]), (r[4], r[3], r[5])):
        if k1 == 0 and k2 == 0 and kp0 == 0: continue
        if not (nn(k1) and nn(k1 - k2) and nn(k1 + k2)) or k1 == 0: bad1.append(("lead", r)); continue
        starts.add((k1, k2, kp0))
    l1, l2, kp = r[6], r[7], r[8]
    if l1 != 0 or l2 != 0 or kp != 0:
        if not all(nn(kp - s1 * l1) and nn(kp - s1 * l2) for s1 in (1, -1)): bad1.append(("KP", r))
print(f"1. start rows: {len(starts)} distinct (KU/PU); violations: {len(bad1)}")
if bad1: ok = False; print(bad1[:3])

bad2 = 0
for e in B.MID22:
    m = sp.zeros(9, 9)
    for i, j, g in e: m[i, j] = sp.expand(g(n, W))
    g, a, b = m[2, 2], -m[1, 2], m[0, 2]
    for nv in range(1, 80):
        if abs(g.subs(n, nv)) > nv + 1 or abs(g.subs(n, nv)) + abs(a.subs(n, nv)) + abs(b.subs(n, nv)) > 2 * nv + 1: bad2 += 1
print(f"2. level-2 maps violating |g| <= n+1, |g|+|a|+|b| <= 2n+1: {bad2}")
if bad2: ok = False

grows = set()
for ents in B.GEN2F:
    v = [0] * 9
    for j, f in ents: v[j] = sp.expand(f(n, W))
    v = [sp.expand(x.subs(n, nL)) if x != 0 else 0 for x in v]
    for row in ((v[0], v[1], v[2]), (v[4], v[3], v[5])):
        if any(x != 0 for x in row): grows.add(row)
print(f"   generator rows: {len(grows)} distinct")
bad3 = []
for (k1, k2, kp0) in starts:
    for (kt, pt, kp) in grows:
        for s1, s2, s3 in itertools.product((1, -1), repeat=3):
            caseA = k1 * kt + s1 * k2 * pt - s2 * kp * ((s3 * kp0 + k1) * Mm - k1)      # m0 = |kp0|/k1
            caseB = k1 * kt + s1 * k2 * pt - s2 * kp * k1 * (2 * Mm - 1)               # m0 = 1
            if not nn(caseA): bad3.append(("A", (k1, k2, kp0), (kt, pt, kp), (s1, s2, s3)))
            if s3 == 1 and not nn(caseB): bad3.append(("B", (k1, k2, kp0), (kt, pt, kp), (s1, s2)))
print(f"3. final inequalities failing the coefficient test: {len(bad3)}")
if bad3: ok = False; print(bad3[:4])

r4 = []
for (k1, k2, kp0) in starts:
    for s3 in (1, -1):
        r4.append(nn(k1 * Wb - ((s3 * kp0 + k1) * Mm - k1) * 1 - k1) and nn(k1 * (Wb - (2 * Mm - 1)) - k1))
r4.append(nn(Wb - 3 * nL)); r4.append(nn(Wb - 4 * n0))
print(f"4. W - m >= 1, W >= 3 n_L, W >= 4 n_0: {all(r4)}")
if not all(r4): ok = False
print("ALL OK" if ok else "FAILURES")
