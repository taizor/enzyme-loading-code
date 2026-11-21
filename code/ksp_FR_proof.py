"""Checks for Proposition 155 ((F_R) for every T).  Symbolic in (n, W).
Level-2 coordinates: KU = (kt, pt, kp) = 0,1,2; PU = 3,4,5; KP = 6,7,8.  Level-1 block: Kk, Kp, Pk, Pp = 4, 5, 7, 8.
 1. For each of the 144 rise letters R and each functional phi in {e_Kk - s e_Kp, e_Pp - s e_Pk} (s = +-1), the row
    psi = phi . R[block, :] at level 2 has
      K-conditions: psi_PU = 0, psi_KU = A (1, -s, z0), psi_KP lead (l1, l2) with |l1| = |l2| = A' and kp c3 >= A';
      P-conditions: psi_KU = 0, psi_PU = A (-s, 1, z0), psi_KP likewise;
    with A, A' >= 0 and |z0| <= 2n when A > 0  (W >= 2n - 1 for the signs).
 2. Last generators into level 2 (33): KU rows have kt - |pt| >= W - 2n + 1, |kp| <= n + 1; PU rows pt - |kt| >= W - 2n + 1,
    |kp| <= n + 1; KP rows kp >= W - n + 1, |kt|, |pt| <= n + 1  (W >= 2n - 1).
 3. Last generators into level 1 (42, GENF): blocks dominated for W >= 3n.
 4. The final inequality: with m = (2 n_j + 1) M - 1 and W >= n_j M (4 n_L + 5) - 2 (M >= 1, n's >= 1):
      W - 2 n_L + 1 - (n_L + 1) m >= 0,  W - m >= 1,  W >= 3 n_L + 1.
 5. The level-2 letters act on the kp coordinate of KU and PU by the (g, a, b) of single-variable level-1 letters
    (Lemma 110), and the recursion bound m_t + 1 <= (n_t + 1)(m_{t-1} + 1) holds for the support values in a diagonal
    direction: for m >= 1, |g| m + |e.v| <= (n+1) m + n, since |g| <= n+1 and |g| + |e.v| <= 2n+1."""
import sys, random, sympy as sp
from fractions import Fraction as Fr
_A = sys.argv[:]; sys.argv = ["x", "4", "1"]
import ksp_mitm as M
A_, B = M.A, M.B
sys.argv = _A
n, W, w, m_ = sp.symbols("n W w m", positive=True)
ok = True

def mat(e):
    m = sp.zeros(9, 9)
    for i, j, g in e: m[i, j] = sp.expand(g(n, W))
    return m

def nonneg(expr, base=None):
    """nonnegative coefficients after W = base + w, n = 1 + m (w, m >= 0)."""
    base = 2 * n - 1 if base is None else base
    e = sp.expand(sp.expand(expr).subs(W, base + w).subs(n, 1 + m_))
    if not e.free_symbols: return e >= 0
    syms = sorted(e.free_symbols, key=str)
    return all(cf >= 0 for cf in sp.Poly(e, *syms).coeffs())

def absle(x, bound, base=None):           # |x| <= bound  as two polynomial inequalities
    return nonneg(bound - x, base) and nonneg(bound + x, base)

bad1 = []; maxz = 0
for k, e in enumerate(B.MID12):
    R = mat(e)
    for typ, (di, oi) in (("K", (4, 5)), ("P", (8, 7))):
        for s in (1, -1):
            psi = [sp.expand(R[di, c] - s * R[oi, c]) for c in range(9)]
            KU, PU, KP = psi[0:3], psi[3:6], psi[6:9]
            main, zero = (KU, PU) if typ == "K" else (PU, KU)
            if any(z != 0 for z in zero): bad1.append((k, typ, s, "other row")); continue
            # lead of the main row
            if typ == "K": Aa = main[0]; good = sp.expand(main[1] + s * Aa) == 0
            else: Aa = main[1]; good = sp.expand(main[0] + s * Aa) == 0
            if not good or not nonneg(Aa): bad1.append((k, typ, s, "lead", main)); continue
            if Aa != 0 and not absle(main[2], (2 * n + 1) * Aa, 3 * n): bad1.append((k, typ, s, "z0", main))
            if Aa == 0 and main[2] != 0: bad1.append((k, typ, s, "kp without lead", main))
            l1, l2, c3 = KP
            if l1 == 0 and l2 == 0 and c3 == 0: continue
            Ap = sp.Abs(l1)
            if not (sp.expand(l1 - l2) == 0 or sp.expand(l1 + l2) == 0): bad1.append((k, typ, s, "KP lead", KP)); continue
            lp = l1 if nonneg(l1) else -l1
            if not nonneg(lp, 3 * n) or not nonneg(c3 - lp, 3 * n): bad1.append((k, typ, s, "KP q0", KP))
print(f"1. rise-letter functionals violating the pattern: {len(bad1)}")
if bad1: ok = False; print(bad1[:6])

bad2 = []
for ents in B.GEN2F:
    v = [0] * 9
    for j, f in ents: v[j] = sp.expand(f(n, W))
    KU, PU, KP = v[0:3], v[3:6], v[6:9]
    if any(KU):
        if not (absle(KU[1], KU[0] - (W - 2 * n + 1)) and absle(KU[2], n + 1)): bad2.append(("KU", v))
    if any(PU):
        if not (absle(PU[0], PU[1] - (W - 2 * n + 1)) and absle(PU[2], n + 1)): bad2.append(("PU", v))
    if any(KP):
        if not (nonneg(KP[2] - (W - n + 1)) and absle(KP[0], n + 1) and absle(KP[1], n + 1)): bad2.append(("KP", v))
print(f"2. level-2 last generators violating the bounds: {len(bad2)}")
if bad2: ok = False; print(bad2[:4])

bad3 = []
for ents in A_.GENF:
    v = [0] * 9
    for j, f in ents: v[j] = sp.expand(f(n, W))
    a, b, c, d = v[4], v[5], v[7], v[8]
    for diag, off in ((a, b), (d, c)):
        if diag == 0 and off == 0: continue
        if not (nonneg(diag - off, 3 * n) and nonneg(diag + off, 3 * n)): bad3.append(v)
print(f"3. level-1 last generators with non-dominated blocks for W >= 3n: {len(bad3)}")
if bad3: ok = False; print(bad3[:3])

nj, Mm, ww = sp.symbols("nj M ww", positive=True)
a_, c_ = sp.symbols("a c", nonnegative=True)
Wb = nj * Mm * (4 * n + 5) - 2 + ww          # lower bound for W (n = n_L), see the proof
mm = (2 * nj + 2) * Mm - 1                    # bound for |z| after the tiers j+1..L-1
def nn(expr):
    e = sp.expand(expr.subs(W, Wb).subs({nj: 1 + a_, n: 1 + m_, Mm: 1 + c_}))
    if not e.free_symbols: return e >= 0
    return all(cf >= 0 for cf in sp.Poly(e, *sorted(e.free_symbols, key=str)).coeffs())
bad4 = []
for ents in B.GEN2F:
    v = [0] * 9
    for j_, f in ents: v[j_] = sp.expand(f(n, W))
    for (lead, other, kp) in ((v[0], v[1], v[2]), (v[4], v[3], v[5])):
        if lead == 0 and other == 0 and kp == 0: continue
        for s1 in (1, -1):
            for s2 in (1, -1):
                if not nn(lead + s1 * other + s2 * kp * mm): bad4.append(v)
    if any(v[6:9]):
        for s1 in (1, -1):
            for s2 in (1, -1):
                if not nn(v[8] + s1 * v[6] + s2 * v[7]): bad4.append(v)   # q >= 1: kp' - |kt'| - |pt'| >= 0
r4 = [nn(Wb - mm - 1), len(bad4) == 0]
print(f"4. final inequalities (W - m >= 1; every generator row) : {r4}")
if bad4: print(bad4[:3])
if not all(r4): ok = False

# 5: kp coordinate of KU / PU under the 24 level-2 letters = (g, a, b) of a level-1 single-variable letter
L1maps = set()
for e in M.MID11:
    mm1 = mat(e)
    L1maps.add((sp.expand(mm1[1, 1]), sp.expand(mm1[0, 1]), sp.expand(mm1[0, 2])))   # U block [[1,a,b],[0,g,0],[0,0,g]]
bad5 = 0; maps2 = []
for e in B.MID22:
    m2 = mat(e)
    # forward on a row vector: kp' = g kp + b*kt - a*pt  (Lemma 75: columns kt, pt, kp of KU -> KU are (1,0,b),(0,1,-a),(0,0,g))
    g, bb, ma = sp.expand(m2[2, 2]), sp.expand(m2[0, 2]), sp.expand(m2[1, 2])
    if (g, -ma, bb) not in L1maps: bad5 += 1
    maps2.append((sp.lambdify(n, g), sp.lambdify(n, -ma), sp.lambdify(n, bb)))
print(f"5a. level-2 letters whose kp action is not a level-1 similarity: {bad5}")
bad5b = 0
for e in B.MID22:
    m2 = mat(e); g, a, b = sp.expand(m2[2, 2]), sp.expand(-m2[1, 2]), sp.expand(m2[0, 2])
    for e1 in (1, -1):
        off = e1 * a + b
        for nv in range(1, 80):          # g, off are linear in n with small integer coefficients
            gv, ov = abs(g.subs(n, nv)), abs(off.subs(n, nv))
            if gv > nv + 1 or gv + ov > 2 * nv + 1: bad5b += 1
print(f"5b. level-2 letters breaking |g| <= n+1 and |g| + |e.v| <= 2n+1 (diagonal e): {bad5b}")
if bad5 or bad5b: ok = False
print("ALL OK" if ok else "FAILURES")
