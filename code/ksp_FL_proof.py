"""Checks for Lemma 155 ((F_L) for every T).  Symbolic in (n, W) unless said otherwise.
 1. Lead forms of the 144 rise letters on a prefix vector v = (1, y | c, d1, d2 | p, q1, q2):
    U part: every condition 'diag - s*off >= 0' has the form  const + k*(e.y) with e in {(1,1), (1,-1), (-1,1), (-1,-1)}.
    The list of (const, k, e) is printed; the proof needs  const >= k * h(-e).
    K/P part: diag = alpha*d1 + g0*c, off = alpha*d2 + g1*c with the same alpha >= W - n + 1 and |g0| + |g1| <= 2n + 1
    (mirror for P with q2, q1, p).
 2. With h(+-(1,-1)) <= 2*Pi - 1 and h(+-(1,1)) <= 2*Pi - 1 (closed start: <= Pi - 1), Pi >= 2, n >= 1 and
    W >= 6*n*Pi - 2, every U condition holds (polynomial check after W = 6 n Pi - 2 + w).
 3. Start letters that land at level 2 (23 closed two-variable first letters, open three-variable letters): leads dominated
    for W >= 2n - 1.  Open start at level 1: |y1| + |y2| <= 2 n0 + 1 on H_0 and the K/P entries have D1 - |D2| >= 1 for
    W >= 4 n0 (checked on a grid of (n0, W), exact rationals).
 4. The recursions: closed start A_t = h_t(1,-1) = h_t(-1,1) = 2 Pi_{t+1} - 1 and max h_t(+-(1,1)) <= Pi_{t+1} - 1 (random sizes,
    recursion of Lemma 77)."""
import sys, random, sympy as sp
from fractions import Fraction as Fr
_A = sys.argv[:]; sys.argv = ["x", "4", "1"]
import ksp_mitm as M
A, B = M.A, M.B
sys.argv = _A
n, W, Pi, w = sp.symbols("n W Pi w", positive=True)
y1, y2, c, d1, d2, p, q1, q2 = sp.symbols("y1 y2 c d1 d2 p q1 q2")
v = sp.Matrix([[1, y1, y2, c, d1, d2, p, q1, q2]])
Z = {c: 0, d1: 0, d2: 0, p: 0, q1: 0, q2: 0}
ok = True

def mat(e):
    m = sp.zeros(9, 9)
    for i, j, g in e: m[i, j] = sp.expand(g(n, W))
    return m

def nonneg_poly(expr, subs):
    """coefficients nonnegative after the substitutions (variables >= 0)."""
    e = sp.expand(expr.subs(subs))
    syms = sorted(e.free_symbols, key=str)
    if not syms: return e >= 0
    return all(cf >= 0 for cf in sp.Poly(e, *syms).coeffs())

# --- 1 and 2 ---
Uconds = set(); Kbad = []
m_, P_ = sp.symbols("m P_", nonnegative=True)          # n = 1 + m, Pi = 2 + P_
for k, e in enumerate(B.MID12):
    L = [sp.expand(x) for x in (v * mat(e))[:, [0, 1, 3, 4]]]
    for di, oi, main, sec, lead in ((0, 1, d1, d2, c), (3, 2, q2, q1, p)):
        D, O = L[di], L[oi]
        for s in (1, -1):
            ex = sp.expand((D - s * O).subs(Z))
            if ex == 0: continue
            const = ex.subs({y1: 0, y2: 0}); g = (sp.expand(ex.coeff(y1)), sp.expand(ex.coeff(y2)))
            if g == (0, 0): Uconds.add((const, 0, (0, 0))); continue
            kk = sp.factor(g[0]); dirn = (1, sp.simplify(g[1] / g[0]))
            if dirn[1] not in (1, -1): print("direction not diagonal:", k, g); ok = False
            Uconds.add((const, kk, (1, int(dirn[1]))))
        Dk, Ok = sp.expand(D - D.subs(Z)), sp.expand(O - O.subs(Z))
        if Dk == 0 and Ok == 0: continue
        al, al2 = Dk.coeff(main), Ok.coeff(sec)
        g0, g1 = Dk.coeff(lead), Ok.coeff(lead)
        other = sp.expand(Dk - al * main - g0 * lead) != 0 or sp.expand(Ok - al2 * sec - g1 * lead) != 0
        if other or sp.expand(al - al2) != 0 or not nonneg_poly(al - (W - n + 1), {W: 2 * n - 1 + w}) \
           or any(abs(g0.subs(n, nn)) + abs(g1.subs(n, nn)) > 2 * nn + 1 for nn in range(1, 60)) \
           or sp.degree(g0, n) > 1 or sp.degree(g1, n) > 1:
            Kbad.append((k, Dk, Ok))
print(f"1. U conditions: {len(Uconds)} distinct; K/P forms violating the pattern: {len(Kbad)}")
if Kbad: ok = False; print(Kbad[:5])
# 2. const >= |k| * hbound, h in the direction -sign(k)*e : bound 2*Pi - 1 for every diagonal direction
fails2 = []
for const, kk, e in Uconds:
    need = const - sp.Abs(kk) * (2 * Pi - 1) if kk != 0 else const
    expr = sp.expand(need.subs(W, 6 * n * Pi - 2 + w))
    # |k| for k in {n+1, n, n-1, 1, ...}: replace Abs by the explicit value for n >= 1
    expr = sp.expand(expr.subs(sp.Abs(n + 1), n + 1).subs(sp.Abs(n), n).subs(sp.Abs(n - 1), n - 1).subs(sp.Abs(1 - n), n - 1))
    if not nonneg_poly(expr, {n: 1 + m_, Pi: 2 + P_}): fails2.append((const, kk, e, expr))
print(f"2. U conditions not implied by W >= 6 n Pi - 2 with h <= 2 Pi - 1: {len(fails2)}")
if fails2: ok = False; print(fails2[:5])

# --- 3 ---
bad3 = []
for typ in ("closed", "open"):
    for e in M.START[typ][1]:
        r = sp.zeros(1, 9)
        for i, j, g in e: r[i, j] = sp.expand(g(n, W))
        L0, L1, L2, L3 = r[0], r[1], r[3], r[4]
        for expr in (L0 - L1, L0 + L1, L3 - L2, L3 + L2):
            if not nonneg_poly(expr, {W: 2 * n - 1 + w, n: 1 + m_}): bad3.append((typ, list(r)))
print(f"3a. level-2 start letters with non-dominated leads: {len(bad3)}")
if bad3: ok = False; print(bad3[:3])
bad3b = 0
for e in M.START["open"][0]:
    rr = sp.zeros(1, 9)
    for i_, j_, g in e: rr[i_, j_] = sp.expand(g(n, W))
    f_ = rr[0]
    if f_ == 0: continue
    if not nonneg_poly(f_, {W: 4 * n + w, n: 1 + m_}): bad3b += 1
    for s1 in (1, -1):
        for s2 in (1, -1):
            if not nonneg_poly((2 * n + 1) * f_ + s1 * rr[1] + s2 * rr[2], {W: 4 * n + w, n: 1 + m_}): bad3b += 1
    for (cc, D1, D2) in ((rr[3], rr[4], rr[5]), (rr[6], rr[8], rr[7])):
        if cc == 0 and D1 == 0 and D2 == 0: continue
        if sp.expand(cc - f_) != 0: bad3b += 1          # c = f, i.e. c/f = 1
        for s2 in (1, -1):
            if not nonneg_poly(D1 + s2 * D2 - f_, {W: 4 * n + w, n: 1 + m_}): bad3b += 1
print(f"3b. open level-1 starts violating f > 0, |y|_1 <= 2n0+1, c = f or D1 - |D2| >= f (symbolic, W >= 4 n0): {bad3b}")
if bad3b: ok = False

# --- 4 ---
def rec(a, b, u, n_):
    mu = n_ * min(u); mmu = n_ * min(-u[0], -u[1])
    ta = max(n_ * a + max((n_ + (u[k] > 0)) * u[k] for k in range(2)), (n_ + 1) * b - mu)
    tb = max(n_ * b + max((n_ + (-u[k] > 0)) * -u[k] for k in range(2)), (n_ + 1) * a - mmu)
    return ta, tb
random.seed(1); bad4 = 0
for _ in range(3000):
    T = random.randint(1, 12); ns = [random.choice([1, 1, 2, 3, 5, 9]) for _ in range(T)]
    n0 = ns[0]; pts = [(-n0, n0 + 1), (1 - n0, n0), (-n0, n0), (n0, -n0), (n0 + 1, -n0), (n0, 1 - n0)]
    a = max(x - y for x, y in pts); b = max(y - x for x, y in pts)
    dp = max(x + y for x, y in pts); dm = max(-x - y for x, y in pts)
    Pi_ = n0 + 1
    for t, nt in enumerate(ns[1:], 1):
        a, b = rec(a, b, (1, -1), nt); dp, dm = rec(dp, dm, (1, 1), nt); Pi_ *= nt + 1
    if not (a == b == 2 * Pi_ - 1 and max(dp, dm) <= Pi_ - 1): bad4 += 1
print(f"4. closed-start recursion claims violated: {bad4} of 3000")
if bad4: ok = False
print("ALL OK" if ok else "FAILURES")
