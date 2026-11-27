"""Exact safe side for K on every tier of a 4-tier path (Conjecture 51, T = 4) over the cone generators of the letters:
values init * M0 * M1 * M2 * M3 * final, certified >= 0 for W >= max(A, B, C, W_D):
 (1) factor; every odd-multiplicity irreducible factor needs a constant sign, certified by nonnegative coefficients after
     n_t = 1 + m_t and W = F + s for one of A, B, C, or W = b + s (W_D >= b) when the factor's remainder modulo D and its
     quotient are both certified this way (then f = Q D + R >= 0 for W >= W_D);
 (2) leftovers are written out.  Usage: ks_t4_safe.py [part k/K]"""
import sys, pickle, time, flint, sympy as sp
from ks_tletters import STATES, W as Ws, n as ns_
T = 4; part = sys.argv[1] if len(sys.argv) > 1 else "0/1"; k_, K_ = map(int, part.split("/"))
names = ("n0", "n1", "n2", "n3", "W"); ctx = flint.fmpz_mpoly_ctx.get(names, "lex"); G = ctx.gens(); Wg = G[4]
IDX = {s: i for i, s in enumerate(STATES)}
def tofl(e, t):
    p = sp.Poly(sp.expand(e), ns_, Ws); out = ctx.from_dict({})
    for (i, j), c in p.terms(): out += int(c) * G[t] ** i * Wg ** j
    return out
def letters(typ, t):
    out = []
    for Ld in pickle.load(open(f"ks_tgens_{typ}.pkl", "rb")):
        out.append({(IDX[a], IDX[b]): tofl(e, t) for (a, b), e in Ld.items()})
    return out
L0, L1, L2, L3 = letters("first", 0), letters("mid", 1), letters("mid", 2), letters("last", 3)
zero = ctx.from_dict({}); one = zero + 1
def lmul(vec, M):
    out = [zero] * 6
    for (i, j), e in M.items():
        if vec[i] != 0: out[j] += vec[i] * e
    return out
def rmul(M, vec):
    out = [zero] * 6
    for (i, j), e in M.items():
        if vec[j] != 0: out[i] += e * vec[j]
    return out
init = [zero] * 6; init[IDX[(0, 1, 0, 1)]] = one
fin = [zero] * 6; fin[IDX[(1, 1, 1, 1)]] = one
n0, n1, n2, n3 = G[:4]
A = n1 * (n0 + 2) * (n2 + 1) * (n3 + 1) + n2 * (n3 + 1) - 1
B = n2 * ((n0 + 2) * (n1 + 1) * (n3 + 1) - n3) - 1
C = n3 * ((n0 + 2) * (n1 + 1) * (n2 + 1) - n2) - 1
bD = n0 * ((n1 + 1) * (n2 + 1) * (n3 + 1) + 1) + n2 * (n3 + 1) - 2
cD = n0 * (n1 * (n2 + 1) * (n3 + 1) + n3 + 2) + n2 * (n3 + 1) - 1
D = Wg * Wg - bD * Wg - cD
SH = [G[t] + 1 for t in range(4)]
SUBS = [(F - 1).compose(*SH, Wg) + Wg for F in (A, B, C, bD)]; D = Wg * Wg - (bD - 1) * Wg - cD       # W -> F(1+m) + s
def nonneg_after(f, j):
    E = f.compose(*SH, Wg).compose(*G[:4], SUBS[j])
    return all(int(c) >= 0 for c in E.coeffs())
def poly_divmod_W(f):
    """f = Q D + R with deg_W R < 2 (D monic in W)."""
    Q = zero; R = f
    while True:
        d = R.degrees()[4]
        if d < 2: return Q, R
        lc = zero
        for e, c in R.to_dict().items():
            if e[4] == d: lc += c * ctx.from_dict({tuple(e[:4]) + (0,): 1})
        term = lc * Wg ** (d - 2); Q += term; R -= term * D
FC = {}
def fsign(f):
    k = str(f)
    if k in FC: return FC[k]
    res = 0
    for sg in (1, -1):
        g = sg * f
        if any(nonneg_after(g, j) for j in range(3)): res = sg; break
        Q, R = poly_divmod_W(g)
        if (Q == 0 or nonneg_after(Q, 3)) and (R == 0 or nonneg_after(R, 3)): res = sg; break
    FC[k] = res; return res
def certify(V):
    c, facs = V.factor(); sgn = 1 if c > 0 else -1
    for f, e in facs:
        if e % 2 == 0: continue
        s_ = fsign(f)
        if s_ == 0: return False
        sgn *= s_
    return sgn == 1
t0 = time.time()
left = {}
for a in L0:
    va = lmul(init, a)
    for b in L1:
        v = lmul(va, b); left.setdefault("|".join(map(str, v)), v)
right = {}
for d in L3:
    vd = rmul(d, fin)
    for c in L2:
        v = rmul(c, vd); right.setdefault("|".join(map(str, v)), v)
LL = list(left.values())[k_::K_]; RR = list(right.values())
print(f"left {len(left)} (this part {len(LL)}), right {len(RR)} ({time.time()-t0:.0f}s)", flush=True)
seen = set(); opens = []; tot = 0
for i, v in enumerate(LL):
    for w in RR:
        V = sum((v[k] * w[k] for k in range(6) if v[k] != 0 and w[k] != 0), zero)
        if V == 0: continue
        key = str(V)
        if key in seen: continue
        seen.add(key); tot += 1
        if not certify(V): opens.append(key)
    if i % 50 == 0: print(f"   left {i}/{len(LL)}: {tot} values, open {len(opens)} ({time.time()-t0:.0f}s)", flush=True)
print(f"T = 4 every tier, part {part}: {tot} distinct values, {len(opens)} not certified ({time.time()-t0:.0f}s)")
pickle.dump(opens, open(f"ks_t4_open_{k_}of{K_}.pkl", "wb"))
