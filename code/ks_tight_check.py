"""Safe side of the TIGHT ring patterns (kinase on the two ends), T tiers, from the sector formula:
   V = A + D + sigma_T (B + C),  sigma_T = (-1)^(T+1),  A = prod_t Up_t, B = prod Um_t, C = prod Kp_t, D = prod Km_t.
Tiers 0..L-1 use the six cone generators (every first/middle letter is a nonnegative combination of them for W > n - 1,
see NOTES), tier L all its vertex letters.  V is multilinear in the tier letters, so V >= 0 on the generators implies
V >= 0 on all letters.  Each value is certified by nonnegative coefficients after W = K_j + s, n_t = 1 + m_t for some
form K_j of Conjecture 34 (else reported).  Usage: ks_tight_check.py T [gens|all]"""
import sys, itertools, pickle, time, flint, sympy as sp
T = int(sys.argv[1]); L = T - 1; MODE = sys.argv[2] if len(sys.argv) > 2 else "gens"
names = [f"n{t}" for t in range(T)] + ["W"]
ctx = flint.fmpz_mpoly_ctx.get(tuple(names), "lex"); G = ctx.gens(); Wg = G[-1]
def tofl(expr, t):
    e = sp.Poly(sp.expand(expr), sp.Symbol("n"), sp.Symbol("W")); out = ctx.from_dict({})
    for (i, j), c in e.terms(): out += int(c) * G[t] ** i * Wg ** j
    return out
let = pickle.load(open("ks_letters.pkl", "rb"))
n_, W_ = sp.symbols("n W")
GENS = [(1, n_, 0, 0), (W_ - n_ + 1, -n_ * (W_ + 1), 0, 0), (1, 1 - n_, 1, W_ - n_ + 1), (1, n_ + 1, 1, W_ + n_ + 1),
        (W_ - n_ + 1, -(n_ - 1) * (W_ + 1), W_ - n_ + 1, (W_ + 1) * (W_ - n_ + 1)), (W_ + 1, W_ * n_ + W_ + 1, W_ + 1, (W_ + 1) ** 2)]
def tier_letters(t):
    if t == L: src = sorted(let["last"], key=str) if MODE == "all" else pickle.load(open("ks_last_gens.pkl", "rb"))
    elif MODE == "gens": src = GENS
    else: src = sorted(let["mid"], key=str)
    return [tuple(tofl(x, t) for x in l) for l in src]
sig = 1 if T % 2 == 1 else -1
eps = 0 if T % 2 == 1 else 1
P = 1
for t in range(T): P *= (G[t] + 1)
forms = []
for i in range(T):
    Pi = 1
    for j in range(T):
        if j != i: Pi *= (G[j] + 1)
    forms.append(G[i] * (Pi + eps) - 1)
# substitution maps: n_t -> 1 + m_t (same generator names), W -> K_j + s (s reuses W)
shiftn = [G[t] + 1 for t in range(T)]
subs = []
for j in range(T): subs.append(shiftn + [forms[j].compose(*shiftn, Wg) + Wg] if False else None)
import random
random.seed(1)
SAMPLES = [[random.randint(1, 6) for _ in range(T)] for _ in range(6)] + [[1] * T]
FCACHE = {}
def certify(V):
    """factor first: every odd-multiplicity irreducible factor must have a constant sign certified by one form."""
    c, facs = V.factor(); sgn = 1 if c > 0 else -1
    for f, e in facs:
        if e % 2 == 0: continue
        k = str(f)
        if k not in FCACHE: FCACHE[k] = fsign(f)
        if FCACHE[k] == 0: return certify_whole(V)
        sgn *= FCACHE[k]
    return 0 if sgn == 1 else certify_whole(V)
def fsign(f):
    for sg in (1, -1):
        if certify_whole(sg * f) is not None: return sg
    return 0
def certify_whole(V):
    Vn = V.compose(*shiftn, Wg)
    order = []
    for j in range(T):
        ok = all(V(*(smp + [forms[j](*(smp + [0]))])) >= 0 for smp in SAMPLES)
        order.append((0 if ok else 1, j))
    for _, j in sorted(order):
        E = Vn.compose(*G[:-1], KJS[j])
        if all(int(c) >= 0 for c in E.coeffs()): return j
    return None
KJS = [forms[j].compose(*shiftn, Wg) + Wg for j in range(T)]
TL = [tier_letters(t) for t in range(T)]
t0 = time.time(); tot = 0; opens = []; zero = 0
# left-to-right products of the four sectors, deduplicated
one = ctx.from_dict({(0,) * (T + 1): 1})
partial = {"x": (one, one, one, one)}
for t in range(L):
    nxt = {}
    for p in partial.values():
        for l in TL[t]:
            q = tuple(p[k] * l[k] for k in range(4)); nxt.setdefault("|".join(map(str, q)), q)
    partial = nxt
    print(f"   after tier {t}: {len(partial)} partial products ({time.time()-t0:.0f}s)", flush=True)
import os
PART = os.environ.get('PART')
plist = list(partial.values())
if PART:
    k_, K_ = map(int, PART.split('/')); plist = plist[k_::K_]
seen = set()
for p in plist:
    for l in TL[L]:
        V = p[0] * l[0] + p[3] * l[3] + sig * (p[1] * l[1] + p[2] * l[2])
        if V == 0: zero += 1; continue
        k = str(V)
        if k in seen: continue
        seen.add(k); tot += 1
        if certify(V) is None: opens.append(V)
    if tot and tot % 20000 < len(TL[L]): print(f"   {tot} values, open {len(opens)} ({time.time()-t0:.0f}s)", flush=True)
print(f"T = {T} ({MODE}): {tot} distinct tight vertex values, {len(opens)} not certified by a single form ({time.time()-t0:.0f}s)")
pickle.dump([str(v) for v in opens], open(f"ks_tight_open_T{T}_{MODE}" + (("_" + PART.replace("/", "of")) if PART else "") + ".pkl", "wb"))
for v in opens[:5]: print("   OPEN", v)
