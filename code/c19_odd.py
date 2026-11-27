"""Safe side of Conjecture 19 on T tiers, tight chains, via the reduction of Lemma 29'' + Lemma E (Nov 2, part 9).
Remaining finite checks (exact, python-flint, coefficientwise in m = n - 1 and t):
 (A) E-free KX-only chains from x0 = 1 -+ n0: readouts F = -eta x_L (eta = n+1, 1-n of the last tier) and G = +-n x_L - 1
     (X end) lie below a word of G_T.                         [needed for every length l <= T]
 (B) R-type start x0 = -v, v = N_eff - 1 = (n0 - 1) + n0^2/(W - n0 + 1): readouts A v + B; with A+ the nonnegative part,
     Q = (W - K)(W - n0 + 1) - A+ n0^2, K = A+(n0 - 1) - A-(n0 - 1) + B, dominated by a word or (even T) by Q_T.
 (C) split composites c (comp_words): Q_c dominated by a word or Q_T.
Usage: c19_reduced.py T"""
import sys, itertools, time, flint, sympy as sp
from casc_grammar2 import words
from comp_words import composites
T = int(sys.argv[1]); L = T - 2; t0 = time.time()
ctx = flint.fmpz_mpoly_ctx.get(tuple(f"m{i}" for i in range(T)) + ("t", "v"), "lex"); G = ctx.gens()
m = G[:T]; tt = G[T]; vv = G[T + 1]; n = [1 + x for x in m]; Z = 0 * tt
def K(w, start=None):
    x = n[0] if start is None else start; i = 1
    for c in w:
        if c == "d": x = x - 1
        else:
            nn = n[i]; i += 1
            x = {"f": nn * (x + 2), "g": (nn + 1) * x + 2 * nn, "m": (nn + 1) * x, "f0": nn * x}[c]
    return x
WS = [w for w in words(T) if w == ("d",) + ("g", "m") * ((T - 1) // 2)] if T % 2 else words(T); KW = [K(w) for w in WS]; ORDER = list(range(len(WS)))
nonneg = lambda p: all(int(c) >= 0 for c in p.coeffs())
def below_word(F):
    for pos, j in enumerate(ORDER):
        if nonneg(KW[j] - F): ORDER.insert(0, ORDER.pop(pos)); return j
    return None
def subW(p, W):   # p polynomial in t standing for W: substitute W -> W (poly)
    d = p.to_dict(); out = Z
    for e, c in d.items():
        mon = ctx.from_dict({tuple(list(e[:T]) + [0, e[T + 1]]): c})
        out += mon * W ** e[T]
    return out
if T % 2 == 0:
    Krev = K(("d", "m") + ("g", "m") * ((T - 2) // 2)); pr = 1 + Z
    for k in range(1, T): pr *= n[k] + 1
    QT = (tt - Krev) * (tt - n[0] + 1) - n[0] ** 2 * pr          # in the variable t standing for W
def quad_ok(Q):   # Q monic quadratic in t (= W); dominated by a word, or by Q_T
    for pos, j in enumerate(ORDER):
        if nonneg(subW(Q, KW[j] + tt)): ORDER.insert(0, ORDER.pop(pos)); return "word"
    if T % 2 == 0:
        D = Q - QT
        if max((e[T] for e in D.to_dict()), default=0) <= 1 and nonneg(subW(D, Krev + tt)): return "Q_T"
    return None
def split_sign(A):
    d = A.to_dict(); pos = ctx.from_dict({e: c for e, c in d.items() if c > 0}) if d else Z
    neg = ctx.from_dict({e: -c for e, c in d.items() if c < 0}) if d else Z
    return pos + Z, neg + Z
# ---- (A) and (B): KX-only F recursion ----
stA = [0, 0]; stB = [0, 0]; failA = []; failB = []
seenA = set(); seenB = set()
for s in itertools.product((1, -1), repeat=L):
    xs = {"plus": 1 + n[0], "minus": 1 - n[0], "R": -vv}
    for t in range(L):
        eta = s[t] * n[t + 1] + 1
        for k in xs: xs[k] = 2 - eta * xs[k]
    nl = n[T - 1]
    for k, xL in xs.items():
        reads = [-(nl + 1) * xL, -(1 - nl) * xL, nl * xL - 1, -nl * xL - 1]
        for F in reads:
            if k != "R":
                key = str(F)
                if key in seenA: continue
                seenA.add(key)
                if below_word(F) is None: stA[1] += 1; failA.append((s, k, str(F)))
                else: stA[0] += 1
            else:
                dct = F.to_dict()
                A = ctx.from_dict({tuple(list(e[:T + 1]) + [0]): c for e, c in dct.items() if e[T + 1] == 1}) + Z
                B = ctx.from_dict({e: c for e, c in dct.items() if e[T + 1] == 0}) + Z
                key = (str(A), str(B))
                if key in seenB: continue
                seenB.add(key)
                Ap, Am = split_sign(A)
                Kc = Ap * (n[0] - 1) - Am * (n[0] - 1) + B
                if Ap == 0: ok = below_word(Kc) is not None
                else:
                    r = quad_ok((tt - Kc) * (tt - n[0] + 1) - Ap * n[0] ** 2); ok = r is not None
                    if r == "Q_T": stB.append(1)
                if ok: stB[0] += 1
                else: stB[1] += 1; failB.append((s, str(A), str(B)))
print(f"T = {T}: (A) {stA[0]} readouts below a word, {stA[1]} open;  (B) R-type {stB[0]} settled ({len(stB) - 2} by Q_T), {stB[1]} open  ({time.time()-t0:.0f}s)", flush=True)
for f in failA[:5]: print("   A open", f)
for f in failB[:5]: print("   B open", f)
# ---- (C) composites ----
MUL = {"f": lambda x: x, "g": lambda x: x + 1, "m": lambda x: x + 1, "f0": lambda x: x}
cs = composites(T); stC = {"word": 0, "Q_T": 0, None: 0}
for c in cs:
    al = 1 + Z; i = 1
    for x in c:
        if x != "d": al *= MUL[x](n[i]); i += 1
    r = quad_ok((tt - K(c)) * (tt - n[0] + 1) - al * n[0] ** 2); stC[r] += 1
    if r is None: print("   C open", " ".join(c))
print(f"T = {T}: (C) {len(cs)} composites: by a word {stC['word']}, by Q_T {stC['Q_T']}, open {stC[None]}  ({time.time()-t0:.0f}s)")
