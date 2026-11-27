"""Explicit one-tier extension rules for the word thresholds (proof of monotonicity for all T), checked coefficientwise
in m = n - 1 (and t) with python-flint.  For a word w = P d S on tiers 0..L-1:
  append (new tier L):   S = m(gm)^k        -> P d g m (gm)^k      (insert g after d)
                         S = (gm)^k, P != 0 -> P d m (gm)^k        (insert m after d)
                         S = (gm)^k, P = 0  -> f d (gm)^k          (insert f in front)
  prepend (new tier 0):  w -> f w
Even L, reversed quadratic Q_L on the sub-path:  append -> d (gm)^{L/2};  prepend -> f d m (gm)^{(L-2)/2}.
Usage: mono_rule_check.py Lmax"""
import sys, flint
from casc_grammar2 import words
Lmax = int(sys.argv[1])
MAPS = {"f": lambda v, n: n * (v + 2), "g": lambda v, n: (n + 1) * v + 2 * n, "m": lambda v, n: (n + 1) * v, "f0": lambda v, n: n * v}
def ev(w, ns):
    v = ns[0]; i = 1
    for x in w:
        if x == "d": v = v - 1
        else: v = MAPS[x](v, ns[i]); i += 1
    return v
def ext_append(w):
    i = w.index("d"); P, S = w[:i], w[i + 1:]
    if S[:1] == ("m",): return P + ("d", "g") + S
    if P: return P + ("d", "m") + S
    return ("f", "d") + S
def nonneg(p): return all(int(c) >= 0 for c in p.coeffs())
bad = 0
for L in range(1, Lmax + 1):
    T = L + 1
    ctx = flint.fmpz_mpoly_ctx.get(tuple([f"m{i}" for i in range(T)] + ["t"]), "lex")
    gens = ctx.gens(); m = gens[:T]; t = gens[T]; n = [1 + x for x in m]
    WT = set(words(T)); nw = 0
    for w in words(L):
        a = ext_append(w); p = ("f",) + w
        assert a in WT and p in WT, (w, a, p)
        ok1 = nonneg(ev(a, n) - ev(w, n[:L])); ok2 = nonneg(ev(p, n) - ev(w, n[1:])); nw += 1
        if not (ok1 and ok2): bad += 1; print("  FAIL", L, w, ok1, ok2)
    nr = 0
    if L % 2 == 0:
        k = (L - 2) // 2
        for side, ns, w2 in (("append", n[:L], ("d",) + ("g", "m") * (L // 2)), ("prepend", n[1:], ("f", "d", "m") + ("g", "m") * k)):
            assert w2 in WT
            Kr = ev(("d", "m") + ("g", "m") * k, ns); C = ns[0] ** 2
            for x in ns[1:]: C = C * (x + 1)
            Wv = ev(w2, n) + t
            Q = (Wv - Kr) * (Wv - ns[0] + 1) - C; nr += 1
            if not nonneg(Q): bad += 1; print("  FAIL R", L, side)
    print(f"L = {L}: {nw} words x 2 sides, {nr} reversed quadratics: all dominated" if bad == 0 else f"L = {L}: failures {bad}", flush=True)
print("TOTAL FAILURES", bad)
