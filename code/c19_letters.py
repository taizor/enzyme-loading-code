"""(A) items as generalized letter words: start d (form +/-), middle KX signs -> letters g,m (flips) and h,k (keeps), end
readout.  Print items with >= 2 keeps of kind k, with all dominating words.  Usage: c19_letters.py T"""
import sys, itertools, flint
from casc_grammar2 import words
T = int(sys.argv[1]); L = T - 2
ctx = flint.fmpz_mpoly_ctx.get(tuple(f"m{i}" for i in range(T)), "lex"); G = ctx.gens(); n = [1 + x for x in G]
def K(w):
    x = n[0]; i = 1
    for c in w:
        if c == "d": x = x - 1
        else:
            nn = n[i]; i += 1; x = {"f": nn * (x + 2), "g": (nn + 1) * x + 2 * nn, "m": (nn + 1) * x, "f0": nn * x}[c]
    return x
WS = words(T); KW = [K(w) for w in WS]
nonneg = lambda p: all(int(c) >= 0 for c in p.coeffs())
nl = n[T - 1]
for start, x0, sg in (("+", 1 + n[0], 1), ("-", 1 - n[0], -1)):
    for s in itertools.product((1, -1), repeat=L):
        x = x0; form = sg; lets = []
        for t in range(L):
            lets.append({(1, 1): "g", (1, -1): "h", (-1, 1): "m", (-1, -1): "k"}[(form, s[t])])
            if s[t] == 1: form = -form
            x = 2 - (s[t] * n[t + 1] + 1) * x
        if lets.count("k") < 2 or form != -1: continue
        F = (nl + 1) * (-x)          # m-end readout
        dom = [" ".join(w) for w, Kw in zip(WS, KW) if nonneg(Kw - F)]
        print(start, "d", " ".join(lets), "m-end |", "; ".join(dom))
