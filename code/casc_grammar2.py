"""Block grammar for the linear critical forms (one phosphatase, T-tier path).  v = n0; tier maps
   f: v -> n(v+2),  g: v -> (n+1)v + 2n,  m: v -> (n+1)v,  f0: v -> n v,   d: v -> v - 1 (no tier, used exactly once).
Word = PREFIX . d . SUFFIX with PREFIX empty or in (f | gm)* (f | g f0)  and  SUFFIX in m? (gm)*.
Checks: (i) every observed critical form is a word; (ii) max over all words vs the exact thresholds
(T = 3: Theorem 14; T = 4: Theorem 17 linear part; T = 5: max of the 8 proven forms) on grids."""
import itertools, numpy as np, sympy as sp
from casc_transfer import forms
MAP = {"f": lambda v, n: n * (v + 2), "g": lambda v, n: (n + 1) * v + 2 * n, "m": lambda v, n: (n + 1) * v, "f0": lambda v, n: n * v}
def seqs(L, blocks):
    if L == 0: yield []; return
    for b in blocks:
        if len(b) <= L:
            for r in seqs(L - len(b), blocks): yield list(b) + r
def words(T):
    out = set(); L = T - 1
    for lp in range(L + 1):
        ls = L - lp
        pre = ([[]] if lp == 0 else []) + ([p + ["f"] for p in seqs(lp - 1, [("f",), ("g", "m")])] if lp >= 1 else []) \
              + ([p + ["g", "f0"] for p in seqs(lp - 2, [("f",), ("g", "m")])] if lp >= 2 else [])
        suf = [s for s in seqs(ls, [("g", "m")])] + ([["m"] + s for s in seqs(ls - 1, [("g", "m")])] if ls >= 1 else [])
        for p in pre:
            for s in suf: out.add(tuple(p) + ("d",) + tuple(s))
    return sorted(out)
def ev(word, ns):
    v = ns[0]; i = 1
    for x in word:
        if x == "d": v = v - 1
        else: v = MAP[x](v, ns[i]); i += 1
    return v
if __name__ == "__main__":
    for T in (3, 4, 5, 6, 7):
        print(f"T = {T}: {len(words(T))} words")
    for T, NM in ((3, 9), (4, 7), (5, 6)):
        n, F = forms(T); ws = words(T)
        WS = {w: sp.expand(ev(w, list(n))) for w in ws}
        inv = {}
        for w, e in WS.items(): inv.setdefault(e, []).append(w)
        miss = [k for k, v in F.items() if v not in inv]
        print(f"T = {T}: observed forms that are words: {len(F) - len(miss)}/{len(F)}  missing {miss}")
        for k, v in F.items():
            if v in inv: print("    ", k, [" ".join(w) for w in inv[v]])
        fF = sp.lambdify(n, list(F.values())); fW = sp.lambdify(n, list(WS.values()))
        g = np.array(list(itertools.product(range(1, NM + 1), repeat=T)), float)
        A = np.max(np.array([np.broadcast_to(np.asarray(x, float), (len(g),)) for x in fF(*g.T)]), 0)
        B = np.array([np.broadcast_to(np.asarray(x, float), (len(g),)) for x in fW(*g.T)])
        exceed = B.max(0) > A + 1e-9
        print(f"   grid n <= {NM}: max over words == max over proven forms at {np.sum(~exceed)}/{len(g)}")
        bad = {}
        for j in np.where(exceed)[0]:
            w = ws[int(B[:, j].argmax())]; bad[w] = bad.get(w, 0) + 1
        for w, c in sorted(bad.items(), key=lambda x: -x[1])[:8]: print("     exceeding word", " ".join(w), c, sp.factor(WS[w]))
