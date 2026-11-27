"""R-type start (-form value N_eff - 1).  Composite words for split chains: d f0 d S, or d m P d S with P in (f|gm)*(f|g f0)
nonempty, S in m?(gm)* (two d's); KX-only chains: the one-d words d m (gm)^k ... .  Largest W with W < K(N_eff(W)) vs W*_T."""
import random, math, itertools
from casc_grammar2 import words, seqs
random.seed(11)
def Kw(w, v, ns):
    i = 1
    for x in w:
        if x == "d": v -= 1
        else:
            n = ns[i]; i += 1; v = {"f": n * (v + 2), "g": (n + 1) * v + 2 * n, "m": (n + 1) * v, "f0": n * v}[x]
    return v
def composites(T):
    L = T - 1; out = set()
    for ls in range(0, L):
        S = [s for s in seqs(ls, [("g", "m")])] + ([["m"] + s for s in seqs(ls - 1, [("g", "m")])] if ls >= 1 else [])
        lp = L - ls
        for s in S:
            if lp == 1: out.add(("d", "f0", "d") + tuple(s))
            if lp >= 2:
                k = lp - 1
                pre = [p + ["f"] for p in seqs(k - 1, [("f",), ("g", "m")])] if k >= 1 else []
                pre += [p + ["g", "f0"] for p in seqs(k - 2, [("f",), ("g", "m")])] if k >= 2 else []
                for p in pre: out.add(("d", "m") + tuple(p) + ("d",) + tuple(s))
    return sorted(out)
worst = 0; who = None
for T in range(2, 9):
    WS = words(T); CS = composites(T)
    for tr in range(800):
        ns = [random.randint(1, 12) for _ in range(T)]; n0 = ns[0]
        Wst = max(Kw(w, n0, ns) for w in WS)
        if T % 2 == 0:
            w0 = ("d", "m") + ("g", "m") * ((T - 2) // 2); Kr = Kw(w0, n0, ns); C = n0 ** 2 * math.prod(x + 1 for x in ns[1:])
            b = Kr + n0 - 1; c = C - Kr * (n0 - 1); Wst = max(Wst, (b + math.sqrt(b * b + 4 * c)) / 2)
        for w in CS:
            f = lambda W: W - Kw(w, n0 * (W + 1) / (W - n0 + 1), ns)
            lo, hi = n0 - 1 + 1e-9, 10 * Wst + 10
            if f(lo) >= 0: r = lo
            else:
                for _ in range(80):
                    mid = (lo + hi) / 2
                    if f(mid) < 0: lo = mid
                    else: hi = mid
                r = hi
            if r / Wst > worst: worst = r / Wst; who = (T, ns, " ".join(w))
print("composites per T:", [len(composites(T)) for T in range(2, 9)])
print("max root / W*_T =", worst, who)
