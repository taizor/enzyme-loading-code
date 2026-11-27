"""R-type start as a -form with value N_eff - 1 (N_eff = n0(W+1)/(W-n0+1)); split composites are d.w for a word w: safe
when W >= K_w(N_eff - 1).  Largest W with W < K_w(N_eff(W) - 1), versus W*_T, at random sizes (bisection, all words)."""
import random, math
from casc_grammar2 import words
random.seed(9)
def Kw(w, ns):
    v = ns[0]; i = 1
    for x in w:
        if x == "d": v -= 1
        else:
            n = ns[i]; i += 1; v = {"f": n * (v + 2), "g": (n + 1) * v + 2 * n, "m": (n + 1) * v, "f0": n * v}[x]
    return v
worst = 0; who = None
for T in range(2, 9):
    WS = words(T)
    for tr in range(1500):
        ns = [random.randint(1, 12) for _ in range(T)]; n0 = ns[0]
        Wst = max(Kw(w, ns) for w in WS)
        if T % 2 == 0:
            w0 = ("d", "m") + ("g", "m") * ((T - 2) // 2); Kr = Kw(w0, ns); C = n0 ** 2 * math.prod(x + 1 for x in ns[1:])
            b = Kr + n0 - 1; c = C - Kr * (n0 - 1); Wst = max(Wst, (b + math.sqrt(b * b + 4 * c)) / 2)
        for w in WS:
            f = lambda W: W - Kw(w, [n0 * (W + 1) / (W - n0 + 1) - 1] + ns[1:])
            lo, hi = n0 - 1 + 1e-9, 10 * Wst + 10
            if f(hi) < 0: r = float("inf")
            else:
                if f(lo) >= 0: r = lo
                else:
                    for _ in range(80):
                        mid = (lo + hi) / 2
                        if f(mid) < 0: lo = mid
                        else: hi = mid
                    r = hi
            if r / Wst > worst: worst = r / Wst; who = (T, ns, " ".join(w))
print("max over words of root(W = K_w(N_eff - 1)) / W*_T =", worst, who)
