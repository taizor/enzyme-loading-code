"""(i) every split composite (comp_words) at a start value v0 >= n0 - 1 lies below the max of the canonical composites
c_p = d . (alternation from -form, p-1 letters) . X . (alternation ending in m), p = 1..T-1, and (even T) d m (gm)^k.
(ii) each canonical composite's quadratic root <= W*_T (max of words and R_T).  Pointwise, random sizes."""
import random, math, sys
from comp_words import composites
from casc_grammar2 import words
F = {"f": lambda v, n: n * (v + 2), "g": lambda v, n: (n + 1) * v + 2 * n, "m": lambda v, n: (n + 1) * v, "f0": lambda v, n: n * v}
def K(w, v0, ns):     # w includes the leading d of the R-type start; v0 = start value BEFORE that d (i.e. N)
    v = v0; i = 1
    for c in w:
        if c == "d": v -= 1
        else: v = F[c](v, ns[i]); i += 1
    return v
def canon(T):
    out = []
    L = T - 1
    for p in range(1, L + 1):
        A = []; fm = -1
        for t in range(p - 1): A.append("m" if fm == -1 else "g"); fm = -fm
        X = ["f", "d"] if fm == 1 else ["f0", "d"]
        r = L - p
        if r == 0: out.append(tuple(["d"] + A + X)); continue
        B = (["g", "m"] * (r // 2)) if r % 2 == 0 else (["m"] + ["g", "m"] * (r // 2))
        out.append(tuple(["d"] + A + X + B))
    if T % 2 == 0: out.append(tuple(["d", "m"] + ["g", "m"] * ((T - 2) // 2)))
    return out
def _main():
    random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    T = int(sys.argv[1]); CS = composites(T); CN = canon(T); WS = words(T)
    bad1 = 0; bad2 = 0; ex = None
    for tr in range(4000):
        ns = [random.randint(1, 10) for _ in range(T)]
        for v0 in (ns[0], ns[0] + 0.3, ns[0] * 1.5, ns[0] * 3 + 2):
            a = max(K(c, v0, ns) for c in CS); b = max(K(c, v0, ns) for c in CN)
            if a > b + 1e-9: bad1 += 1; ex = (ns, v0, a, b)
        n0 = ns[0]; Wst = max(K(w, n0, ns) for w in WS)
        if T % 2 == 0:
            Kr = K(("d", "m") + ("g", "m") * ((T - 2) // 2), n0, ns); C = n0 ** 2 * math.prod(x + 1 for x in ns[1:])
            bb = Kr + n0 - 1; cc = C - Kr * (n0 - 1); Wst = max(Wst, (bb + math.sqrt(bb * bb + 4 * cc)) / 2)
        for c in CN:
            fW = lambda W: W - K(c, n0 * (W + 1) / (W - n0 + 1), ns)
            if fW(Wst * (1 + 1e-12)) < -1e-7: bad2 += 1
    print(f"T = {T}: composites {len(CS)}, canonical {len(CN)}; (i) violations {bad1} {ex}; (ii) violations {bad2}")
if __name__ == '__main__': _main()
