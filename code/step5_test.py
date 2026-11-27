"""Step 5 checks.  Odd T: (a) n0 <= 3: c_p(N_eff(W*)) <= K(W_p) (W_p = +start alternation with X at tier p);
(b) n0 >= 4: (K_D - c_p(n0)) (K_D - n0 + 1) >= alpha_p n0^2.  Even T: (c) c_p(N) <= c_0(N) for all N."""
import random, math
from canon_test import canon, K
from casc_grammar2 import words
F = {"f": lambda v, n: n, "g": lambda v, n: n + 1, "m": lambda v, n: n + 1, "f0": lambda v, n: n}
def slope(w, ns):
    a = 1; i = 1
    for c in w:
        if c != "d": a *= F[c](0, ns[i]); i += 1
    return a
def Wp(T, p):
    L = T - 1; A = []; fm = 1
    for t in range(p - 1): A.append("g" if fm == 1 else "m"); fm = -fm
    X = ["f", "d"] if fm == 1 else ["f0", "d"]
    r = L - p
    B = [] if r == 0 else ((["g", "m"] * (r // 2)) if r % 2 == 0 else (["m"] + ["g", "m"] * (r // 2)))
    return tuple(A + X + B)
def xt(c):
    cnt = 0; ds = 0
    for x in c:
        if x == "d":
            ds += 1
            if ds == 2: return cnt
        else: cnt += 1
random.seed(3)
for T in range(3, 12):
    CN = [c for c in canon(T) if c.count("d") == 2]; bad = [0, 0, 0]
    WS = set(words(T))
    for c in CN: assert T % 2 == 0 or Wp(T, xt(c)) in WS, (T, c, Wp(T, xt(c)))
    D = ("d",) + ("g", "m") * ((T - 1) // 2)
    for tr in range(3000):
        ns = [random.randint(1, 12) for _ in range(T)]
        if random.random() < 0.3: ns[0] = random.randint(4, 80)
        n0 = ns[0]
        if T % 2 == 1:
            KD = K(D[1:], n0 - 1 + 0, [n0 - 1] + ns[1:]) if False else None
            # K(w, v0, ns): v0 is the start value BEFORE the leading d of w
            KD = K(D, n0, ns)
            Wst = max(K(("x",) and w, n0, ns) if False else 0 for w in [()])  # placeholder
            for c in CN:
                p = xt(c)
                if n0 <= 3:
                    W = max(KD, 4 * n0)    # any W >= W*, test at the weakest admissible W = K_D
                    Neff = n0 * (W + 1) / (W - n0 + 1)
                    wp = Wp(T, p); Kwp = K(("d",) + wp, n0 + 1, ns)   # K with start n0 (prefix d applied to n0+1)
                    if K(c, Neff, ns) > Kwp + 1e-9: bad[0] += 1
                else:
                    lhs = (KD - K(c, n0, ns)) * (KD - n0 + 1); rhs = slope(c, ns) * n0 ** 2
                    if lhs < rhs - 1e-6: bad[1] += 1
        else:
            c0 = ("d", "m") + ("g", "m") * ((T - 2) // 2)
            for c in CN:
                for N in (n0, n0 + 0.5, 2 * n0 + 3):
                    if K(c, N, ns) > K(c0, N, ns) + 1e-9: bad[2] += 1
    print(f"T = {T}: canonical {len(CN)}; violations (a) {bad[0]}, (b) {bad[1]}, (c) {bad[2]}")
