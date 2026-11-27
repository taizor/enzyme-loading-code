"""Step 4: every split composite c (comp_words) is below the canonical composite with the X at the SAME tier as c's
second d, pointwise, when the R-type start value v = N - 1 >= 2 (f keeps need a >= 2).  Also report the small-v cases."""
import random, sys
from comp_words import composites
from canon_test import canon, K
random.seed(5)
for T in range(3, 10):
    CS = composites(T); CN = canon(T)
    def xtier(w):   # tier index of the second d's X letter (letters before it, excluding d's)
        cnt = 0; dseen = 0
        for c in w:
            if c == "d":
                dseen += 1
                if dseen == 2: return cnt
            else: cnt += 1
    cmap = {xtier(c): c for c in CN if c.count("d") == 2}
    bad = 0; small = 0
    for tr in range(1500):
        ns = [random.randint(1, 10) for _ in range(T)]
        for v in (2, 2.5, 3.7, 8, 20, 77):
            N = v + 1
            for c in CS:
                q = xtier(c); can = cmap[q]
                if K(c, N, ns) > K(can, N, ns) + 1e-9: bad += 1
    print(f"T = {T}: {len(CS)} composites, violations (v >= 2): {bad}")
