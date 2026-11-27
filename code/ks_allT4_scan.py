"""Compare the exact numeric threshold (ks_allW2) with max(A, B, C, root of D) for T = 4, every tier, at random sizes."""
import random, numpy as np, math
from ks_allW2 import sides, minpair
from ks_allW import num_letters
def forms(n0, n1, n2, n3):
    A = n1 * (n0 + 2) * (n2 + 1) * (n3 + 1) + n2 * (n3 + 1) - 1
    B = n2 * ((n0 + 2) * (n1 + 1) * (n3 + 1) - n3) - 1
    C = n3 * ((n0 + 2) * (n1 + 1) * (n2 + 1) - n2) - 1
    b = n0 * ((n1 + 1) * (n2 + 1) * (n3 + 1) + 1) + n2 * (n3 + 1) - 2
    c = n0 * (n1 * (n2 + 1) * (n3 + 1) + n3 + 2) + n2 * (n3 + 1) - 1
    D = (b + math.sqrt(b * b + 4 * c)) / 2
    return max(A, B, C, D), (A, B, C, D)
random.seed(8); worst = 0
for k in range(40):
    ns = [random.choice([1, 1, 2, 3, 4, 6, 9]) for _ in range(4)]; T = 4
    typ = lambda t: "first" if t == 0 else ("last" if t == T - 1 else "mid")
    FL = [num_letters(typ(t), ns[t]) for t in range(T)]
    M, fs = forms(*ns)
    neg_below = minpair(*[x for x in sides(ns, M * (1 - 1e-6), FL)][::2])[0] < 0
    v, sl, r, sr = sides(ns, M * (1 + 1e-6), FL); ok_above = minpair(v, r)[0] >= -1e-9 * 1
    print(ns, "W* candidate", round(M, 4), "negative just below:", neg_below, " safe just above:", ok_above, flush=True)
