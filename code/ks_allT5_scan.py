import random, numpy as np
from ks_allW2 import sides, minpair
from ks_allW import num_letters
def forms(n0, n1, n2, n3, n4):
    F0 = n0*(n1+1)*(n2+1)*(n3+1)*(n4+1) + n1*(n2+1)*(n3+1)*(n4+1) + n3*(n4+1) - 1
    F1 = n1*(n0+2)*(n2+1)*(n3+1)*(n4+1) + n3*(n4+1) - 1
    F2 = n2*((n0+2)*(n1+1) - n0)*(n3+1)*(n4+1) + n3*(n4+1) - 1
    F3 = n3*(n4+1)*((n0+2)*(n1+1)*(n2+1) - n2) - 1
    F4 = n4*(n0*(n1+1)*(n2+1)*(n3+1) + 2*n1*(n2+1)*(n3+1) + n2*(n3+1) + 2*n3 + 1) - 1
    return (F0, F1, F2, F3, F4)
random.seed(9); T = 5; bad = 0
for k in range(30):
    ns = [random.choice([1, 1, 2, 3, 5]) for _ in range(T)]
    typ = lambda t: "first" if t == 0 else ("last" if t == T - 1 else "mid")
    FL = [num_letters(typ(t), ns[t]) for t in range(T)]
    fs = forms(*ns); M = max(fs)
    v, sl, r, sr = sides(ns, M * (1 - 1e-6), FL); below = minpair(v, r)[0] < 0
    v, sl, r, sr = sides(ns, M * (1 + 1e-6), FL); above = minpair(v, r)[0] >= -1e-9
    if not (below and above): bad += 1
    print(ns, "max form", M, "argmax tier", fs.index(M), "neg below", below, "safe above", above, flush=True)
print("inconsistent sizes:", bad)
