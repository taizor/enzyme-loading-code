"""Check the letter properties used in the proof of Theorem 47 directly on ALL letters of every tier type
(region n >= 1, W >= 2n - 1): tiers before the last ring tier ('first', 'mid', 'A0', 'A1') and last ring tiers
('last' (= B1), 'B0')."""
import pickle, sympy as sp
from ks_tight_proof_checks import nonneg, n, W, u, v
L1 = pickle.load(open("ks_letters.pkl", "rb")); L2 = pickle.load(open("ks_letters2.pkl", "rb"))
def front(A, B, C, D, lab, fails):
    if sp.expand(A) == 0: fails.append(lab + ": a = 0"); return
    if not nonneg(A): fails.append(lab + ": a > 0")
    x = B / A
    if sp.expand(C) == 0:
        if sp.expand(D) != 0: fails.append(lab + ": dead with d != 0")
        if not (nonneg(n - x) and nonneg(v + x)): fails.append(lab + ": dead bounds")
        return
    if sp.expand(C - A) != 0: fails.append(lab + ": c not in {0, a}"); return
    y = D / A
    for cond, nm in ((u - x, "x <= u"), (v + x, "-x <= v"), (y - x, "y >= x"), (y + x, "y >= -x"), (y - 1, "y >= 1")):
        if not nonneg(cond): fails.append(f"{lab}: {nm}")
def back(A, B, C, D, lab, fails):
    if sp.expand(A) == 0 and sp.expand(B) == 0:
        for cond, nm in ((D, "d >= 0"), (D - C, "d >= c"), (D + C, "d >= -c")):
            if not nonneg(cond): fails.append(f"{lab}: {nm}")
        return
    if not nonneg(A): fails.append(lab + ": a >= 0")
    if not nonneg(u * A + (W + 1) * B): fails.append(lab + ": -b/a <= u/(W+1)")
    if not nonneg(v * A - (W + 1) * B): fails.append(lab + ": b/a <= v/(W+1)")
    if sp.expand(C) == 0 and sp.expand(D) == 0:
        if not nonneg(n * A + (W + 1) * B): fails.append(lab + ": -b/a <= n/(W+1)")
    else:
        for cond, nm in ((D, "d >= 0"), (D - B, "d >= b"), (D + B, "d >= -b"), (A - C, "a >= c"), (A + C, "a >= -c")):
            if not nonneg(cond): fails.append(f"{lab}: {nm}")
for typ, src, fn in (("first", L1["first"], front), ("mid", L1["mid"], front), ("A0", L2["A0"], front), ("A1", L2["A1"], front),
                     ("last", L1["last"], back), ("B0", L2["B0"], back)):
    fails = []
    for i, l in enumerate(sorted(src, key=str)): fn(*l, f"{typ}[{i}] {[sp.factor(x) for x in l]}", fails)
    print(typ, len(src), "letters, failed:", len(fails))
    for f in fails[:10]: print("    ", f)
