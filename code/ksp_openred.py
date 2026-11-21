"""Is every open-start level-1 vector (two-variable middle letter entered from level 0 on tier a, size n) a nonnegative
combination of closed-start vectors at the same cut of the path with one more tier in front:
first letter (size n', one variable, level 1) followed by a single-variable middle letter on tier a (size n)?
If yes, every open-start word with a two-variable first letter is a nonnegative combination of closed words of the path
[a-1, b] with the same level pattern after tier a.  LP (HiGHS) at sample points.  Usage: ksp_openred.py"""
import sys, itertools, numpy as np
from scipy.optimize import linprog
_A = sys.argv[:]; sys.argv = ["x", "4", "1"]
import ksp_mitm as M
A = M.A
sys.argv = _A
def rows(ents, nv, Wv): return np.vstack([A.mat(e, nv, Wv, 1, 9) for e in ents])
tot = bad = 0; badpts = []
for npre, n, Wf in itertools.product([1, 2, 3, 5], [1, 2, 3, 5], [1.0, 1.5, 3.0, 10.0, 100.0]):
    Wv = max(2 * n - 1, 2 * npre - 1) * Wf + 3
    C = rows(M.START["closed"][0], npre, Wv)                      # 8 closed level-1 first letters
    C2 = rows(M.START["closed"][1], npre, Wv)                     # 23 closed level-2 first letters
    G = np.vstack([C @ A.mat(e, n, Wv) for e in M.MID11] + [C2 @ A.mat(e, n, Wv) for e in M.EMPTY])  # + rise then bounce
    O = rows(M.START["open"][0], n, Wv)
    sc = np.abs(np.vstack([G, O])).max(axis=0); sc[sc == 0] = 1
    Gm = (G / sc).T
    for v in O / sc:
        if not np.any(v): continue
        tot += 1
        r = linprog(np.zeros(Gm.shape[1]), A_eq=Gm, b_eq=v, bounds=(0, None), method="highs")
        okk = r.status == 0 and np.abs(Gm @ r.x - v).max() < 1e-8
        if not okk: bad += 1; badpts.append((npre, n, round(Wv, 1)))
print(f"open level-1 start rows outside the cone: {bad} of {tot}; sample: {sorted(set(badpts))[:10]}")
